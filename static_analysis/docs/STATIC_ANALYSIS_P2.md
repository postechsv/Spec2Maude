# P2 분석 명세: `maude_kind`, `maude_disjoint`

`STATIC_ANALYSIS_PLAN.md` §2.0 양식. §3은 **(A)로 결정했다**(2026-12-09).

## 0. 쉬운 설명

**`maude_kind`**: "이 함수는 어떤 입력에서는 결과가 없다"는 표시다. Maude 선언이 `->`(항상 결과 있음) 대신
`~>`(없을 수 있음)가 된다.

```
def $signif(N) : nat              ← N은 아무 자연수
def $signif(32) = 23
def $signif(64) = 52              ← $signif(7)은 결과가 없다 → maude_kind
```

`->`로 선언하면 `signif(7)`이 계산되지 않은 채 `Nat` 값처럼 남아서, 다른 등식의 `N:Nat` 변수에 맞을 수 있다(junk).
`~>`이면 오류 항이 되어 `Nat` 변수에 맞지 않는다.

**`maude_disjoint`**: "이 함수의 clause들은 동시에 맞는 입력이 없다"는 표시다. 번역기는 보통 뒤 clause에 "앞 clause가
안 맞으면"이라는 조건을 붙이는데, 앞 clause에 `<-` 선택 등이 있으면 그 조건을 쓸 수 없어서 번역이 실패한다
(`$vcvtop__`). 서로 겹치지 않음이 증명되면 그 조건이 필요 없다.

둘 다 P1처럼 "판정 규칙 + 고정점"이다. `maude_kind`는 Mercury의 determinism 검사에서 "실패할 수 있음(can fail)"
판정을 그대로 쓴다.

## 1. 번역기 계약과 측정한 사실

- `maude_kind`: 선언의 화살표만 바꾼다(`translator/decd.ml`, `Prescan.is_partial_def`). 번역기는 case premise가 있는
  함수는 hint 없이도 `~>`로 선언한다(`Prescan.partial_defs`). 정답지에서 `maude_kind`만 빼고 번역하면 실패하지 않고
  화살표만 바뀐다(3.0: 23개 함수, `WasmSuiteTest/static-analysis/p2-probe`).
- `maude_disjoint`: clause마다 complement 조건 없이 번역한다(`translator/decd.ml` `disjoint_clauses`). `otherwise`
  clause가 있으면 Unsupported. 정답지에서 빼면 2.0/3.0 `$vcvtop__`에서 "an earlier clause has a case premise inside a
  premise"로 실패한다.
- 손으로 단 목록은 일관된 기준이 아니다. 예:
  - `$initdata(s, mi, eps, eps)` / `(s, mi, i i'*, (b*) (b'*)*)`: 두 list 길이가 다르면 결과 없음 → `maude_kind` 있음.
  - `$allocglobals(s, eps, eps)` / `(s, gt gt'*, val val'*)`: 같은 모양 → `maude_kind` 없음.
  - upstream SpecTec의 `hint(partial)`과도 다르다. 3.0: 둘 다 10, `partial`만 8, `maude_kind`만 13.

  그래서 정답지와의 차이는 "분석기 오류"로 바로 세지 않고 사례마다 분류한다.

## 2. `maude_kind` 명세

1. **질문**: 함수 f가 선언된 입력 타입의 어떤 값에서 결과가 없을 수 있는가 (may).
2. **lattice**: 함수마다 Bool(`false` = 항상 결과 있음 ⊑ `true` = 없을 수 있음). P1과 같은 곱 lattice.
3. **판정 (Mercury "can fail" 규칙)**: f는 다음 중 하나면 `true`.
   - (a) **clause가 입력을 다 덮지 못함**: 첫 인자부터 Mercury의 switch처럼 본다. 어떤 인자 자리에서 clause들의 패턴이
     그 타입의 생성자를 전부 덮으면(변수 패턴은 전부 덮음) 각 갈래로 나눠 다음 인자를 본다. 덮지 못하는 갈래가 있으면
     `true`. 숫자 literal(`32`, `64`)은 유한 개로 `nat`을 덮지 못한다. list는 `eps`와 `x x'*` 두 생성자로 본다.
     `otherwise` clause가 있으면 덮는다(그 clause의 패턴이 변수일 때).
   - (b) **고른 clause의 premise가 실패할 수 있음**: 비교(`if i' <= j`), 반박 가능한 패턴과의 등식(`if func = FUNC ..`에서
     타입 생성자가 여럿일 때), relation premise, `<-` 선택.
     새 변수에 값을 넣기만 하는 등식(`if s_1 = e`)은 실패하지 않는다(e가 실패하지 않으면).
   - (c) **식이 실패할 수 있음**: 아래 §3에서 범위를 정한다.
   - builtin 함수는 본문이 없으므로 판정하지 않는다(`false`, 사용자 책임). 고정점: P1과 같은 worklist, 시작은 모두
     `false`. 재귀 호출은 그 함수의 현재 값을 쓴다.
4. **건전성 주장**: (a)–(c)가 "결과 없음"이 생기는 길을 모두 덮으면, `false`인 함수는 항상 결과가 있다. 덮지 못하면
   `true`(안전한 쪽). 정밀하지 않은 판정(예: 모양을 모르는 패턴)은 `true`로 둔다.

## 3. 결정이 필요한 것: (c)의 범위

식 중에는 결과가 없을 수 있는 것이 많다: 함수 호출(`$signif(N)`), 범위 밖 index(`s.FUNCS[a]`), slice, update,
`!`(none), `nat` 뺄셈 등. 두 가지 선택지가 있다.

| | (A) 결과 쪽 식도 센다 | (B) premise 안의 식만 센다 |
|---|---|---|
| 예 | `def $M(N) = $signif(N)` → `$M`도 `maude_kind` | `$M`은 아님. `if s_2 = $initdata(..)`처럼 premise에서 실패하면 셈 |
| 이유 | `->` 선언이면 `M(7)`은 sort `Nat`인데, 등식 `M(7) = signif(7)`의 정규형 `signif(7)`은 kind뿐이다. 정규형이 같은 값의 항들 중 가장 작은 sort를 가져야 한다는 sort-decreasing 조건이 깨져서 Church-Rosser 이론이 아니다(Maude 3.5.1 매뉴얼 §4.7). (A)는 이 경우를 막는다 | premise가 실패하면 등식이 아예 적용되지 않아 `f(a)`가 junk로 남는다. 결과 식 실패는 `f(a)`를 오류 항으로 계산해 버리므로 실행에서는 junk가 남지 않음 |
| 정답지와 | 훨씬 많이 붙음(index·호출이 흔해서) | 정답지와 가까움 |

**결정: (A)** (2026-12-09). AGENTS.md의 "생성 Maude는 수학적으로 정확해야 한다"에 맞는 쪽이다. 대신 정답지보다 많이 붙고, 생성
Maude에서 `~>` 연산자가 늘어난다. 늘어난 만큼 테스트가 그대로인지는 P5에서 확인한다.

## 4. `maude_disjoint` 명세

1. **질문**: f의 clause 중 두 개가 같은 입력에 동시에 적용될 수 있는가. "없음"이 증명되면 hint를 단다 (must).
2. **언제 다나**: (i) `otherwise` clause가 없고, (ii) 머리 패턴이 겹치는(unify되는) clause 쌍이 있고(없으면 hint가
   의미 없음), (iii) 겹치는 모든 쌍이 아래 방법으로 서로 배타적임이 증명될 때.
3. **증명 방법** (겹치는 쌍마다, 두 머리를 unify한 뒤):
   - **기본 (Mercury switch)**: 두 clause가 같은 식을 서로 다른 생성자와 비교한다.
     예: clause 1의 `$halfop(..) = eps`와 clause 2의 `$halfop(..) = half`(값 있음). 같은 함수에 같은 인자이면 결과가
     하나이므로(P1에서 rule이 아닌 함수) 둘 다 참일 수 없다.
   - **확장 (함수 요약)**: 서로 다른 함수 g, h에 같은 인자로 `g(x) ≠ eps`와 `h(x) ≠ eps`가 함께 요구될 때, g와 h의
     clause를 같은 입력 생성자끼리 짝지어 결과의 "비었음/있음/모름"을 비교한다. 모든 짝에서 하나가 "비었음"이면 배타적.
     `$vcvtop__` 2·3번 clause가 이 경우다(`$halfop`, `$zeroop`의 vcvtop 생성자별 표).
     추상 값은 {비었음, 있음}의 powerset(SPA 4장), 함수 결과는 입력 생성자별 요약(SPA §8.4 functional approach).
     g의 clause는 순서와 premise를 무시하고 머리가 맞는 것을 모두 본다(가능한 값을 넓게 잡으므로 건전).
4. **건전성**: 증명이 안 되면 달지 않는다. 그러면 번역이 Unsupported로 멈추고 사용자가 직접 단다(계획 §1).
5. 확장 부분은 문헌에 그대로 있는 규칙이 아니므로 구현 후 semantic-reviewer가 한 번 검토한다(계획 P2).

## 5. 출력과 완료 조건

- `main.exe infer`가 `maude_rule`에 이어 `maude_kind`, `maude_disjoint`도 이유와 함께 낸다.
  예: `$signif  maude_kind  heads: 32, 64 do not cover nat`.
- 1.0/2.0/3.0 정답지와 대조하고, 차이마다 "정답지 누락 / 분석기 초과(이유) / 분석기 오류"로 분류한다.
- 분석기 결과로 바꾼 hint로 번역해 Maude 로드와 기존 테스트(`test/spectec_to_maude.sh`와 같은 로드 검사)를 확인한다.

## 6. 같이 읽을 곳

- Mercury 매뉴얼 "Determinism checking and inference": can fail, switch, 최소 고정점.
- SPA 4장 powerset lattice, §8.4 functional approach(요약): `maude_disjoint` 확장.
- Maude 매뉴얼의 kind와 오류 항: `~>` 선언의 의미.

## 7. 구현하면서 정한 것 (`static_analysis/maude_kind.ml`, `maude_disjoint.ml`)

`maude_kind`:
- 안전한 clause = premise가 하나도 실패하지 않는 clause. 안전한 clause들의 머리가 입력을 다 덮고, 어떤 clause의 결과 식도
  실패하지 않으면 `false`. 덮기 검사는 Maranget의 패턴 행렬 검사이고, 못 덮으면 그 입력 예(witness)를 이유로 낸다.
- 머리에서 두 번 나오는 변수는 같음 검사라서 덮지 않는 것으로 본다. `x*`, `x?`, `b^n`(n이 새 변수)은 전부 덮는다.
  `(x : Jnn <: lanetype)`은 `Jnn`의 생성자들로 펼친다. 타입 family의 생성자는 모든 instance의 합으로 본다.
- `nat` 나머지는 나누는 수가 0이 아님이 보이면(literal, `2^N` 등) 실패하지 않는다.
- `e^n`은 길이 식 n도 본다. option끼리의 `++`, record 합성(`+++`), `=++`는 list(와 list만 가진 record)일 때만 실패하지
  않는다. 반복 premise 안에서는 반복 출력 변수만 새로 묶인다(다른 변수는 다음 반복에서 같음 검사가 된다).
- `x* y`는 비지 않은 list를 덮지만 `x* y z`는 길이 2 이상만 덮는다. 부분 타입 패턴은 그 타입이 instance 하나인
  variant이고, 인자가 있는 case는 두 타입에서 인자 타입이 같을 때만 펼친다.
- builtin과 clause가 없는 함수(`$utf8`처럼 번역기 builtin Maude 파일에 구현됨)는 판정하지 않는다. 이들을 부르는 식은
  source에 `maude_kind`가 있을 때만 실패할 수 있다(판정은 사용자 몫).
- 방향: `maude_kind`는 빠뜨리면 안 되고 더 붙는 것은 괜찮다. 빠지면 `->` 선언의 멈춘 호출이 결과 sort의 값이 되어
  실행이 틀린다(실측: "증명된 것만" 붙인 실험에서 `$growtable`이 빠져 3.0 `table_grow`가 WRONG_RESULT). 더 붙으면 `~>`가
  될 뿐 계산은 같다. "결과가 있는가"는 일반적으로 결정 불가능하므로 정확히 맞게 붙일 수는 없고, 불필요한 것을 줄이는
  규칙을 더해 간다. 줄이는 규칙은 "그 입력에 결과가 있다"를 증명할 때만 hint를 뺀다.
- 유효한 입력(첫 정밀화 규칙): 매개변수 타입이 다른 매개변수에 대한 type family(`testop_(numtype)`)이면, 그 값은
  매개변수가 맞는 instance의 case 중 하나다. 그래서 유효한 입력은 instance마다 만든 벡터(instance 인자 패턴 + 그
  instance의 case) 중 하나에 맞고, coverage는 이 벡터마다 Maranget usefulness로 본다. 예: `$testop_(F32, ..)`는
  `testop_(F32)` instance가 없어 유효한 입력이 아니다. 벡터는 실제보다 넓게 잡고(모르는 패턴은 wildcard, case
  premise 무시), 매개변수 자신의 타입에 없는 생성자는 뺀다(`$const`의 `lit_(packtype)`).
- rewrite 함수(`maude_rule`, membership choice)에는 달지 않는다: request sort로 선언되어 멈춘 호출이 결과 sort의 값이
  아니다. 이들을 부르는 식은 실패할 수 있다.
- def 파라미터가 있는 함수에는 달지 않고 진단으로 보고한다. 번역기가 그런 함수의 `maude_kind`를 받지 않는다
  (`translator/def.ml` `check_hints`; 특수화된 복사본에 붙는다. 3.0의 복사본 53개는 번역기가 case premise로 이미 `~>`로 선언한다). def 파라미터 호출은 실패할 수 있다고 본다.
- 정밀하지 않은 곳(더 붙음, 건전함): 서로 보완하는 비교(`<=`/`>`)를 모른다. 타입 family instance별 생성자를 모른다
  (`$halfop`). 여러 list를 함께 도는 반복의 길이가 같음을 모른다. `int`→`nat` 변환의 부호를 모른다.

`maude_disjoint`:
- 두 머리를 변수 이름을 갈라 unify한 뒤 premise의 `if` 등식(`/\`로 나눔)만 본다. 생성자 아닌 식(호출, 연산)은 무엇과도
  같을 수 있다고 본다(unify 성공). 순환 binding은 버린다(제약을 버리면 해가 늘 뿐이다). 인자 하나인 case는 unboxed라서
  같은 case의 인자 수가 다를 수 있다(`FOO p`, `FOO (1, 2)`): 이름이 다를 때만 다른 값으로 본다.
- switch: 같은 결정적 식을 unify되지 않는 패턴과 비교하거나, 한쪽이 `e = p`, 다른 쪽이 `e =/= p`.
- summary: `g(a) = p`와 `h(a) = q`. g, h는 builtin·rewrite가 아니고 clause가 있어야 한다.
- 검증 예: `WasmSuiteTest/static-analysis/p2/synthetic/t.spectec`(기대값은 주석), `$zeroop` 변형(`p2/mutant`), 리뷰 반례
  (`p2/review-probes`).
