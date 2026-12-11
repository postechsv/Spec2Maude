# Hint 카탈로그: 변형 → 필요한 성질 → hint → 충분조건

[HINT_ANALYZER_PLAN.md](HINT_ANALYZER_PLAN.md) 5절 1번의 결과입니다. 6절 초안을 번역기 코드와 작은 반례 실험으로 확인했습니다.

- 기준: Spec2Maude `ac94567`, Maude 3.5.1.
- 실험: `WasmSuiteTest/spec2maude-results/20261211-catalog/` (`README.md`에 실험마다 결과와 source 기대값, `run.sh`로 재실행).
- 코드 위치는 `파일:줄`입니다. 번역기는 `translator/`, 분석기는 `analyzer/`입니다.

## 읽는 법

hint 하나가 틀리는 방법은 두 가지입니다.

- **누락**: 필요한 곳에 hint가 없습니다.
- **여분**: 성질이 성립하지 않는데 hint가 있습니다.

각 방향의 결과는 셋 중 하나입니다.

- **같음**: 번역 결과가 source 의미와 같습니다(정밀도나 속도만 다름).
- **거부**: 번역기가 `Unsupported`로 멈춥니다. 틀린 Maude는 나오지 않습니다.
- **위험**: 번역은 되지만 source와 다른 결과가 나옵니다.

분석기는 "위험" 쪽을 피해야 합니다. 그 방향의 판정에만 증명(또는 `ASSUMED` 표시)이 필요합니다.

## 1. 요약 표

2단계(정식화) 뒤에 갱신했습니다(2026-12-11).

- "충분조건" 칸은 테크랩(`analyzer/techrep/`)의 판정 규칙을 줄인 것입니다.
- "분석기 지금" 칸은 현재 코드가 그 규칙보다 덜 보는 곳입니다. 모두 작은 반례로 확인했고, 고치는 것은 3단계입니다.

| 변형 (번역이 하는 일) | 필요한 성질 | hint | 충분조건 (테크랩 판정) | 테크랩 | 누락 | 여분 | 분석기 지금 |
|---|---|---|---|---|---|---|---|
| 함수를 `->` op으로 선언 | 선언된 IL 타입의 모든 입력에 결과 | `maude_kind` (없을 때 `->`) | (K1) 실패하지 않는 clause head가 입력 전체를 덮음(Maranget), (K2) 결과식에 실패 지점 없음, 부르는 함수가 total(최소 고정점). 실패하지 않는 binding은 변수 한 번씩·injection 없음. option `++`, def 파라미터 호출, `e^n` 길이식, 번역기가 자동 `~>`로 만든 함수 호출도 실패 지점 | `coverage.tex` | **위험**: 가짜 값 | 같음 | 4단계에서 고치고 핵심만 남김 (산술·membership·호출 특수화 제거) |
| clause의 "앞 clause 아님" 조건 생략 | 한 입력에서 선택되는 clause가 많아야 하나 | `maude_disjoint` | 이름을 겹치지 않게 바꾼 뒤 겹치는 모든 쌍에서 조건이 모순(C1 비교, C2 패턴 충돌, C3 호출 펼침). rule로 번역되는 호출이 조건에 없을 것 | `pairs.tex` | 같음 | **위험**: confluent하지 않은 등식 | 3단계에서 고침 |
| relation을 계산 등식 `R(in) = out`으로 | 입력마다 출력 하나 (함수성) | `maude_compute` | (F1) rule 쌍의 입력 충돌, (F2) rule마다 바인딩이 결정적(모호한 패턴 없음, free index 없음, membership 없음) | `analysis.tex` | 아래 check 참고 | **위험**: 결과를 잃음 → 못 보이면 `ASSUMED` | 5단계에서 고침 |
| relation을 검사 등식 `R(args) = true`로 | 쓰이는 곳마다 모든 인자가 묶임 | `maude_check` | 모든 사용에서 인자가 묶임 + 검사 등식이 종료 | `analysis.tex` | 거부 | 거부 | 종료성은 가정(A2); 자기 결론을 그대로 premise로 쓰는 rule만 잡음 |
| 출력만 검사하는 재귀 rule을 별도 검사 op로 | `R-sub(in, o)` ⟺ `R: in : o`, 출력 미바인딩 사용은 `c(in)`로 충분 | `maude_subsume` | (S0) head 입력은 서로 다른 변수, S의 인자는 입력으로만 정해짐, 부전제는 `o'`와 무관, (S1) 함수성, (S2) 이행성(T1/T2, 타입을 지키는 매칭), (S3) 계산 출력에서 반사성과 부전제, (S4) 출력 미바인딩 사용은 내부 premise뿐 | `pairs.tex` | 거부 | **위험**: 결과를 잃음 | 3단계에서 고침 (S1은 5단계에서 F2를 고쳐 해결) |
| 함수를 rewrite rule로 | 결과가 실행 premise(또는 그런 함수 호출)로 정해짐 | `maude_rule` | 실행 premise나 rule 함수 호출이 호출 관계로 전파(최소 고정점) | `analysis.tex` | 거부 | 같음 (부르는 등식은 거부) | 구멍 없음 |
| heating/cooling 번역 | 직접 번역과 같은 의미 | `k_heatcool` | 분석기는 선택만 함. 두 번역이 같다는 것은 번역기 계약(가정) | `shapes.tex` | 같음 (직접 번역) | 거부 | rule 호출 조건이 있는 rule도 골라 거부됨(안전) |
| focus 검색 조건 | focus 길이를 정하는 premise가 focus rule 조건에 있음 | `identifyFocus` | 열린 길이 변수(sequence 타입 변수 포함)에 의존하는 premise와 그 binder 전부 | `analysis.tex` | **위험**: 가짜 stuck 상태 | 같음 | 5단계에서 고침 |
| 타입을 sort로 | sort를 가진 항 = 그 타입의 값 | `maude_sort`/`subsort` | sort는 variant 타입만, subsort 간선은 같은 case 포함(같은 payload·premise, binder는 위치로 맞춤), 공유 생성자는 owner마다 payload·premise가 같음 | `shapes.tex` | 거부 또는 같음 | sort: 같음 / **subsort: 위험** (틀린 간선) | 6단계에서 고침 (번역기 쪽 2개는 남음) |
| 필드를 map/array로 | 표현이 정준적이고 모든 사용을 정확히 계산 | `maude_map`/`array` | 사용이 모두 지원 목록(slice update는 같은 길이만), array는 원소 타입이 0을 허용 | `shapes.tex` | 같음 (list) | 거부 | 6단계: 길이를 못 보이면 ASSUMED (Wasm BYTES가 여기 해당) |
| premise 생략 / 이행 규칙 제한 | 외부 가정 | `maude_assume`/`trans` | 고정 목록 | - | 거부 또는 다른 번역 | 가정이 틀리면 위험 → 항상 `ASSUMED` | - |
| 본문 없는 함수 | 손 구현 | `builtin` | 사용자 몫 | - | - | - | - |

힌트와 무관한 번역기 문제(2단계에서 발견, 3절 1b–1f):

Wasm 스펙 확인(2026-12-11, `spectec/wasm-{1.0,2.0,3.0}`를 grep하고 생성된 `output.maude`를 확인):

- 실제 Wasm 입력에서 결과가 달라지는 것은 없습니다.
- 모양만 있는 것은 두 개입니다.
  - `otherwise` 앞에 `$signed_` 조건(2.0/3.0의 `iabs_` 등 4개): iN 값에서는 늘 정의됩니다.
  - `$default_(t) =/= eps`(3.0 `Defaultable`): `$default_(BOT)`이 정의되지 않습니다. BOT은 모듈에 쓸 수 없습니다.
- 나머지 여섯은 모양이 없습니다.


- `otherwise` 앞 조건에 값이 없을 때 formal과 다름.
- `=/=`가 값 없는 항에도 참.
- option `++`.
- 모호한 바인딩을 가진 함수 clause.
- 길이가 다른 slice update.
- sibling 필드가 있는 record pattern.
- list용 교집합 sort를 생성자에 씀.
- 사람이 단 subsort를 검사하지 않음.

6절 초안과 달라진 점:

- `maude_check`의 "확인 필요": 양쪽 모두 거부입니다. check는 번역기가 받아들이면 항상 의미가 같습니다. 위험은 compute 쪽 함수성에만 있습니다.
- `maude_subsume`: 초안의 "이행성"만으로는 부족합니다(3절 발견 1).
- `maude_rule`: 양쪽 모두 거부 또는 같음입니다.
- `identifyFocus`: 누락이 위험하고, 여분은 같음입니다.
- `maude_sort`/`subsort`: 누락은 `k_heatcool`과 함께일 때만 거부입니다. 틀린 subsort는 미확인으로 남습니다.

## 2. 항목별 근거

### `maude_kind`

- 번역기: `decd.ml:10-17`, `decd.ml:19-31`에서 화살표를 정합니다(`Prescan.is_partial_def`, `prescan.ml:1352-1353`). case premise가 있는 함수는 hint 없이도 `~>`입니다(`def.ml:840-845`의 `partial_defs`).
- 분석기: `kind.ml` (`analyze` 877, `judge` 749, Maranget `covers` 131, 실패 지점 `fails` 313).
- 실험:
  - `kind-missing`: `$f(0) = 1`뿐인데 hint가 없습니다. `f(3)`이 sort `Nat`을 가지고, `Step(3) =>! f(3)`이 값처럼 끝납니다. source에서는 `Step(3)`이 갈 곳이 없습니다. `$growtable` WRONG_RESULT와 같은 꼴입니다.
  - `kind-present`: `f(3)`은 kind에 남고 `Step(3)`은 멈춥니다(맞음).
  - `kind-extra`: total 함수에 hint를 달아도 `f(3) = 4`가 sort `NzNat`으로 나옵니다(같음).

### `maude_disjoint`

- 번역기: hint가 있으면 `disjoint_clauses`(`decd.ml:504-516`, `decd.ml:539`)가 complement 없이 등식을 만듭니다. hint가 없으면 `ordered_clauses`(`decd.ml:419-500`)가 앞 clause의 complement를 붙입니다(`complement`, `decd.ml:167-238`). complement를 만들 수 없는 모양은 마지막 clause면 `[owise]`, 아니면 거부입니다.
- 분석기: `disjoint.ml` (`exclusive` 174, `analyze` 185).
- 실험:
  - `disjoint-wrong`: 겹치는 `$f(0) = 1`, `$f(n) = 2`에 hint를 답니다. 둘 다 조건 없는 `eq`가 됩니다. `confluence.maude`에서 두 등식을 rule로 바꿔 search하면 `f(0)`의 normal form이 1과 2 두 개입니다. `red`는 두 순서(`-rev`) 모두 우연히 source 값을 줬지만, Maude 의미론은 이를 보장하지 않습니다.
  - `disjoint-missing`, `disjoint-missing-true`: complement가 붙고 결과가 맞습니다. 정말 배타적인 경우 complement는 중복일 뿐입니다.

### `maude_compute` / `maude_check`

- 번역기:
  - 정책: `prescan.ml:507-540` (`classify_relation`).
  - 선언: `reld.ml:1033-1066`. compute는 `op R : in ~> out`, check는 `op R : args ~> Bool`입니다.
  - rule: `reld.ml:212-222`. rule마다 `eq R(in) = out` 또는 `eq R(args) = true`가 됩니다.
  - 사용: `prem.ml:634-686`. check는 인자가 다 묶여야 하고, 아니면 거부합니다(`prem.ml:644-648`). compute는 입력이 묶여야 하고, 출력은 match하거나 이미 묶였으면 `out = R(in)`으로 비교합니다.
- 분석기: `relations.ml` (`premise_uses` 38, `functional` 205).
- 실험 (R: `0 : 1`과 `0 : 2`, 함수가 아님):
  - `check-unbound`: 출력이 안 묶인 사용에 check를 쓰면 거부됩니다.
  - `compute-nonfunctional`: `Step(0) =>!`이 `{1}`만 줍니다. source는 `{1, 2}`입니다.
  - `check-bound`: 출력이 묶인 사용에 check를 쓰면 `{7, 8}`로 맞습니다.
  - `compute-bound-nonfunctional`: 같은 사용에 compute를 쓰면 `{7}`만 나옵니다. `2 = R(0)`이 R(0)=1로 줄어 실패합니다.
- 결론: check는 받아들여지면 안전합니다. compute는 함수성이 있어야 하고, 분석기가 함수성을 못 보이면 `ASSUMED`인 것이 맞습니다.

### `maude_subsume`

- 번역기:
  - hint 읽기: `prescan.ml:479-484`.
  - 선언: `reld.ml:1059-1061`에서 check op `R-sub`를 추가합니다.
  - rule: `reld.ml:1101-1107`. hint가 달린 rule만 `R-sub`의 등식이 되고, 나머지 rule은 compute 등식 `R(in) = c(in)`이 됩니다.
  - 사용: 출력이 묶였으면 `R-sub(in, o)`입니다(`prem.ml:650-659`). 그러니 `R-sub(in, o) = true if M' := R(in) /\ S(M', o)`입니다. 출력이 안 묶였으면 `R(in)`, 즉 `c(in)` 하나뿐입니다(`prem.ml:661-686`).
- 분석기: `relations.ml` (`subsumptions` 118), `transitive.ml` (`prove` 240). S의 이행성만 봅니다.
- 실험 (`R/base: n : n`, `R/sub: n : m -- R: n : m' -- Sub: m' <: m`). source에서 Step(0)의 최종 상태는 `{10, 11, 12, 0, 1, 2}`입니다.

| 실험 | Sub | 분석기 | 번역 결과 | 잃는 것 |
|---|---|---|---|---|
| `subsume-nontrans` | `0<:1`, `1<:2` | `ASSUMED` | `{11, 0}` | 10 (반사성), 12 (이행성), 1, 2 |
| `subsume-trans-norefl` | + `0<:2` | **proven** | `{11, 12, 0}` | 10 (반사성), 1, 2 |
| `subsume-trans` | + `k<:k` | **proven** | `{10, 11, 12, 0}` | 1, 2 |
| `subsume-missing` | hint 없음 | - | 거부 | - |

`-analyzed` 실험은 hint를 지운 source를 분석기에 넣고, 그 출력을 번역한 것입니다. 결과가 같습니다.

### `maude_rule`

- 번역기:
  - hint가 있으면 request sort 헤더(`decd.ml:19-31`)를 만들고, clause를 `crl`로 번역합니다(`translate_rule_clause`, `decd.ml:383-416`).
  - hint가 없는데 실행 premise가 있으면 거부합니다(`decd.ml:45`).
  - rule 함수를 부르는 등식 clause도 거부합니다(`decd.ml:245-247`).
  - premise에서는 `RewriteCall`로 `=>` 조건이 됩니다(`prem.ml:783-790`).
- 분석기: `rewrites.ml` (`rule_definitions` 189, 호출을 따라 fixpoint).
- 실험:
  - `rule-missing`: 거부됩니다.
  - `rule-present`: `run(0) =>! 1`이고 `run(1)`은 멈춥니다(맞음).
  - `rule-extra`: 순수 함수에 hint를 달면 그 함수 자체는 같습니다(기존 `test/non-wasm/maude-rule-clause-order`). 그 함수를 부르는 등식 함수는 거부됩니다. 그래서 분석기의 호출 전파가 필요합니다.

### `k_heatcool`

- 번역기: `heatcool.ml` (머리 주석 1-19), hint 읽기 `hintd.ml:827-828`. 이 hint가 달린 rule은 `reld.ml`의 직접 번역에서 빠집니다(`reld.ml` `translate`의 `include_rule`).
- 분석기: `rewrites.ml` (`heatcool` 102). 표시는 `choice`입니다.
- 실험: `heatcool-absent`(hint 없음)이 `focus-present`와 같은 결과입니다. 일반 동치는 설계상 주장이고, 증명은 2d 몫입니다.

### `identifyFocus`

- 번역기:
  - 고른 premise 읽기: `hintd.ml:995-1021` (`selected_premises`). 범위 밖 번호는 거부합니다(기존 `identify-focus-premise-range`).
  - focus pattern: `heatcool.ml:297-310`. 입력 pattern에 고른 premise를 더합니다.
  - focus rule: `heatcool.ml:416-455`. `rl identifyFocus(C[l p r]) => ...`와 `eq identifyFocusContext(...) = true`를 같은 조건으로 만듭니다. rewrite 조건은 거부합니다.
  - heating 조건: `heatcool.ml:263-266`.
- 분석기: `focus.ml` (`deciding` 142, 중복 focus 수리 `repair` 406).
- 실험 (기존 `identify-focus-premise` 기반):
  - `focus-missing`: `Step(1 ; ONE TWO POP)`에서 맞는 상태 `1 ; ONE MARK` 외에, `Step(1 ; POP) ~> hole-Step-ctxt(...)` 같은 stuck 최종 상태가 2개 더 나옵니다. `n = z`를 확인하지 않고 split하기 때문입니다. model checking에서는 가짜 deadlock입니다.
  - `focus-extra`: rule 자신의 premise `z < 9`를 더 골라도 결과가 같습니다. 고른 premise는 rule의 조건이라 rule이 적용되는 곳에서는 항상 성립합니다.

### `maude_sort` / `maude_subsort`

- 번역기:
  - hint 읽기: `hintd.ml:143-170`. subsort는 양쪽 모두 `maude_sort`여야 합니다.
  - 검사: `hintd.ml:277-283`은 순환만 검사합니다. IL subtype인지는 검사하지 않습니다.
  - heating group은 `maude_sort` 타입의 sequence 안에 있어야 합니다(`hintd.ml:1209-1212`).
  - `maude_sort` 타입의 guard는 남깁니다(`term.ml:1120-1124`).
- 분석기: `sorts.ml` (`Il.Eval.sub_typ`로 subsort를 정함).
- 실험:
  - `sort-missing`: `k_heatcool`과 함께면 거부됩니다.
  - `sort-missing-direct`: `k_heatcool` 없이 직접 번역하면 결과가 같습니다.
  - `sort-extra`: `config`에도 sort를 달아도 같습니다.
  - `subsort-wrong`: `val`에 `instr`에 없는 case를 넣으면 SpecTec frontend가 rule을 거부합니다. 의미 차이는 시험하지 못했습니다.

### `maude_map` / `maude_array`

- 번역기: `hintd.ml:168-200`이 sequence 필드와 단형 record만 받습니다. 지원하지 않는 사용은 거부합니다(`term.ml:442`, `term.ml:498`).
- 분석기: `stored.ml` (`supported` 373, array의 0 조건 `zero_element` 65).
- 실험:
  - `stored-map-slice`: map 필드의 slice 읽기는 거부됩니다.
  - `stored-array-slice`, `stored-none-slice`: 둘 다 `# 8 # 9`입니다.
  - 기존 `stored-field-arg-pattern`: array 필드의 record pattern은 거부됩니다.
- 미확인: array는 0인 칸을 저장하지 않습니다. 분석기는 원소 premise가 0에서 성립할 것을 요구하지만, 번역기는 이를 검사하지 않습니다. 이것이 의미에 영향을 주는 경우는 찾지 않았습니다.

### `maude_assume` / `maude_trans`, `builtin`

- `maude_assume`: `def.ml:600-640`(`omit_assumed`)이 premise를 지웁니다.
- `maude_trans`: `prescan.ml:487-503`, `reld.ml:940-1022`(`translate_trans`)가 이행 rule을 증인 목록으로 제한합니다.
- 둘 다 가정이 틀리면 premise나 유도가 빠지므로 구성상 위험합니다. 분석기는 항상 `ASSUMED`로 표시합니다(`annotate.ml` `fixed` 26). 실험은 하지 않았습니다.
- `builtin`: `decd.ml:519-529`. op은 builtin 파일이 선언하고, `maude_kind`를 같이 달면 거부합니다. 분석 대상이 아닙니다.

## 3. 발견

1. **`maude_subsume`의 충분조건이 부족합니다 (확인됨).** 분석기는 S의 이행성만 봅니다. 번역(`prem.ml:650-686`)이 맞으려면 세 가지가 더 필요합니다.
   - S가 계산 출력에서 반사적: `S(c(in), c(in))`. 아니면 base rule로 유도되는 출력의 검사가 실패합니다(`subsume-trans-norefl`에서 10을 잃음).
   - 출력이 안 묶인 사용에서는 `c(in)` 하나만 나옵니다. 그래서 그런 사용은 subsume rule 자신의 안쪽 premise뿐이거나, 그 뒤에 출력을 S로 위쪽 검사해야 합니다(`subsume-trans`에서 1, 2를 잃음).
   - 위 두 경우에 분석기는 `proven`을 줍니다.

   Wasm 3.0은 이 조건들을 만족합니다.
   - `Reftype_sub`는 `Heaptype_sub/refl`로 반사적입니다.
   - `Ref_ok`의 사용 7곳 중 출력이 안 묶인 것은 `Ref_ok/sub`의 안쪽 premise(`4.1-execution.values.spectec:67`)뿐입니다. 나머지는 출력이 상수이거나, check인 `Val_ok`의 묶인 변수입니다.

   그러니 지금 Wasm 결과는 맞지만, 분석기의 `proven`은 근거가 부족합니다. 2c(formalize)와 3(구현)에서 판정 규칙에 두 조건을 넣어야 합니다.
1b. **`maude_compute`의 함수성 판정도 부족합니다 (2a에서 확인됨).** 분석기는 rule 쌍의 입력 충돌과 membership만 봅니다. rule 하나가 출력을 여러 방식으로 묶는 경우를 놓칩니다. 예: `R/prefix: n* : m* -- if n* = m* k*`에 분석기는 "proven functional"을 줍니다. 번역된 `ceq R(N*) = M* if M* K* := N*`는 `Step(1 2)`의 결과를 `nil` 하나만 냅니다. source 결과는 `eps`, `1`, `1 2`입니다(실험 `compute-split`). 판정 규칙은 `analyzer/techrep/analysis.tex`의 (F2)입니다. 패턴이 모호하지 않아야 하고, premise에서 쓰는 compute relation도 함수적이어야 합니다.
1c. **2a 리뷰에서 더 나온 구멍 (확인됨).**
   - `maude_compute` 함수성: 두 경우를 놓칩니다.
     - checked premise의 free index(`C: |- v*[i]`)를 열거로 묶는 경우(`review-idx`).
     - computed premise의 출력 패턴이 모호한 경우(`Id: v* : v_1* v_2*`, `review-outpat`).
   - `identifyFocus`: 분석기가 고르는 premise 집합이 너무 작습니다.
     - sequence 타입 변수 part(`vals POP -- if |vals| = z`)를 놓칩니다.
     - `Seq` 변수에 의존하는 뒤 premise(`k = |instr_0*|` 다음 `k = z`)도 놓칩니다.
     - 둘 다 가짜 stuck 상태를 만듭니다.
   - `maude_check`: 재귀 rule이 있으면 check 등식이 종료하지 않을 수 있습니다(`P/rec`). 분석기는 종료성을 보지 않습니다.
   - 판정 규칙과 보조정리는 `analyzer/techrep/analysis.tex`에 고쳐 넣었습니다. 실험은 `README.md`의 "2a review" 절에 있습니다.
1d. **2b(`maude_kind`) 리뷰에서 나온 구멍 (확인됨, 2026-12-11).** 분석기가 `maude_kind`를 빠뜨려 결과 없는 호출이 sort를 갖는 경우입니다.
   - `irrefutable`: 같은 변수 반복(`(k, k) = (n, m)`), binding 안의 injection.
   - head의 injection: payload가 더 좁은 경우, record 타입.
   - 번역기가 자동 `~>`로 만든 함수(case premise)의 호출자가 total로 판정됩니다.
   - `def` 파라미터 호출을 정의된 것으로 봅니다.
   - 길이 있는 반복 `1^($g(n))`의 길이 식을 검사하지 않습니다.
   - option `++`, option 필드가 있는 record 합성을 실패점으로 보지 않습니다.
   - `inputs`가 첫 dependent 파라미터만 instance로 나눕니다(입력의 IL 유효성은 미확인).
   - 번역기 쪽 불일치 2개(힌트 문제 아님): `-- if $g(n) =/= 0`는 값 없는 `g(3)`에도 참이 됩니다(Maude 내장 `=/=`). `x? ++ y?`는 formal로 결과가 없는데 번역은 길이 2 시퀀스를 냅니다.
   - 판정 규칙과 보조정리는 `analyzer/techrep/coverage.tex`에 고쳐 넣었습니다. 실험은 `README.md`의 "2b review" 절에 있습니다.
1e. **2c(`maude_disjoint`, `maude_subsume`) 리뷰에서 나온 구멍 (확인됨, 2026-12-11).**
   - `maude_disjoint`: 이름을 `'`만 붙여 바꿔서 변수가 겹칩니다(`$f(x', y)` / `$f(z, x)`). 그러면 두 clause가 같이 적용되는데도 hint를 붙입니다(`dis-capture`, `dis-collide3`).
   - `maude_subsume`: 아래를 검사하지 않습니다.
     - R/sub head가 모든 입력을 덮는지(`sub-head`).
     - S의 인자가 입력으로만 정해지는지(`sub-arg`).
     - 출력에서 반사성과 부전제가 성립하는지(`subsume-side`).
     - 출력 미바인딩으로 쓰는 곳이 없는지(`subsume-trans`).
     - T1 인자 일치(`trans-t1`), T2의 타입 보존(`trans-narrow`).
   - Wasm 3.0 `Ref_ok/sub`는 이 조건을 모두 만족합니다(손으로 확인).
   - 판정 규칙과 보조정리는 `analyzer/techrep/pairs.tex`에 있고, 실험은 `README.md`의 "2c" 절에 있습니다.
1f. **2d(sort, stored, heatcool) 리뷰에서 나온 구멍 (확인됨, 2026-12-11).**
   - sort: 분석기가 아래 경우에도 `maude_sort`/`maude_subsort`를 붙여 결과가 달라집니다.
     - 숫자 alias와 record에 sort를 붙임(`alias-nat`: 결과가 사라짐).
     - `sub_typ`가 더 넓은 payload를 허용함(`payload-an3`).
     - premise를 binder 이름 그대로 비교함(`binder`).
   - 번역기가 premise가 다른 생성자에도 list용 교집합 sort를 씁니다(`sort-premise`, 관측 차이는 못 보임).
   - 사람이 단 틀린 subsort는 번역기가 검사하지 않아 결과가 늘어납니다(`subsort-wrong-list`).
   - stored: 다른 길이로 slice update하면 map/array에서 값이 사라집니다(`stored-slice-len`). sibling 필드가 있는 record pattern은 parse 오류로 clause가 빠집니다(`st2`).
   - k_heatcool: 거부만 될 뿐 위험한 경우는 못 찾았습니다.
   - 판정 규칙과 보조정리는 `analyzer/techrep/shapes.tex`에 있고, 실험은 `README.md`의 "2d" 절에 있습니다.
2. **`maude_subsort`는 번역기가 IL subtype인지 검사하지 않습니다(`hintd.ml:277-283`).** 사람이 단 틀린 subsort는 결과를 늘립니다(`subsort-wrong-list`). 분석기 경로도 완전히 안전하지는 않습니다(1f).
3. 초안의 "확인 필요" 칸은 모두 채웠습니다. 증명이 필요한 "위험" 방향은 `maude_kind` 누락, `maude_disjoint` 여분, `maude_compute` 함수성, `maude_subsume` 여분, `identifyFocus` 누락입니다. 나머지는 거부되거나 같은 결과라 판정 규칙만 있으면 됩니다.

## 4. 2단계(formalize)로 넘길 것

- (a) mode/binding: check/compute(사용마다 묶인 변수), `maude_rule` 전파, `identifyFocus`(열린 길이와 binder).
- (b) 덮개: `maude_kind` 누락 쪽 건전성.
- (c) 쌍 비교: `maude_disjoint`, compute 함수성, `maude_subsume`(이행성 + 반사성 + 출력이 안 묶인 사용 조건).
- (d) 모양: sort/subsort(subtype), map/array(사용 목록), `k_heatcool`(직접 번역과의 동치).
