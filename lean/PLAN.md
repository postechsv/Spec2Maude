# Spec2Maude Lean 4 검증 계획

## 목표

SpecTec IL 스크립트 `S`와 Spec2Maude가 생성한 Maude 모듈 `M`이 같은 동작을
한다는 것을 Lean 4로 검사한다. 방법은 translation validation이다.

```
[일반 정의: 한 번 만들고 증명]                 [데이터: 넣고 실행]
 IL 의미 (Lean)      Maude 의미 (Lean)          Wasm IL (JSON)
        └── check + check_sound ──┘     ◀──    output.maude + builtins/backend
```

- `check : IL.Script → Maude.Module → Bool`
- `check_sound : check S M = true → S와 M이 같은 동작`
  (syntax: 값 인코딩 대응, def: 계산 결과 대응, rule: stuttering bisimulation,
  전체: LTL∖X 보존)
- OCaml 번역기는 증명 대상이 아니다. 번역기 출력이 증명 대상이다.

## 정해진 것

- 범위: 현재 번역 범위 안의 syntax, def, rule 전부.
- 기준 의미: SpecTec IL formal 정의 (upstream `spectec/doc/semantics/il/`).
  SpecTec 원본(EL)에는 formal 의미가 없으므로 쓰지 않는다. upstream README의
  TODO(LetPr, 치환, 재귀 서브타입, 매칭 guessing)는 1단계에서 기준을 정해 기록한다.
- WasmPi(POPL 2027, Lean 4)와 WasmCert는 증명 기준이 아니라 실행 비교 대상과
  related work로 쓴다.
- 위치: `Spec2Maude/lean/`. 번역기, 출력, 증명을 같은 커밋으로 묶는다.
- 툴체인: `lean-toolchain`과 `lake-manifest.json`에 고정된 Lean/Mathlib.

## 단계 (🔍 = 사용자 검토)

| 단계 | 내용 | 완료 기준 |
|---|---|---|
| 0 | 프로젝트 준비 | `lake build` 통과 |
| 1 🔍 | 기준 자료 고정, `MAP.md` (upstream judgment ↔ IL constructor ↔ OCaml 함수 ↔ Maude 모양), 현재 번역 범위 목록, TODO 기준 | 사용자 검토 |
| 2 | Lean IL AST (`ast.ml` 1:1), OCaml IL→JSON 덤프, Lean 임포터 | Wasm IL 전체를 읽고 개수가 OCaml과 같음 |
| 3 | Lean Maude AST + 파서 (출력이 쓰는 문법만) | `output.maude`, builtins, backend를 모두 읽음 |
| 4 🔍 | IL 의미 (upstream 받아쓰기) + 대조표 | 작은 예제 실행/증명 |
| 5 | Maude 의미 (매칭 modulo 공리, 방정식, 규칙) + `Assumptions.lean` | 작은 예제 증명 |
| 6 🔍 | 목표 정리 문장 확정 (증명은 `sorry`) | 사용자 검토 |
| 7 | 최소 조각의 `check` + `check_sound`, 실제 Wasm 데이터 실행 | `sorry` 0, 통과/거부 목록 |
| 8 | syntax 전체 | 〃 |
| 9 | def 전체 (`DecD` → `eq`/`ceq`, 부분 함수) | 〃 |
| 10 | 전제 (`IfPr`, `LetPr`, `RulePr`, `ElsePr`, `IterPr`) | 〃 |
| 11 | 반복 (`*`, `?`, `^n`) | 〃 |
| 12 | hint (`builtin` 등) | 〃 |
| 13 | `hint(k_heatcool)` (stuttering) | 〃 |
| 14 | 전체 조립, LTL∖X 보존, wasm-1.0/2.0/3.0 통과 표 | 재현 스크립트 |
| 15 | 실행 증거: Lean IL 의미 vs Maude, 선택으로 WasmPi 비교 | 불일치 분류 목록 |
| 16 | techreport | 정리, 통과 수, trusted base, 가정, 대조표, 재현 명령 |

## 규칙

- Lean 정의와 `check`에 Wasm 이름을 쓰지 않는다. Wasm은 입력 데이터로만 쓴다.
- `sorry`가 남은 단계는 완료가 아니다.
- 거부된 규칙은 숨기지 않고 사유와 함께 기록한다.
- 가정은 `Assumptions.lean` 한 곳에 둔다.

## 논문 주장의 범위

- 쓸 수 있는 것: "검증된 검사기가 SpecTec IL과 생성된 Maude 모듈을 받아들였고,
  N/M 규칙과 K/L 정의에 대해 (가정 X 아래) 같은 동작이 보장된다."
- 쓰면 안 되는 것: 번역기 자체의 올바름, `.spectec` 원본과의 일치, 통과하지 않은
  부분을 포함한 "Wasm 3.0 전체", SpecTec 스펙이 실제 Wasm과 맞는다는 것.
- Trusted base: Lean 커널 (`native_decide` 사용 시 컴파일러), IL JSON 덤프와
  Maude 파서, Maude 구현, builtin 가정, confluence/termination 가정,
  IL/Maude 의미의 받아쓰기 (대조표와 실행 비교로 보강).

## 진행 기록

- 2026-12-09: 0단계. Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`.
  1단계는 다른 세션이 최신 SpecTec을 받아오는 중이라 보류. 기준 리비전은 그
  작업이 끝난 뒤 정한다.
- 2026-12-09: 1단계 초안. 기준 리비전 `b07507e8` (`../spectec/REVISION`과 같음).
  formal IL 파일은 `upstream/il-semantics/`, 구문 사용량은 `upstream/inventory/`,
  대응표와 결정 후보는 `MAP.md`. 주요 발견: formal 문법이 `ast.ml`과 다름
  (`toFormal` 필요), formal `ELSE`는 무조건 참이라 rule의 otherwise 의미와 다름,
  `LetPr`/`TheE`/`TextE`/`List1`/`GramD`는 Wasm에서 사용 0. MAP.md 7절 e, f, h와
  8절은 사용자 검토 대기.
- 2026-12-09: MAP.md 7절 e, f, h와 8절 확정.
- 2026-12-09: 2단계. `bin/il2json.ml`(OCaml IL→JSON), `IL/Ast.lean`(ast.ml 1:1),
  `IL/Json.lean`(임포터). `scripts/check-il-import.sh`: Wasm 1.0/2.0/3.0 모두
  constructor 집계가 OCaml과 같고(112/116/127 키), decode→encode가 입력 JSON과 같음.
  음성 검사: 숫자 하나를 바꾼 JSON은 round-trip 실패. f의 번역기 판단 비교는
  `toFormal`이 필요해 4단계로 옮김 (MAP.md 7절 f 조사 결과).
- 2026-12-09: 3단계. Maude 혼합 구문을 직접 파싱하지 않고, 모델 검사와 같은
  `translator/backend/main*.maude`를 Maude 3.5.1로 load한 뒤 META-LEVEL
  `upModule`/`upView` 결과를 읽는다 (`scripts/export-maude.sh`, Warning/Advisory 0).
  `Maude/Meta.lean`(메타항 토큰/트리), `Maude/Ast.lean`(모듈 AST),
  `Maude/Import.lean`(메타항 ↔ AST). `scripts/check-maude-import.sh`: 1.0/2.0/3.0의
  모든 추가 모듈·view와 평탄화한 `WASM-BUILTINS`(20/21/21개)를 읽고 다시 출력한
  토큰열이 Maude 출력과 같음. `SPEC2MAUDE-GENERATED`의 op/eq/rl 개수가
  `translator/generated/**/output.maude` 텍스트의 줄 개수와 같음
  (3.0: 1164/2002/377, 2.0: 698/1176/215, 1.0: 389/542/103). 음성 검사:
  `__(ctor)`처럼 Maude가 쓰지 않는 형태는 DIFF, 모르는 문장 머리는 오류.
  membership axiom과 문자열은 출력에 없음. view는 아직 구조화하지 않고 메타항으로 보관.

- 2026-12-09: 4단계. upstream formal IL을 `Spec2MaudeLean/Formal/`에 받아씀:
  `Syntax`, `Prelim`, `Subst`(치환/refresh 관계 `SubstR`, 99개),
  `Semantics`(축약·타이핑·`Ok_subst` 전체를 한 귀납 판단 `Holds`로, 435개). upstream과의
  차이(DEV D1–D18 오타, GAP G1–G3)는 MAP.md 9절. `scripts/check-formal-rules.sh`: upstream
  규칙 429개와 `Holds` 이름이 분할 4/추가 3/생략 1 말고는 같음 (음성 검사: 이름 하나를
  바꾸면 FAIL). `FromIL`(`toFormal`, 구조적 재귀라 전함수): `lake exe il-to-formal`이
  1.0/2.0/3.0 모두 성공 (TYP/REL/FUN 88/36/132, 142/41/216, 186/85/440).
  `Examples.lean`(`sorry` 0): `1+2 ~>* 3`, 규칙 하나짜리 relation `R: 0` 성립,
  `$f(0)=1; $f(n)=n`에서 `$f(2) ~>* 2` (G1/G2 필요). 결정 f: 모든 IterPr generator는
  pull (rule 양화 변수). 결정 e는 아직 upstream `ELSE ~> IF true` 그대로이며 10단계에서
  정함. 사용자 검토 대기.
- 2026-12-09: 5단계. `Maude/Semantics.lean`: 공리(`assoc`/`comm`/`id:`/`iter`) 위의
  같음 `AxEq`(겹친 연산자는 선언과 kind별로), 정렬 `HasSort`, 매칭 `Match`(σ(p) =_A t,
  여러 개일 수 있음), 방정식 한 걸음 `EqStep`(조건 `=`, `:=`, `:`, `owise`는 매뉴얼
  4.5.4의 변환대로), 규칙 한 걸음과 전이 `Step`(frozen, 재작성 조건 `=>`).
  `owise`와 `=/=`는 "적용 안 됨"이라는 부정이라 귀납 정의에 넣을 수 없어, Maude의
  `reduce` 함수를 매개변수로 두고 `Maude/Assumptions.lean`에서 가정한다
  (결과는 canonical form, Church–Rosser·종료). built-in(`special`) 연산도 가정으로
  둔다 (지금은 `_+_`, `_==_`, `if_then_else_fi`만; 실제로 쓰이는 33개는 12단계).
  `Maude/Examples.lean`(`sorry` 0): 리스트 결합/항등, 한 패턴의 서로 다른 두 매칭,
  보통 방정식, `owise` 방정식, 규칙 뒤 `reduce`까지의 전이.
  `lake exe maude-fragment`: 1.0/2.0/3.0의 평탄화 모듈이 모델링한 범위 안에 있음
  (membership 0 — 2026-12-10의 builtins 변경 뒤로는 62/78/100, 아래 2026-12-22 절 —, idem 0, owise 21/29/41, 재작성 조건 8/10/12). 처음에는 공리를 이름으로만
  찾았는데, 이 검사가 `_+_`, `_*_`, `_;_`, `max`, `min`이 kind마다 다른 공리를 가진다는
  것을 잡아 kind별 선언으로 고쳤다.
- 2026-12-09: 6단계 (사용자 검토 대기). `Spec2MaudeLean/Goal.lean`에 목표 정리 문장.
  `Correct S M E O c`: `check`가 돌려준 인증서 `c`(값 인코딩 `enc`, 정의/relation의 Maude
  연산자와 번역 방식) 아래에서 (1) `enc`가 값을 충실히 나타냄(함수, 단사, canonical,
  모든 타입 맞는 값에 정의됨), (2) 정의마다 Maude 결과 집합 = IL 결과 집합
  (`DefCorrect`), (3) relation마다 `Execution`/`Compute`는 `op(입력) ⟶*` 결과 집합 = IL
  출력 집합이고 결과 sort에 쓰레기 항이 없음, `Check`는 `true` ⟺ IL 성립 (`RelCorrect`).
  `CheckSound check`: 받아들이면 `Correct` (가정: `Engine.Sound`, `Hooks`,
  `BuiltinsAgree`, `ILOracle`). `exec_bisim`(`sorry`, 14단계): 드라이버
  `crl [step] : exec(C) => exec(C2) if Step(C) => C2` 모양이면 IL `Step`과 Maude `exec`
  전이가 강한 bisimulation. 이를 위해 formal IL에 G4(`hint(builtin)` 정의 = oracle
  `Bi`)를 추가 (`Holds Fresh Bi`, 436개). 남은 결정: e(otherwise)는 10단계 전에 정해야
  `RelCorrect`가 ElsePr 규칙에서 참이 될 수 있음.
- 2026-12-09: 7단계. `Spec2MaudeLean/Check.lean`: 가장 작은 조각 `def $x = n`(인자 없음,
  절 하나, 전제 없음, 몸이 자연수) ↔ `eq x = n`(조건 없음, owise 아님, `n`은 `0`/`s_(0)`/
  `s_^k(0)`)의 `check`와 `check_sound : CheckSound check` (`sorry` 0, 공리는
  `propext`/`Classical.choice`/`Quot.sound`뿐). IL 쪽은 formal 의미의 역추론
  (`CALL x`에서 닿는 식은 `MATCH [] WITH [CLAUSE [] [] n]`과 `n`뿐; `MATCH-guess`는
  양화 변수가 없으면 제자리 걸음). Maude 쪽은 `Maude/Invariant.lean`: 연산자 개수
  측도가 공리 아래 불변(`axEq_cnt`, `axEq_pos`), 모든 방정식/규칙/built-in 한 걸음은
  어떤 lhs 머리 연산자가 항에 있어야 함(`eqStep_head`, `rjOne_head`) → 리터럴은
  canonical이고 규칙이 안 걸리며, `s_` 무게로 서로 다른 리터럴은 `A` 아래에서도 다름
  (`natLit_inj`). 모듈 전체 조건(`moduleOk`)은 `Bool` 함수와 건전성 보조정리로 검사.
  `lake exe tv-check`: 1.0/2.0/3.0 모두 모듈 조건 통과, `$Ki -> Ki : Nat` 하나 받아들임
  (정의 132/216/440 중 1), 나머지는 "형태가 `def $x = n`이 아님"으로 거부. 음성 검사
  (모듈을 바꿔 실행): `Ki = 1023`, `Ki`에 `owise` → `$Ki` 거부; `s_`에 방정식 추가,
  항등원이 `s_(0)`인 연산자 추가 → 모듈 거부. `Goal.lean` 수정: `EncAll`에 길이 같음을
  넣음 (`All2`만으로는 `[]`와 아무 인자 목록이 짝지어져, 인자 없는 정의에 인자를 준
  Maude 항까지 요구하는 틀린 문장이었음).
- 2026-12-09: 8단계 (목표 문장 수정은 사용자 검토 대기). 값 인코딩 `Spec2MaudeLean/Encode.lean`:
  타입이 붙은 관계 `Enc R mo τ v t` (`nat` → `0`/`s_^n(0)`, `bool` → `#_(true)`, 리스트 →
  `nil`/원소/`__(…)`, `?` → `nil`/`_?(e)`, 튜플 → `tuple(…)`, alias, variant case → `op(…)`/상수,
  유일한 `%` case → 안의 값 그대로, record → `{_}(field('A, f) ; …)`; 원소 자리는 `seq(_)`/`#_(_)`/그대로).
  표 `R`(shape, 생성자 이름과 sort, Nat/sequence/other 분류, `nil`/`EMPTY`)은 `check`가 store와
  모듈에서 계산 (`Check.table`, 생성자 이름은 번역기 `Mixop.name` + `spectec-`/`-타입` 후보).
  증명 (`sorry` 0): `enc_det`(주석만 다른 값 → 같은 항), `enc_inj`(공리 아래 같은 항 → 같은 값,
  `Maude/Obs.lean`의 정규형 `obs`: assoc 평탄화, id 제거, comm 정렬, `s_^k` 합치기;
  `axEq_obs`), `enc_canonical`(인코딩에 나오는 이름은 방정식 머리가 아님), `enc_total`(`ValOf`
  귀납) → `encOk`. `check_sound`도 새 인코딩으로 다시 증명 (공리 `propext`/`Classical.choice`/
  `Quot.sound`뿐). **목표 문장 수정** (`Goal.lean`): `Cert.enc`에 타입 인자 (`%` case는 타입을
  알아야 읽힘), 단사성은 `SameVal`(INJ/STR의 타입 주석 무시: formal `INJ-ctx1`이 값 안의 주석을
  바꿈, MAP.md G5), 전함수성은 `Ok_exp` 대신 선언으로 정의한 `ValOf` (`Ok_exp/conv`는 타입 축약의
  confluence가 필요), `EncAll`/`MaudeResults`/`RelCorrect`에 타입, `exec_bisim`에 상태 타입 `τ`.
  `lake exe tv-check`: 타입 88/142/186 중 27/51/57개 인코딩 (예: `byte`, `name`, `valtype`(1.0),
  `numtype`, `shape`, `vvbinop`, 주소 타입). 거부 사유: 매개변수 타입(`uN(N)`, `iN(N)`, `list(X)`
  등)과 이를 쓰는 타입(`u32`, `idx`, `instr`, …), `int`/`text`, 성분이 둘 이상인 `%` case
  (`globaltype` = `mut? valtype`, 번역은 `tuple(…)`), 저장 hint 필드가 있는 record
  (`store`, `meminst`, …, 12단계), `state`/`config`(생성자 `_;_`가 record의 assoc/comm/id
  `_;_`와 이름이 같고 `obs`는 이름으로만 공리를 봄). `def $Ki : nat = 1024`는 그대로 받아들임.
  음성 검사 (3.0 모듈을 바꿔 실행): `__`의 `id:` 제거, `__`에 `comm`, `tuple`에 `assoc`,
  `field`에 `comm`, `#_`에 `id: true`, `#_`/`seq`/`'ALIGN` 머리 방정식 추가 → 모두 거부;
  `MUT`에 `assoc` → `mut` 타입만 빠짐 (57 → 56). 다음 단계에 남는 것: kind별 `obs`
  (`state`/`config`), 매개변수 타입(9단계와 함께), 성분 여럿인 `%` case, `int`/`text`.
- 2026-12-09: 9단계 (닫힌 def; 변수 있는 절은 9c). **GAP G5 수정** (`Formal/Semantics.lean`):
  `CMP EQ/NE`, `MEM`, `Step_expmatch_plain` eq/neq가 값을 `SameVal`(타입 주석 무시)로 비교.
  **목표 문장 수정** (`Goal.lean`, 사용자 승인): `DefCorrect`는 `MaudeResults … v ↔ ∃ v',
  CallEval … v' ∧ SameVal v v'` (IL 결과의 주석은 축약 순서에 따라 달라질 수 있음).
  IL 쪽 `Spec2MaudeLean/DefIL.lean`: 절이 `CLAUSE [] p* => r`(양화 변수·전제 없음)이고 패턴/결과가
  `INJ`로 검사되는 데이터(`Ck`, 결정 `ckB`)일 때 `callEval_sound`(결과는 패턴이 주석 무시로
  맞는 절의 결과) + `callEval_complete`(맞는 절이 있으면 `chk r`이 결과). Maude 쪽
  `Spec2MaudeLean/DefMaude.lean`: `closed_correct` — 맞는 절이 있으면 `eq f(P*) = R`로 한 걸음,
  없으면(부분 함수, 예: `$signif`에 없는 `N`) `f(ts)`가 어떤 방정식으로도 바뀌지 않음(`no_step`:
  공리 아래 `f`-응용의 인자 `obs`가 그대로 유지됨). `Check.lean`: step 7의 `def $x = n` 전용
  경로를 지우고 `closedEntry`/`closedEntry_sound`로 바꿈 (cert 입력 타입에 `nat`, `bool` 추가;
  Maude 이름은 번역기 규칙 `_`→`-`, 내장 이름과 겹치면 `spectec-`, 검색 순서일 뿐 증명은 고른
  op에 대해 성립). `sorry` 0 (남은 `sorry`는 14단계 `exec_bisim`뿐).
  `tv-check` 통과: 1.0 5/132 (`$Ki`, `$signif`, `$expon`, `$size`, `$bool`), 2.0 10/216 (+`$psize`,
  `$vsize`, `$inv_isize`, `$inv_jsize`, `$inv_fsize`), 3.0 24/440 (+`$IN`, `$FN`, `$JN`, `$ANYREF` 등
  12개, `$inv_jsize` 없음). 거부: 변수 있는 절 79/139/321 (9c), 절 없음 = `hint(builtin)`
  46/65/90 (12단계), record/연산이 들어간 패턴·결과 2/2/5 (`$memarg0`, `$default_`, `$free_*`).
  음성 검사 (1.0 평탄화 모듈을 바꿔 실행): `spectec-size(I32) = 33`, `Ki = 1023`, 패턴
  `I32`→`I64`, `spectec-size(I32) = 33` 식 추가 → 모두 해당 def만 거부. 마지막 경우는 처음에
  통과했음(증명은 맞음: 이런 모듈은 가정 `Engine.Sound`의 합류성을 깨서 정리가 공허해짐) →
  `f`의 모든 식이 정확히 어떤 절의 식(오른쪽 항·조건 포함)이어야 하도록 검사를 강화.
- 2026-12-09: 9c 진행 중 (변수 있는 절). 범위(사용자 선택 ①): 절 `CLAUSE qs p* => r`(전제 없음),
  `qs`는 서로 다른 식 변수, 각 `p`는 변수(정확히 한 번) 또는 `Ck` 닫힌 데이터, `r`은 변수 / `Ck`
  닫힌 데이터 / `$g(변수)`(`g`는 9단계 통과 def, 매개변수 1개). 후보: `$M`, `$E`, `$sizenn*`,
  `$vsizenn`, `$psizenn`, `$inv_jsizenn`, `$half`. typecheck 조건(②)과 연산(③)은 다음.
  **formal 수정 (사용자 승인)**: GAP G6 `MATCH-guess`는 그 절의 양화 변수만, 식 변수는 값으로
  추측(`hv`, `hd`); GAP G7 refresh한 이름은 서로 다름(`refreshParams_cons`의 `hd`). MAP.md 9절.
  설계 (아직 코드 없음): IL 건전성은 9단계 `Good`/`CG`를 바깥 def용으로 넓힌 불변식 + 본문의
  `$g(y)`가 매칭 전에 미리 계산된 열린 꼴 `OG y`(`CALL g [y]`, `MATCH [y]` + 원래/대체 절; 단계
  보존은 "왼쪽이 변수인 매칭 쌍은 오른쪽만 바뀜" 반전 보조정리 필요, `y := a` 대입 후 9단계
  `CallInv g`). 바깥 절 조건은 "패턴과 맞는 모든 대입 σ에 대해 결과가 목표 집합 안" 꼴(refresh로
  이름이 바뀌어도 유지; G7 덕분에 이름 바꾸기가 함수). IL 완전성은 9단계 경로 + `Step_argmatch/EXP`
  묶기. Maude 쪽: 변수 매칭의 sort 조건(`SubstOk`) → 인코딩의 sort 보조정리 필요(nat → `Nat`,
  상수 variant → 상수 sort ⊑ 변수 sort), plain 연산자의 `obs` 성분별 분해, `no_step` 가정을
  매칭 기반으로 일반화, 호출된 def의 `ClosedOk`에서 "맞으면 한 걸음에 결과 / 안 맞으면 멈춤".
  발견: `op M : Nat -> Nat`인데 `M(N) = signif(N)`이고 `signif`는 `~>` (maude_kind 빠진 경우).
- 2026-12-09: 9c IL 건전성 완료 (`Spec2MaudeLean/DefVar.lean`, `sorry` 0, 공리 `propext`/
  `Classical.choice`/`Quot.sound`). `varEval_sound`: 절이 모두 `VarCl`(패턴 = 변수(한 번, 양화됨)
  또는 데이터, 전제 없음, 결과 = 변수 / 데이터 / 9단계 `$g(z)`)이고 인자 `vs`가 `PatE`(STR 없는
  데이터)면, `$x(vs)`의 값 `w`는 `ResX`: 어떤 절과 대입 σ가 있어 패턴이 주석 무시로 맞고, `w`가
  `σ z` / 그 데이터 / `$g(σ z)`의 9단계 결과. 증명: 불변식 `GX`/`CX`(9단계 `Good`/`CG` 확장)가
  한 걸음마다 유지(`gx_stepJ`). 매칭 한 걸음 = 데이터 쌍 작업 또는 변수 하나 묶기(`mj_stepJ`);
  절 refresh는 이름 바꾸기 함수 `ren`(G7 덕분, `open_ren`); `MATCH-guess`는 σ를 추측값으로
  바꿔 보존(`open_guess`, G6의 `hn` 필요). G6에 `hn`(한 변수는 한 번만 묶음) 추가: 없으면
  `x ↦ 1`, `x ↦ 2`를 함께 추측해 패턴과 본문에 서로 다른 값이 들어갈 수 있음. 값 쪽이 STR
  없음(`PatE`)이어야 함: 추측 뒤 패턴에 STR 값이 올 수 있어 반전 보조정리를 값 쪽에서 씀
  (`DecV`) → 인코딩된 인자가 STR 없음을 보이는 보조정리가 Maude 쪽에 필요.
  IL 완전성도 완료 (`varEval_complete`, `sorry` 0): 앞 절들이 모두 데이터 패턴 하나에서 다르고
  (`Mis`) 절 `c`의 데이터 패턴이 맞으면(`PM`), `c`의 결과(`VarOut`: 검사된 데이터 `chk r`, 변수의
  값, `$g(값)`의 결과)가 `$x(vs)`의 값. 조건(`VarCk`): 양화 변수 타입이 이름/nat/bool(대입해도 그대로),
  양화 변수 = 패턴 변수(각 한 번), 인자는 `Ck` 값. 증명: 데이터 패턴을 먼저 `chk`로 검사
  (`clause_ck'`), 쌍을 마지막부터 `Step_argmatch/EXP`로 묶음(`match_bind`). 후보 (probe):
  1.0 `$M $E`, 2.0 + `$half`, 3.0 + `$sizenn $sizenn1 $sizenn2 $vsizenn $psizenn` (2/3/8).
  `lake build` 통과, tv-check 결과는 그대로 5/10/24 (아직 `Check` 미통합). 남은 것 (Maude 쪽):
  `eq M(N-2) = signif(N-2)`(`N-2 : Nat`), `eq sizenn(NT) = spectec-size(NT)`(`NT : SpectecTerminal`)
  처럼 변수 매칭 → 인코딩의 sort 보조정리, 공리 아래 plain 연산자 인자 분해(매칭 σ가 인자와
  `=_A`), 호출된 def의 `closed_correct`와 합성(`red(M(t)) = red(signif(t))`, 안 맞으면
  `signif(t)`에서 멈춤 → 결과 없음), 인자의 STR 없음, 그다음 `Check.lean` 통합·tv-check·음성 검사.

## 2026-12-22 이후: hint를 끈 출력의 bisimulation

교수님 요청으로 재개. 목표는 두 개다.

1. SpecTec IL ↔ 최적화 hint를 끈 Maude (strong bisimulation).
2. hint를 끈 Maude ↔ `k_heatcool_proper`를 켠 Maude (아직 시작 안 함).

끄는 hint: `scripts/strip-hints.py`의 `HINTS`. `scripts/check-hintfree.sh`가 번역, 내보내기,
드라이버 검사를 한다. hint를 끈 `Step/ctxt-instrs`는 원본 premise 순서대로 `Step`을 가드보다
먼저 불러서 Maude 실행은 stack overflow가 난다. 관계의 뜻은 조건 순서와 무관하므로 1번
증명에는 영향이 없다.

| 단계 | 내용 | 상태 |
|---|---|---|
| H1 | `RelCorrect` ⇒ IL `Step`과 `exec` 전이가 strong bisimulation (`exec_bisim`) | 증명됨 |
| H2 | H1의 드라이버 가정을 실제 모듈에서 검사 (`driverB_sound`, `driver-check`) | 증명됨, 1.0/2.0/3.0 통과 |
| H3 | IL relation = 규칙 instance + 각 premise 성립 (`RelIL.lean`) | 증명됨 (아래 제한) |
| H4 | rule의 `otherwise`를 "앞 규칙이 안 맞을 때"로 (MAP.md 결정 e) | 됨 (oracle 존재는 미증명) |
| H4' | 목표를 올바른 상태로 좁히기 (`Goal.Scope`) | 됨 |
| H5 | `config`, `instr`, `store`의 값 인코딩 | 타입 1.0 87/88, 2.0 126/142, 3.0 134/186 (`tv-check`) |
| H6a | `RelCorrect` ⇐ 규칙 하나씩의 정확성 (`relCorrect_of_rules`, `rulesComplete_of`) | 증명됨 |
| H6b | 변수도 전제도 없는 규칙 (`closedB_correct`) | 증명됨, `Step_pure`에서 1.0 2/29, 2.0 2/54, 3.0 3/78 |
| H6c-1 | 변수 있는 규칙 중 함수를 안 부르는 `Step_pure` (`checked_rule`) | 1.0 21/29 (H6b의 2개 포함, 나머지 8개는 함수 호출), 2.0 10/54, 3.0 13/78. IL → Maude 방향의 5개는 조건부 (아래) |
| H6c-2 | 함수를 부르는 규칙, `Step_read`, `Step` | 안 함 |
| H7 | 보조 함수 (처음에는 가정, 하나씩 증명) | 1.0: 닫힌 def 5개, 상태 읽기 14개, 상태 바꾸기 5개 (아래 H7) |

- **아직 bisimulation이 증명된 것은 아니다.** H1은 "`Step`이 올바르게 번역됐다면"이라는
  조건부 정리이고, 그 조건 `RelCorrect`는 H5–H7이 끝나야 나온다.
- H4': 관계는 범위 `V` 안의 입력에서만 같으면 된다. `V`는 "올바른 상태"를 뜻하는 매개변수다.
  세 버전의 `.spectec`에 `Config_ok` 같은 관계가 없어서 구체적 정의는 아직 없다. `exec_bisim`은
  "`V`인 상태에서 한 걸음 가면 다시 `V`"(type preservation)를 가정으로 받는다.
  실제 초기 상태가 `V`에 들어가야 의미가 있다 (`V`가 비면 정리가 공허하다).
- H5에서 한 것: 인스턴스가 하나이고 타입 매개변수가 없는 타입(`uN(N)`, `iN(N)`, `loadop_`)은
  매개변수를 무시하고 표현한다 (Maude 항에 매개변수가 없다).
- H5에서 남은 것: 1.0은 타입 매개변수가 있는 `list(X)`뿐이고 `config`까지 인코딩된다.
  2.0의 16개, 3.0의 52개는 `tv-check`가 이유와 함께 출력한다.
- H6에서 한 것 (2026-12-22):
  - `SubstEx.lean` `subst_ex`: `NOT` 전제가 없는 모든 구문에 치환 결과가 있다. formal IL은 관계의
    모든 규칙을 한꺼번에 치환하므로, 규칙 하나를 적용할 때도 이것이 필요하다.
  - `RelClosed.lean`: 규칙 하나의 instance `InstOf`, 변수 없는 규칙의 양방향 정확성.
  - `RelEv.lean`: IL 식의 계산 결과의 모양 (list, tuple, inj, `++`, 비교, 반복 등).
  - `View.lean`: `__` 수열을 원소들로 나누고, 공리 아래 같으면 원소도 같다는 것.
- Maude 모델 수정 (2026-12-22): 2026-12-10에 `translator/builtins`에 들어온 membership axiom(`mb`)이
  모델에 없었고 `check`도 거부하지 않았다. `HasSort.mb`와 매개변수 `Mbs`(조건이 성립하는지, 뜻은
  `Assumptions.lean`의 `Engine.Sound.mbs`)로 넣고, 모든 모듈 조건을 `mb`까지 검사하게 했다.
  반례 모듈 (1.0에 `mb` 하나 추가): `Step-pure`, `exec`, record 필드에 대한 것은 거부, `inv-bytes-`는 통과.
- H6c-1에서 한 것 (2026-12-22): `IlDen`, `Rule*.lean`. 검사 `ruleC`(IL 규칙 하나 + Maude 규칙 하나)가 통과하면
  두 방향이 성립한다 (`checked_rule`). 검사에 Wasm 이름은 없다.
  - Maude → IL: 21개 모두 조건 없음 ("올바른 상태"라는 범위 `V`는 H4'와 같다).
  - IL → Maude: 16개는 조건 없음. 5개는 조건부다.
    - `drop`, `local.tee`, `select` 2개: "타입이 `val`인 값에 `typecheck(v, val)`이 `true`"(`TcOk`)가 필요하다.
      부동소수점 값의 `typecheck`가 보조 함수를 부르므로 H7에서 증명한다.
    - `br` (`l + 1`): 결과가 타입에 맞는 값일 때만 (`RuleCompleteW`, `OutOk`). IL 규칙 instance의 `l`은
      `Ok_exp`만 만족하면 되는데, 거기서 모양이 정해진다는 것(타입 계산의 합류성)을 증명하지 못했다.
      `relCorrect_of_rules`는 이 제한 없는 `RuleComplete`를 받으므로, 전체를 이을 때 맞춰야 한다.
  - `Hooks`에 추가한 내장 연산의 뜻: `_=/=_`, 자연수의 `_<_`, `_<=_`, `_>=_`, `sd` (사용자 승인).
  - 음성 검사 (1.0): 통과한 21개 Maude 규칙을 하나씩 바꾼 190개 중 176개 거부. 통과한 14개는 없어도 되는 조건
    (`typecheck`, `size(T?) <= 1`)을 지운 것 8개, `typecheck`의 타입 이름을 바꾼 것 6개다. 뒤의 것은 `TcOk`가
    거짓이 되어 IL → Maude가 나오지 않는다.
- H6c-2에 필요한 것: `Step`/`Step_read`의 `Z ; instrs`(`_;_` overload), 규칙이 부르는 보조 함수(H7).
  모든 규칙이 증명되기 전에는 `RelCorrect`가 나오지 않으므로 `check`의 `relMode`는 아직 `none`이다.
- formal IL에서 본 것 (고치지 않음): `stepExp_SUB_STR`는 `fieldsT ats es`를 쓰지만 `ats.length = es.length`를
  요구하지 않는다 (upstream `5-reduction.spectec`에는 길이가 같다는 뜻이 들어 있다). upstream의 SUB-STR은 입력 필드 이름과
  출력 필드 이름을 연결하지 않는다.
- H3의 제한: 건전성은 묶인 변수의 이름 바꾸기를 허용한 `PremOk`로 끝나고, 완전성은 이름을
  바꾸지 않은 `PremOk₀`에서 시작한다. 반복 premise가 있는 규칙에서는 이 둘을 이어야 한다.
- 고친 정의: (1) `Match`가 패턴의 변수만, 모두 묶게 함 (전에는 패턴에 없는 변수를 묶거나 빼먹어도
  됐음). (2) `exec_bisim`의 문장: `reduce`는 같은 항의 표현 중 하나만 주므로 "모든 표현으로
  한 걸음"은 거짓이었고, 이를 표현을 공리 아래 같음으로 보는 bisimulation으로 바꿈.
  (3) `RelCorrect`에 "출력의 표현은 결과 sort를 가진다"를 추가.
- 음성 검사 (1.0): frozen 제거, `exec` 식 추가, `exec => exec` 규칙 추가, `exec` kind에 항등원
  연산자 추가, 조건을 `Steps`로 바꿈 → 모두 거부. `[finished]` 규칙 추가 → 통과.
- H7에서 한 것 (2026-12-22): 증명된 함수 수는 그대로다 (1.0 5개). 목표 문장만 고쳤다.
  - `DefCorrect`의 입력을 타입이 맞는 값으로 한정 (`ArgsWT`, `Wt.lean`의 `WT`, 사용자 승인). 앞 인자에 따라
    뒤 인자의 타입이 정해지는 것까지 본다. 전에는 `$unop_(I32, ABS, +0)`도 들어가서, IL은 결과가 없는데
    Maude는 결과를 냈다.
  - `DefCorrect`에 "매개변수가 모두 식"을 추가. 타입 매개변수가 있는 `$opt_`, `$list_`, `$concat_`, `$disjoint_`에서는
    길이 조건이 모순이라 문장이 저절로 참이 됐다. 이 네 개는 문장을 따로 넓혀야 한다.
- H7에서 고친 정의 (2026-12-22, 사용자 승인): `MATCH-guess`가 추측하는 값은 선언된 모양이어야 한다
  (`stepExp_MATCH_guess`의 `ht`, `Goal.ValOf`; GAP G6의 보강). upstream은 타입(`Ok_subst`)만 보고, record끼리의
  매칭은 필드 순서를 보지 않는다. 그래서 `s : store`를 필드 순서가 다른 값으로 추측하면 `$store(z) = s`가 그 값을
  돌려줄 수 있었다.
- H7 첫 묶음 완료 (2026-12-22): 1.0의 상태 읽기 함수 14개 (`store frame funcaddr funcinst globalinst tableinst meminst
  moduleinst type func global table mem local`).
  - 정리는 `RuleTr.checked_fun` (`FunCb.lean`), 결론은 `DefSame`. 절이 하나이고 premise가 없으며, 본문이 인자의 성분을
    읽는 함수에 적용된다. 결과가 없는 경우(인덱스가 범위 밖)도 양쪽이 같다.
  - `DefSame`과 `DefCorrect`의 차이: Maude → IL 방향은 인자에 붙은 타입 표시가 치환으로 바뀌지 않는 값일 때만이다
    (`ArgsCl`, `Cl`). `MATCH-match`가 빈 치환을 값의 타입 표시에도 적용하는데, upstream 치환에는 `NOT` premise의
    경우가 없기 때문이다. IL → Maude에는 이 조건이 없다. `ArgsWT`에 넣을지는 결정이 필요하다.
    그 전에는 이 14개가 `check`의 `defOp`에 들어가지 않는다 (`tv-check`의 `PROVED` 줄로만 나온다).
  - `_;_`: 상태 `S ; F`와 record 필드 연결이 같은 기호를 쓴다. `Semi.lean`의 `SemiOp.inv`가 인자의 kind로 둘을
    구분한다. 규칙 검사(`ruleC`)도 이것을 써서 `Step_read`가 1.0에서 1/14, 1/13이 됐다.
  - 음성 검사 (1.0): Maude 등식 4개를 바꿈 (`store`가 `F`를 돌려줌, `local`이 다른 필드를 읽음, `local`이 늘 0번을 읽음,
    `local`에 `owise`) → 매번 바꾼 함수만 통과하지 못한다.
  - 2.0/3.0에서는 아직 0개: 모듈 검사 `gt`가 실패한다 (타입 매개변수가 있는 `list(X)`를 쓰는 선언). 1-5, 1-6에서 한다.
- H7에서 고친 정의와 추가한 가정 (2026-12-22, 사용자 승인):
  1. GAP G10 (`Formal/Subst.lean`): 치환에서 안쪽 binder가 바깥 치환을 이긴다. `s ++ s'`에서 같은 이름의 짝이 여럿이면
     마지막 것만 쓴다 (`Last`). 전에는 `def $g(x, y*) = y*`에서 `$g(1, [2])`가 `[1]`이 될 수 있었다 (Lean으로 확인했음).
     반복뿐 아니라 절, 규칙, 타입 instance의 양화 변수에도 적용된다. 새로 고른 양화 변수의 이름은 `s`가 넣는 값 안의
     이름과 겹치지 않는다 (`NoCap`, GAP G8의 `hc`와 같은 이유). 우리 Lean 모델만의 문제였고 `.spectec`, 번역기와는 무관하다.
     타입 튜플의 binder(`refreshTypbinds`)에는 `NoCap`을 넣지 않았다.
  2. `Hooks`에 Maude 내장 연산의 뜻을 추가: 정수의 `_+_ _-_ _*_ _^_ _quo_ _rem_ -_ _<_ _<=_ _>_ _>=_`, `_/_`의 약분.
     근거: Maude 3.5.1 매뉴얼 8.3, 8.5, 8.7절, prelude의 `special` 선언, 실제 Maude와 무작위 9008개 비교 (모두 일치).
     0으로 나누는 경우는 Maude가 계산하지 않으므로 넣지 않았다. `trunc`는 등식으로 정의되어 가정이 필요 없다.
     기계의 한계는 다루지 않는다 (`2 ^ (2 ^ 40)`에서 Maude가 종료된다. 지수 10^9까지는 정상).
- H7에서 고친 정의 (2026-12-22, 사용자 지시 "실제 SpecTec IL대로"): GAP G11, `MATCH-guess`.
  upstream 규칙 그대로는 틀린 추측 뒤에 `MATCH-match-fail`로 절을 건너뛸 수 있어서, `$min(1, 2)`가 `2`도 됐다 (Lean으로 확인;
  `WasmSuiteTest/spec2maude-results/20261222-hintoff-bisim/min-guess-counterexample.lean`). SpecTec의 실행 코드
  (`spectec/lib/il/eval.ml` `reduce_exp_call`)는 추측하지 않고 인자를 패턴에 맞춘 뒤, 안 맞거나 premise가 거짓일 때만 다음 절로 간다.
  upstream README도 추측은 패턴 매칭과 premise의 증인을 대신하는 것이라고 적는다. 그래서 추측은 절이 실제로 적용될 때만 허용한다:
  패턴이 인자와 같고 (`hm`), premise가 성립한다 (`hpr`).
- H7 둘째 묶음 완료 (2026-12-22): 상태를 바꾸는 함수 5개 (`with_local with_global with_table with_tableinst with_meminst`). 합계 19/81.
  - IL: `FunUp.lean`(갱신이 실제로 계산됨), `Den`의 `UD`(결과가 하나뿐임), `Ins`에 갱신·option·record·숫자 변환 추가.
  - Maude: `FunWr.lean`(`_[._=_]`, `_[_=_]`의 계산), `FunSt.lean`(범위 밖 인덱스가 남긴 항은 정렬이 없고, 그 항을 읽거나 바꿔도 계속 막혀 있음).
  - 둘을 잇는 정리: `FunWb.lean`의 `rd_eval`, `up_eval`, `FunXt.lean`의 `xt_eval`. 검사: `FunXc.lean`의 `xtC`.
- Maude 모델에서 고친 것 (2026-12-22, 우리 실수): 결합·항등 공리는 정렬이 없고 종류(kind)만 있는 항에도 적용된다 (`InKind`, `Fits.kind`를
  `baseSort`로 비교). 실제 Maude로 확인했다 (`nil ! a`가 `a`로 줄어듦). 고치기 전 모델은 `[...]`로 선언한 연산의 항에 공리를 적용하지 않아서,
  `Engine.Sound`가 실제 Maude에서 성립하지 않았다. 고친 뒤 1.0/2.0/3.0의 증명된 규칙과 함수 수는 그대로다.
  - 음성 검사: 등식 6개를 하나씩 바꾸면 바꾼 함수만 거부된다 (공용 등식 `_[_=_]`를 바꾸면 모듈 검사가 거부).
    `WasmSuiteTest/spec2maude-results/20261222-hintoff-bisim/with-functions-mutation.lean`.
- H7 다음 단계의 바탕 (2026-12-22): 함수 호출과 `MATCH`의 뜻을 `Den`에 추가 (`call callB mt ms`). `den_step`, `den_subst`가 그대로 성립한다.
  이것을 쓰려고 GAP G13(인자를 먼저 계산)을 고쳤다. 아직 없는 것, 순서대로:
  1. `FunSd.lean`의 `gd_step`을 절이 여러 개이고 premise가 있는 경우로 넓히고, `Den (.call ..)`에서 절의 결과를 꺼내는 정리.
     `Gd.body`는 `flat`이 필요 없다 (필요한 곳은 `den_back`뿐이다).
  2. 본문 안의 호출: `Ins.call`, `EV.call` (호출된 함수의 정리를 사용).
  3. Maude 쪽: 조건 등식, `owise`, 정렬 없는 인자가 변수에 맞지 않음(`StM.bad_sort`를 생성자까지 넓힘).
  4. 목록 패턴 `p x*`와 재귀 (`sum`, `concat_`, `*xt`, `*xa`, `funcs globals tables mems`가 모두 이 모양).
  5. 인자 타입이 앞 인자에 의존하는 경우 (`iN(N)`)와 결과 타입의 범위 premise (`uN`).
- H7 절이 여러 개인 함수, IL 쪽 절반 (2026-12-23): `MtPat MtStep MtGd MtCl.lean`. 증명된 함수 수는 그대로 19/81이다 (검사기에 아직 연결하지 않음).
  - `cs_sound`: `MATCH`의 모든 결과는 처음 적용되는 절에서 나온다. 패턴은 변수, 값, 튜플, 목록, `CASE`, option, record, `[p ..] ++ q`, 반복 `x*`.
  - 조건: 인자와 패턴의 타입 표기를 계산하다 실패하지 않는다 (`wn`, `Flag.on`). 이 조건을 검사기에서 확인하거나 목표 문장에 드러내야 한다.
  - 남은 것: 반대 방향(적용되는 절이 있으면 결과가 있다), `Den (.call ..)`에서 꺼내기, 위 목록의 2–5, 검사기.
- H7 본문 안의 호출 (2026-12-23): `$M`, `$E` 증명. 합계 21/81.
  - IL: `Ins`, `insB`, `flat`에 호출 추가. 규칙 검사(`ruleC`)는 호출이 없는 식만 받는다 (`noc`).
  - `FunCs.lean`: `cal_closed` (패턴이 숫자·참거짓·문자열인 닫힌 함수는 부를 수 있다), `bo_eval` (호출한 쪽과 Maude 항의 결과가 같다). 검사는 `FunCb.lean`의 `boC`, `calC`.
- H7 숫자 계산 (2026-12-23): `$canon_` 증명. 합계 22/81.
  - `FunNu.lean`: `nu_eval` (숫자, 읽기, 닫힌 함수 호출, `_:_<:>_`, `_-_`, `_^_`의 결과가 같거나 둘 다 결과가 없다). 검사는 `FunCb.lean`의 `nuC`.
  - 추가한 가정 (사용자 승인 2026-12-23): `Hooks.num_only`. `_-_ _^_ _quo_ _rem_ _<_ _<=_ _>_ _>=_`는 두 인자가 모두 리터럴(정수, 또는 소수·문자열 상수)일 때만
    기본 연산으로 계산된다. 근거: 매뉴얼 8.3, 실제 Maude 3.5.1과 비교 (`WasmSuiteTest/spec2maude-results/20261222-hintoff-bisim/native-ops-on-non-*.out`).
    `_+_`와 `_*_`는 일부만 계산될 수 있어서 (`1 + b + 2`는 `b + 3`) 넣지 않았다.
  - 음성 검사: `calls-and-numbers-mutation.lean`.
- H7 목록에서 한 종류만 골라내는 함수 (2026-12-29): `funcsxt globalsxt tablesxt memsxt funcsxa globalsxa tablesxa memsxa funcs globals tables mems`. 합계 34/81.
  - IL: `FunLf.lean`(결과는 하나뿐), `FunLg.lean`(결과가 꼭 나온다). Maude: `FunLm.lean`(`owise` 포함). 정리와 검사: `FunLn.lean`의 `lf_correct`, `lfC`, `checked_lf`.
  - 조건: `DefSameP`의 Maude → IL은 인자의 타입 표기가 이름뿐인 경우(`ArgsPl`)에 대한 것이다. `DefSame`의 `ArgsCl`은 그런 인자와 표기만 다른 인자도 허용하므로 이쪽이 더 좁다.
  - GAP G18 덕분에 "타입 표기가 실패하지 않는다"는 조건은 필요 없어졌다. 남은 `CNF/FNF/QNF`(경우와 필드의 premise)는 증명 안에서 해결된다.
  - 음성 검사: `list-functions-mutation.lean`. 보고: `tv-check-*-34-functions.txt`.
- H7 `$sum`, `$min` (2026-12-29). 합계 36/81. 둘 다 `DefSame` 그대로다 (추가 조건 없음).
  - `FunSu.lean`(`checked_su`): 숫자 목록을 도는 재귀. `FunMn.lean`(`checked_mn`): `if`와 `otherwise`, Maude의 조건 있는 식과 `owise`.
  - 다시 쓸 부품: `bind2`(변수 두 개인 절에 들어가기, premise가 거짓이어도 됨), `run_if`, `run_else`, `nat2_correct`(숫자 두 개를 받는 함수).
  - 음성 검사: `sum-mutation.lean`, `min-mutation.lean`. 보고: `tv-check-*-36-functions.txt`.
- H7 정수 함수 (2026-12-29): `signed_ memarg0 iadd_ imul_ isub_ ieqz_ inez_ ieq_ ine_ ilt_ igt_ ile_ ige_`. 합계 49/81.
  - `signed_`: `FunCo FunSg FunSh.lean` (`checked_sg`). `memarg0`: `FunKn FunRg FunRc.lean` (`checked_kn`, `checked_rc`).
  - 나머지 11개: `FunBo FunIg FunIh FunIt.lean` (`checked_ig`). 상수(`U`, `S`)로 절을 고르고 결과가 `uN(N)` 범위 안의 수인 정의.
  - 이 11개의 문장은 `DefSameD`다. 인자 타입이 `iN(N)`이라 `inputTypes`에 없으므로, 대신 "그 타입의 모든 값에 Maude 표현이 있다"를 증명한다. 나머지는 `DefSame`과 같다.
  - 새 가정 없음. 공리 `propext Classical.choice Quot.sound`만 사용. 틀리게 바꾼 Maude 식 8가지(`+`→`*`, `<=`→`<`, 조건 삭제, `U`→`S` 등)는 모두 거부된다.
  - `inv_signed_` (2026-12-29, 합계 50/81): `-_ [a]`의 내장 계산은 `a`가 숫자일 때만 일어난다는 사실을 `Hooks.neg_only`로 추가했다 (사용자 승인 2026-12-29). Lean 안에서 증명한 것이 아니라 Maude 3.5.1에서 여섯 경우를 확인한 가정이다.
    IL 의미 `Den`에 `UnE`(숫자 단항 연산)를, 숫자 번역 `NuT`에 `neg`와 `addT`를 넣었다. `checked_sg`의 결론은 `DefSameD`다 (`int` 인자가 `inputTypes`에 없어서).
- `fzero fone` (2026-12-29, 합계 52/81): `FunPm FunPe FunAn FunPf FunAl FunPh FunPi.lean` (`checked_cc`). `$f(N) = m'(m(e))`이고 `m`에 조건이 붙은 정의.
  - 값이 있는 `n`(32, 64): 조건을 직접 계산하고(`evC`), 추측할 변수의 값도 조건에서 읽는다(`inj_ok`). 나머지 `n`: `$M(5)`가 정의되지 않아 IL에는 값이 없고(`call_none`), Maude 항은 멈춘다(`cj_neg`).
  - Maude 등식의 `EXP-1 := ...` 조건까지 다룬다. `$M(N) = $signif(N)`처럼 다른 이름일 뿐인 정의도 호출할 수 있게 했다(`calA`, `al_cal`).
  - `CalOk`의 "멈춘다" 쪽을 넓혔다: 호출한 항 자체가 아니라 그 항이 계산되어 도착한 항이 멈추면 된다. 정리의 결론(`DefSameD`)은 그대로다.
  - 규칙의 구멍 G19를 찾아서 고쳤다 (`MAP.md`). 새 Maude 가정 없음.
  - 전체 빌드 통과(4415), 공리 `propext Classical.choice Quot.sound`만, 틀린 식 8가지씩 모두 거부 (`fzero-fone-mutation.lean`).
  - `default_`는 아직 아니다.
    Maude 3.5.1에서 숫자가 아닌 인자 6가지로 확인했고 모두 그대로 남았다. `idiv_ irem_`도 이것과 builtin `truncz`에 의존한다.
- H7에서 남은 것 (1.0, builtin 제외, 29개. 아래 분류의 `M E canon_`, `*xt` 4, `*xa` 4, `funcs globals tables mems`, `sum min`과 위의 13개는 끝남):
  - 절에 반복이 있는 30개: `sum concat_ disjoint_`, `*xt` 4, `*xa` 4, `funcs globals tables mems`, `with_mem growtable instexport
    initelem initdata instantiate invoke`, `allocglobal`을 뺀 `alloc*` 8.
  - 새로 추가한 연산이 필요한 15개: `canon_ signed_ inv_signed_ iadd_ isub_ imul_ idiv_ irem_ ige_ igt_ ile_ ilt_ binop_ relop_ growmemory`.
  - 나머지 17개: `allocglobal min opt_ list_ M E fzero fone memarg0
    default_ ieq_ ine_ ieqz_ inez_ testop_ unop_ cvtop__`.
  - `instantiate`는 Maude 등식이 아니라 규칙으로 번역되어 따로 다뤄야 한다.
