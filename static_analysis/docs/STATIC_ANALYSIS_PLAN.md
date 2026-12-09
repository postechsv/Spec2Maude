# 정적분석으로 hint 달기: 개발 계획

임의의 SpecTec에서 번역용 hint를 정적분석으로 최대한 많이 단다. 먼저 Wasm 1.0/2.0/3.0으로 만들고
평가한다(손으로 단 hint가 정답지). 판정 기준은 IL 생성자(`spectec/lib/il/ast.ml`)로만 쓰고 Wasm
이름을 쓰지 않는다.

```
.spectec + 사용자 hint  →  static_analysis  →  hint를 붙인 .spectec 사본 + 근거 목록  →  spec2maude(그대로)  →  Maude
```

분석기는 번역기와 따로 `static_analysis/`에 둔다(번역기와 hint를 계속 고치는 동안). 둘 사이의 경계는 hint 계약이고,
hint 계약이 안정되면 번역기의 옵션 하나(예: 분석 후 번역)로 합친다. 분석기 출력은 hint를 붙인 사본이다: 대부분은
독립 hint 선언 파일(`zz-static-analysis-hints.spectec`)에 쓰고, 레코드 필드 hint는 사본의 필드 타입 뒤에 끼워 넣는다.
필드 hint는 독립 선언으로 쓸 수 없기 때문이다: `syntax t ATOM hint(..)`는 AtomH로 파싱되고 elaboration이 그 hint를 버린다
(`spectec/lib/frontend/elab.ml`의 AtomH).

## 1. 누가 어떤 hint를 다나

| 담당 | hint |
|---|---|
| 분석기 | `maude_kind`, `maude_rule`, `maude_disjoint`(증명될 때), `maude_compute`, `maude_check`, `maude_subsume`(탐지 + 증명 의무 보고), `identifyFocus`, `maude_sort`, `maude_subsort`, `maude_array`, `maude_map` |
| 사용자 | `k_heatcool`, `k_heatcool "…"`, `k_heatcool_proper`, `multiple_rule`, `maude_proper`, `maude_assume`, `maude_trans`, `maude_disjoint`(분석기가 증명 못 할 때) |

`maude_assume`/`maude_trans`는 spec 밖의 사실(frontend 검사)이나 정리(이행 규칙의 중간 항 후보가 충분함)이다.
분석기는 이것들을 달지 않고, mode 분석에서 "입력으로 정해지지 않는 변수"가 나온 자리를 진단으로 보고한다.
QuickChick(PLDI'22)도 이런 존재 변수는 열거(enumeration)로만 다루며, premise가 결정적이지 않으면
완전성이 깨지고 검사기가 끝나지 않을 수 있다고 적는다(§4, §5, §7).

## 2. 각 hint에 쓰는 분석 개념

판정 방향: 붙여도 항상 안전한 hint는 may 분석(과대 근사), 증명될 때만 붙이는 hint는 must 분석(과소 근사)
(Møller & Schwartzbach, *Static Program Analysis* §5.8).

| hint | 분석 | 방향 | 근거 |
|---|---|---|---|
| `maude_kind` | determinism의 "실패할 수 있음": 입력 deconstruction이 여러 생성자 타입이면 실패 가능, 덮지 못한 case, 실패 가능한 premise, 실패 가능한 함수 호출. 상호 재귀는 최소 고정점 | may | Mercury ref. "Determinism checking and inference"; SPA §4.4, §5.3 |
| `maude_rule` | call graph에서 실행 relation 도달, 또는 rewrite로만 결과가 나오는 함수(`maude_rule`, membership choice) 호출. 최소 고정점 (`STATIC_ANALYSIS_P1.md`) | may | SPA §4.4, §5.3 worklist |
| `maude_disjoint` | switch 탐지: clause들이 같은 입력을 서로 다른 생성자로 검사하면 많아야 하나만 맞음. 확장: 같은 식을 서로 다른 생성자 값과 비교하는 guard, 호출한 함수의 생성자별 결과 표 | must | Mercury "switch"; 확장 부분은 문헌 근거 없음, 별도 증명 필요 |
| `maude_compute` / `maude_check` | mode 분석: 인자를 in/out으로 나누고, premise를 순서대로 보며 각 premise가 이미 아는 변수만으로 실행 가능한지(필요하면 재정렬) 확인. compute는 그 mode에서 결과가 많아야 하나(determinism)일 때 | must | Mercury "Modes"; QuickChick §4 (`out_set`, compatible); Berghofer et al. TPHOLs'09 §4.1 |
| `maude_subsume` | mode 분석 중, 출력이 여러 개가 되는 원인인 `R(x,t) ⇐ R(x,t'), S(t',t)` 모양 규칙을 찾음 | 구조 패턴 | 문헌 근거 없음 |
| `identifyFocus` | 결론 입력의 `IterE(_, ListN n)`에 대해 ① `n`을 묶는 premise(mode 분석) ② 실패할 수 있는 deconstruction(Mercury의 실패 규칙) ③ ①②가 쓰는 변수를 묶는 premise(역방향 의존). 실행 `RulePr`·`ElsePr`·`IterPr`·`MemE`는 제외 | 정책(어느 부분집합도 결과는 같음) | Mercury; 손 hint 12개와 수동 대조 일치(실행 미확인) |

`maude_compute`/`maude_check`의 mode 일관성은 Berghofer et al. §4.1의 정의를 쓴다: 입력 인자의 변수로
시작해, premise를 차례로 볼 때 그 premise의 입력 인자 변수가 이미 알려져 있어야 하고, side condition은 모든
변수가 알려져 있어야 하며, 끝에 결론의 모든 변수가 알려져 있어야 한다.
| `maude_sort` / `maude_subsort` | 실행 relation 규칙에서 sequence 변수로 쓰이는 `VariantT`에 sort; subsort는 case 포함 관계 | 정책 / 구조 비교 | 문헌 불필요 |
| `maude_array` / `maude_map` | 필드 사용 분석: 실행 상태에서 닿는 `StructT` 필드 `x*`의 모든 사용이 길이·인덱스·갱신인가. 원소가 숫자면 array | must | SPA §5.8(must) |

## 2.0 개념 근거를 지키는 작업 방식

코드보다 분석 명세를 먼저 쓴다. 분석 하나마다 아래 양식을 채우고, 근거(책·논문의 절)를 단다.

1. 질문: 이 분석이 답하는 것 (예: "이 함수는 결과가 없을 수 있는가")
2. 추상 값과 lattice: 무엇을 어떤 순서로 근사하는가 (SPA 4장)
3. IL 생성자마다 transfer 규칙: `RulePr`, `IfPr`, `LetPr`, `ElsePr`, `IterPr`, `CaseE`, `MemE`, 호출 …
4. 방향: may(과대 근사, 붙여도 안전) / must(과소 근사, 증명될 때만) (SPA §5.8)
5. 재귀: 최소 고정점, 시작값 (SPA §4.4, §5.3; Mercury는 det에서 시작)
6. 건전성 주장: 분석 결과가 참이면 무엇이 보장되는가, 그리고 근거가 없는 가정

명세는 semantic-reviewer가 근거와 대조해 검토한 뒤에 구현한다. 구현은 명세만 따른다.
정답지와 다르면 코드를 정답지에 맞추지 않는다. 명세로 설명하고, 명세를 바꿔야 하면 근거와 함께 바꾼다.

근거가 약했던 기준의 개념 근거:

| 기준 | 개념 | 근거 |
|---|---|---|
| `maude_disjoint` 확장 | 추상 값 = 가능한 생성자 집합(powerset lattice). guard마다 만족하는 생성자 집합을 계산하고, clause 쌍의 교집합이 비면 disjoint(must). 함수 결과는 입력 생성자별 요약(summary)으로 계산 | SPA 4장(powerset lattice), §8.4(functional approach: 입력 추상 값 → 출력 추상 값 요약); 기본형은 Mercury switch |
| `maude_subsume` | (입력, 출력) mode에서 그 규칙이 같은 relation을 같은 mode로 다시 불러 결과가 여럿(multi)이 되고 종료가 보장되지 않음 → determinism 분석이 찾아냄. 분리한 번역이 맞으려면 `R = R_base ; S`가 성립해야 하고, 이는 S가 반사·이행적이라는 정리에 기댐 | Mercury determinism; Berghofer §4.1(mode별 함수), §6(종료 미보장). 정리는 증명 의무로 보고(사용자 확인) |
| `identifyFocus` | ① `n`을 묶는 premise = mode 분석(Berghofer §4.1의 알려진 변수 집합) ② 실패할 수 있는 검사 = Mercury의 can-fail unification ③ ①②에 필요한 변수를 묶는 premise = 역방향 의존 분석(SPA §5.4 live variables와 같은 backward may) ④ `MemE` 선택 제외 = determinism(nondet) | 위 절들. 어느 부분집합도 실행 결과는 같다(안쪽 Step이 전부 다시 검사) |
| `maude_sort` / `maude_subsort` | 자격: case에 side condition이 없어 생성자만으로 소속이 정해지는 타입(아니면 membership 공리가 필요). subsort: variant의 case 포함(구조적 subtyping). 함께 리스트로 쓰이는 sort들은 subsort 관계여야 함(번역기 계약) | Maude 매뉴얼 §3.8(preregularity, least sort), §21.3(membership); 선택 정책은 "자격 있는 것 전부"를 기본으로 하고 사용자 선택과 비교 |
| `maude_array` / `maude_map` | 필드의 모든 사용 지점이 길이·인덱스·갱신인가를 전체 사용 지점에 대한 flow-insensitive must 분석으로 판정 | SPA §5.8(must), 3장(전체 프로그램에서 제약을 모으는 방식) |

## 2.1 문헌의 한계와 이 계획에서의 처리

Berghofer, Bulwahn, Haftmann(TPHOLs 2009) §4.1, §4.3, §5.2, §6에서 확인한 것:

| 한계 | 이 프로젝트에서 나타나는 곳 | 처리 |
|---|---|---|
| mode 일관성(§4.1)은 premise를 재정렬해서 찾는다 | 번역기는 source premise 순서를 지킨다(AGENTS.md) | 분석기는 source 순서로만 판정한다. 재정렬해야만 되는 경우는 재정렬하지 않고 진단으로 보고한다 |
| pattern matching이 되려면 결론의 입력 인자가 생성자와 변수로만 되어 있어야 한다(§4.3). 생성자가 아닌 식(`v @ w`)은 분해를 열거하는 premise로 바꾼다(§5.2) | SpecTec 결론의 sequence 연결(`val* instr* instr_1*`) | Maude 결합 매칭이 분해를 열거한다. 분해가 여럿이면 결과가 여럿이다. 이것은 `maude_rule` 사유가 아니다(번역기 계약, `STATIC_ANALYSIS_P1.md` §1) |
| 각 mode는 결과 집합(enumeration)을 돌려준다. 결과가 많아야 하나인지는 따지지 않는다(§4.2–4.3) | `maude_compute`는 결과가 많아야 하나여야 한다 | determinism 판정은 Mercury 규칙으로 따로 한다 |
| mode 추론이 성공해도 종료는 보장되지 않는다(§6) | 이행 규칙의 중간 항을 출력 mode로 열거하면 후보가 무한하다 | 이런 자리는 hint를 달지 않고 진단만 한다. 사용자 `maude_trans`/`maude_assume` 자리 |

## 3. 단계 (각 단계 끝에 보고하고 사용자 확인 후 다음 단계)

권장 실행: Opus. 추론 수준은 단계별로 적었다. 한 단계 = 한 세션이 적당하다.

### P0. 기반과 측정 — medium
1. 정답지 추출: 1.0/2.0/3.0의 Maude 번역용 hint를 (위치, 대상, hint, 인자) 목록으로 뽑는다.
2. 분석 대상 hint를 지운 spec 사본을 실험 디렉터리에 만든다(`spectec/`은 건드리지 않음).
3. 통합 방식 확인: 정답지 hint를 `annotate`로 hint를 지운 사본에 다시 써서, 평소의 spec2maude로 번역한 Maude가 기존과 같은지 확인한다.
4. 비교 도구: 분석기 출력과 정답지를 대조해 일치·누락·초과를 세고, 생성 Maude diff를 낸다.
- 완료 조건: 정답지 목록, hint를 지운 사본, 비교 도구가 있고, "hint를 지운 사본 + `annotate`로 쓴 정답지 hint의 번역이 기존 Maude와 동일"이 확인됨.
- 도구: `static_analysis/main.exe`(`list`, `annotate --add LIST -o DIR`, `compare`), `static_analysis/hint_table.ml`.

### P1. 고정점 틀 + `maude_rule` — high
1. call graph(함수 → 함수/relation 호출)를 IL에서 만든다.
2. lattice와 worklist 고정점(SPA §4.4, §5.3)을 분석 하나에 맞는 크기로 구현한다. 범용 프레임워크는 만들지 않는다.
3. `maude_rule`: "실행 relation 도달 ∨ rewrite 함수 호출"의 최소 고정점(`STATIC_ANALYSIS_P1.md`).
- 완료 조건: 1.0/2.0/3.0 정답지와 대조, 불일치마다 IL 사례와 이유.

### P2. determinism: `maude_kind`, `maude_disjoint` — high (`maude_disjoint` 확장은 xhigh)
1. Mercury의 can-fail 규칙을 IL premise와 clause 순서(첫 매칭, `ElsePr`)에 대응시켜 문서로 먼저 쓴다.
2. `maude_kind`: 실패 가능성의 최소 고정점. upstream `hint(partial)`과도 대조한다.
3. `maude_disjoint`: switch 탐지, 그다음 guard 비교 확장. 증명되지 않으면 달지 않는다.
- 완료 조건: 정답지 대조 + 분석기 hint로 번역한 Maude가 기존과 같거나 차이를 설명할 수 있음.
- 의미 검토: `maude_disjoint` 확장의 정당성은 semantic-reviewer 1회.

### P3. mode 분석: `maude_compute`/`check`/`subsume`, `identifyFocus` — xhigh
1. IL 위의 mode(입력/출력, 변수별 "앎/모름")와 premise 실행 가능 조건을 문서로 먼저 정의한다.
   지금 번역기가 `:`/`~~` 표기로 입력·출력을 나누는 관례와의 관계를 적는다.
2. relation별로 check(모두 입력)·compute(출력 있음, 결과 많아야 하나) 판정. 실패한 자리는 진단
   (변수, premise, 규칙 위치)으로 보고한다. 이것이 사용자 `maude_assume`/`maude_trans` 후보 자리다.
3. `maude_subsume` 패턴, `identifyFocus` ①②③.
- 완료 조건: 정답지 대조, 진단 목록이 현재 `maude_assume`/`maude_trans` 자리를 포함하는지 확인.
- 의미 검토: mode 정의와 compute 판정 조건은 semantic-reviewer 1회.

### P4. 표현 hint: `maude_sort`/`subsort`/`array`/`map` — medium
- sort 정책, case 포함 관계, 필드 사용 분석. 정답지와 다른 선택은 측정으로 판단할 대상으로 기록만 한다.

### P5. 종합 평가 — high
1. 사용자 hint만 남긴 spec + 분석기 hint로 1.0/2.0/3.0을 번역해 load와 기존 suite를 돌린다
   (명령·로그는 `spec2maude-verification` skill과 실험 로그 위치 규칙을 따른다).
2. 결과: hint별 일치/누락/초과, 생성 Maude 차이, suite 결과(PASS/FAIL/TIMEOUT/Unsupported 분리).
3. 일반성 점검(선택): `lean/upstream/il-semantics/`에 분석기를 돌려 진단과 hint를 본다.

## 4. 지키는 것
- 번역기의 hint 계약은 바꾸지 않는다. 분석기는 번역 단계를 대신하지 않는다(두 번째 lowering 금지).
- 판정 기준에 Wasm 이름을 쓰지 않는다. 각 출력 hint에 근거(어느 규칙/premise, 어느 분석 규칙)를 붙인다.
- 정답지와 다르다고 바로 분석기 버그로 보지 않는다. 손 hint가 틀렸거나 정책 차이일 수 있으니 사례별로 기록한다.
- 커밋은 사용자가 한다.

## 5. 참고 자료 (확인한 것)
- Møller & Schwartzbach, *Static Program Analysis*, https://cs.au.dk/~amoeller/spa/ — 4장(lattice, 고정점), 5.1–5.3(고정점 알고리즘), 5.8(may/must).
- Mercury Reference Manual, Determinism categories / Determinism checking and inference / Modes,
  https://mercurylang.org/information/doc-release/mercury_ref/Determinism-checking-and-inference.html
- Paraskevopoulou, Eline, Lampropoulos, "Computing Correctly with Inductive Relations", PLDI 2022,
  https://par.nsf.gov/servlets/purl/10407308 — §4(mode, 존재 변수 열거), §5(검증), §7–8(한계).
- Berghofer, Bulwahn, Haftmann, "Turning Inductive into Equational Specifications", TPHOLs 2009 — §4.1(mode 일관성), §4.3(컴파일 방식, 생성자 패턴 조건), §5.2(생성자가 아닌 식), §6(종료 미보장). §4.4(Isabelle 안의 증명)는 이 계획에 필요 없음.
