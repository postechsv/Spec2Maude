# Hint 분석기: 교수님 지침(2026-12-11)과의 차이와 남은 일

증거 위치: `WasmSuiteTest/spec2maude-results/20261211-stage7-final/`
(`kind-tiers/`, `tier3/`, `lit-report.md`).

## 1. 교수님 지침 요약 (12-11 미팅 00:00–12:17)

- 연구 구조는 세 부분입니다.
  1. 일반 번역(general framework)
  2. 그 위의 변형(variation)
  3. 변형에 필요한 정보(hint)를 자동으로 찾는 분석

  3번은 논문에서 하나의 연구 기여가 되어야 합니다.
- 분석 대상은 Wasm 프로그램이 아니라 SpecTec 정의 자체입니다. 교과서식 abstract interpretation이나 Rice's theorem은 관계없습니다.
- 수준: pattern matching이나 propagation이면 충분합니다.
- 할 일은 두 가지입니다.
  - (a) 변형마다 어떤 정보가 필요한지 체계적으로 목록화합니다.
  - (b) 그 분석을 SpecTec의 formal definition 위에서 formalize합니다.
- 비유: confluence를 보일 때 모든 rule 쌍의 critical pair를 검사하는 것과 같은 꼴입니다.

## 2. 지금 분석기와 비교

### 같은 점 (확인함)

분석기 12개 모듈(4,182줄, `analyzer/`)은 모두 SpecTec IL만 읽습니다. 기법은 네 가지로 나뉩니다.

| 기법 | 모듈 | 하는 일 |
|---|---|---|
| 모양 패턴 | `sorts.ml`, `stored.ml`, `rewrites.ml`(k_heatcool) | 타입 관계, 필드 사용 모양, rule 결론 모양 |
| 전파 (fixpoint) | `relations.ml`(check/compute), `rewrites.ml`(maude_rule), `focus.ml` | premise를 따라 변수 묶임과 호출 관계를 전파 |
| 쌍 비교 (critical pair 꼴) | `disjoint.ml`, `relations.ml`(함수성), `transitive.ml` | clause/rule 쌍을 unify해서 겹침이나 이행성 확인 |
| 덮개 + 실패 지점 | `kind.ml`(Maranget coverage) | clause head가 모든 입력을 덮는지, 결과식이 실패할 수 있는지 |

### 다른 점

1. **목록이 변형 기준이 아닙니다.**
   - `docs/HINT_ANALYSIS.md`는 hint마다 정리돼 있습니다.
   - 교수님이 원하는 표는 "변형 → 필요한 성질 → 담는 hint → 분석이 확인하는 충분조건"입니다.
2. **formalize가 없습니다.** 판정 기준은 OCaml 코드와 산문뿐입니다.
3. **`maude_kind`에 교수님 범위 밖의 부분이 있습니다.**
   - `arith.ml`(선형 부등식), `membership.ml`(builtin mb/cmb 읽기), 인스턴스 나열, 호출 특수화, 호출 범위가 그렇습니다.
   - 아래 측정을 보면 이 부분들이 하는 일은 작습니다.

## 3. 측정: `maude_kind`에서 확장 부분을 끄면

방법:
1. 정답 hint(3개 버전 모두)를 지웁니다.
2. 확장을 단계별로 끈 분석기로 분석합니다(`KIND_TIER`).
3. 번역하고, 커밋된 출력과 `~>` op을 비교합니다.

패치는 `kind-tiers/kind-tier.patch`에 있습니다.

| 단계 | 끈 것 | 1.0 여분 `~>` | 2.0 | 3.0 | 빠진 `~>`(위험) |
|---|---|---|---|---|---|
| 0 (지금) | 없음 | 1 | 1 | 1 | 0 |
| 4 | membership | 2 | 3 | 5 | 0 |
| 1 | 호출 문맥(특수화, 호출 범위, 호출 지점 coverage, 인스턴스) | 3 | 20 | 6 | 0 |
| 3 | 위 전부 + 산술 전체 | 3 | 24 | 12 | 0 |

- 단계 1과 2(membership만 추가로 끔)의 결과는 같아서 표에서 뺐습니다.
- 모든 단계에서 위험한 차이는 0개입니다. 늘어나는 것은 모두 안전한 `~>`입니다.
- 단계 3 출력으로 2.0과 3.0의 `i32`, `i64`, `int_exprs`, `simd_i8x16_sat_arith`, `simd_i16x8_sat_arith`를 돌렸습니다. 10개 모두 PASS이고, 지금 출력과 명령 수와 assertion 수가 같습니다(`tier3/summary.txt`).
- 해석: 패턴 + 전파만으로 정답과 거의 같습니다. 산술 등 확장(약 600줄 이상)이 더하는 것은 `~>` 몇 개를 `->`로 바꾸는 정밀도뿐입니다.

## 4. 자료 조사 (요점, 원문 확인은 `lit-report.md`의 [V] 표시)

- **SpecTec 자체가 같은 일을 합니다.**
  - PLDI 2024 논문 §3.3 (`reference/manual/`에 있음): premise에서 변수가 어디서 묶이는지 찾는 dataflow 분석을 하고, NP-hard 정리(Theorem 3.2)까지 증명합니다. 교수님이 말한 "검증된 방향"의 실제 예입니다.
  - upstream `middlend/totalize.ml`: 부분 함수를 손으로 단 `hint(partial)`로만 알아냅니다. 주석에 "for now, inference would be possible"이라고 적혀 있습니다. 우리 `maude_kind` 분석은 바로 이 추론입니다.
  - upstream `spectec/doc/Assumptions.md`: prose backend가 검사 없이 가정하는 것들을 나열합니다. "한 묶음의 rule은 서로 배타적이고 모든 입력을 덮는다(`partial` 제외)", 순환 binding 없음, `otherwise` 모양 제한입니다. 이는 우리 `maude_disjoint`, `maude_kind`, `maude_check`/`compute`와 같은 성질입니다.
- **formal IL 정의가 있습니다.**
  - upstream `spectec/doc/semantics/il/`(Rossberg, 2026-06)에 IL 문법, 치환, reduction, typing이 SpecTec으로 쓰여 있습니다.
  - README의 TODO는 이렇습니다: 실행 가능한 "computational fragment", 즉 모든 quantifier가 pattern matching으로 풀리는 부분을 정의하고 싶다. 우리 hint 조건들이 바로 "Maude로 실행 가능한 fragment"를 정하는 조건입니다.
  - 우리 고정 revision(WebAssembly/spec `b07507e`)에도 이 디렉터리가 있습니다(GitHub API로 확인).
  - 다만 `lib/il/ast.ml`과 1:1로 대응하지는 않습니다.
    - formal IL은 `ProjE`/`DotE`/`IdxE`/`SliceE`/`TheE`/`UncaseE`를 path 접근(`ACC`) 하나로 묶습니다.
    - formal IL에는 `MATCH` 식, `NOT` premise, 출력이 있는 반복 premise(`exppush`)가 있지만, `ast.ml`에는 없습니다.
    - 그래서 formalize는 `ast.ml` 생성자를 대상으로 하고, 의미는 formal IL에서 가져오며, 둘의 대응표를 둡니다(AGENTS.md 원칙과 같음).
- **비슷한 형식화의 선례:**
  - mode 일관성: Delahaye–Dubois–Étienne, TPHOLs 2007. rule마다 premise 순서와 알려진 변수 집합으로 정의합니다. critical pair처럼 rule 단위 검사입니다.
  - QuickChick, PLDI 2022.
  - PLT Redex의 `#:mode`.
  - Maude Sufficient Completeness Checker: "모든 입력에 결과가 있다"의 정식 이름이 sufficient completeness입니다.
  - Church-Rosser Checker: critical pair 검사입니다.
  - Maranget, JFP 2007: 순서 있는 clause의 coverage를 다룹니다.
  - P4-SpecTec(2026): 사용자가 `hint(input)`을 달고, 정적 binding 분석을 합니다. 결정성은 런타임에서만 확인합니다.
- 변형에 필요한 hint 전체를 목록화하고 자동으로 추론한 선행 연구는 찾지 못했습니다. 이 부분이 기여 후보입니다.

## 5. 해야 할 일 (순서대로, 이것으로 끝)

1. **카탈로그 작성.** 아래 초안 표를 완성합니다. 칸마다 번역기 코드 위치를 근거로 붙이고, "안전한 방향"은 작은 반례 실험으로 확인합니다.
2. **formalize.**
   - IL 문법은 Rossberg의 `1-syntax.spectec`과 우리 `lib/il/ast.ml` 중 고정 revision에 맞는 것을 씁니다. 먼저 둘이 같은지 확인합니다.
   - 분석마다 판정 규칙(추론 규칙 꼴)과 "충분조건 ⇒ 성질" 보조정리를 씁니다.
   - 네 묶음으로 나눕니다.
     - (a) mode/binding 전파: `maude_check`/`compute`, `maude_rule`, `identifyFocus`. Delahaye 꼴.
       2a 초안(2026-12-11): `analyzer/techrep/analysis.tex` (빌드: `analyzer/techrep/main.tex`). `maude_compute` 함수성 판정 구멍을 찾음(카탈로그 3절 1b).
     - (b) 덮개: `maude_kind`. sufficient completeness, Maranget.
       2b 초안(2026-12-11): `analyzer/techrep/coverage.tex`. 분석기 구멍 7개와 번역기 불일치 3개를 찾음(카탈로그 3절 1d).
     - (c) 쌍 비교: `maude_disjoint`, 함수성, 이행성. critical pair 꼴.
       2c 초안(2026-12-11): `analyzer/techrep/pairs.tex`. disjoint 이름 충돌, subsume 조건 누락 6개를 찾음(카탈로그 3절 1e).
     - (d) 모양: `maude_sort`/`subsort`, `maude_map`/`array`, `k_heatcool`.
       2d 초안(2026-12-11): `analyzer/techrep/shapes.tex`. sort 구멍 3개, 번역기 문제 3개를 찾음(카탈로그 3절 1f). 2단계(정식화) 초안 완료.
   - 결과물은 `analyzer/techrep/`(2026-12-11 사용자 지시)입니다.
3. **구현을 formalize에 맞추기.**
   - `maude_kind`를 패턴 + 전파 핵심(위의 단계 3)으로 줄입니다. `arith.ml`, `membership.ml`, 인스턴스 나열, 특수화, 호출 범위를 지웁니다.
   - 비용은 측정상 안전한 `~>` 3/24/12개입니다.
   - 다른 모듈도 formal 규칙과 다른 곳이 있으면 규칙 쪽에 맞춥니다.
4. **CLI 정리 (8단계).**
5. **평가.**
   - 손으로 단 hint와 비교합니다: 3개 버전, 위험한 차이 0, 안전한 차이 목록.
   - 선택: Wasm이 아닌 SpecTec 스펙(P4-SpecTec 등)에 그대로 적용합니다.

soundness에 대해 (전사 `~/Downloads/1211PM-transcript.txt`로 확인, 자동 전사라 문구가 부정확할 수 있음):
- [00:05:24] "soundness 아무 상관없고"는 FindBugs처럼 흔한 오류 패턴을 찍어 주는 도구를 두고 한 말입니다.
- 번역에 대해서는 [00:38:09] "sound한 rule이 안 됐기 때문에", [00:50:29] "substitution이 partition이어야", [00:50:59] "빼려면 unreachable을 증명하라"고 하셨습니다.
- 그러니 hint 분석도 "충분조건 ⇒ 성질"(안전한 방향)을 지켜야 합니다.

교수님께 확인할 것: formalize할 IL 정의로 Rossberg의 것(고정 revision에 있음)을 기준으로 써도 되는지.

## 6. 카탈로그 초안 (1번의 시작점, 아직 확인 전)

1번 완료(2026-12-11): [HINT_CATALOG.md](HINT_CATALOG.md). 아래 초안과 달라진 점은 그 문서의 1절 끝에 있습니다. 특히 `maude_subsume`은 이행성만으로 부족합니다(그 문서 3절).

| 변형 (번역이 하는 일) | 필요한 성질 | hint | 분석이 보는 충분조건 | 안전한 방향 |
|---|---|---|---|---|
| 함수를 `->` op으로 선언 | 모든 입력에 결과 (sufficient completeness) | `maude_kind`(없을 때 `->`) | head coverage, 실패 지점 없음, 부르는 함수가 total | 여분 안전, 누락 위험 (`$growtable` WRONG_RESULT 사례) |
| clause의 "앞 clause 아님" 조건 생략 | clause끼리 배타적 | `maude_disjoint` | 모든 겹치는 쌍에서 조건 충돌 | 누락 안전, 여분 위험 |
| relation을 계산 등식으로 | 입력마다 출력 하나 (mode + 함수성) | `maude_compute` | 출력이 premise 순서대로 묶임, rule 쌍의 입력 충돌 | 함수성 못 보이면 ASSUMED |
| relation을 검사 등식으로 | 모든 인자가 입력으로 주어짐 | `maude_check` | 쓰이는 지점마다 인자가 묶여 있음 | 확인 필요 |
| 재귀 rule을 별도 검사로 | 검사 relation이 이행적 | `maude_subsume` | rule 쌍 합성 (`transitive.ml`) | 못 보이면 ASSUMED |
| 함수를 rewrite rule로 | 값이 rewriting으로 정해짐 | `maude_rule` | 실행 premise나 선택이 호출을 따라 전파 | 확인 필요 |
| heating/cooling 번역 | 의미 같음 (선택) | `k_heatcool` | rule 결론 모양 | 둘 다 같은 의미 (설계) |
| focus 검색 조건 | focus 길이를 정하는 premise | `identifyFocus` | 길이 변수를 묶는 premise 전파 | 확인 필요 |
| 타입을 sort로 | 실행 sequence의 원소 타입 | `maude_sort`/`subsort` | 실행 relation 타입, IL subtype | 확인 필요 |
| 필드를 map/array로 | 모든 사용이 표현에서 직접 됨 | `maude_map`/`array` | 필드 사용 모양 목록 | 지원 안 되는 사용은 번역기가 거부 |
| premise 생략 / 이행 규칙 제한 | 외부 가정 | `maude_assume`/`trans` | 고정 목록 | 항상 ASSUMED |
| 본문 없는 함수 | 손 구현 | `builtin` | 사용자 몫 | 분석 대상 아님 |

## 7. 작업 순서와 추론 수준 (Opus 5.5)

단계마다 새 세션에서 이 문서를 가리키며 시작합니다. 이 세션은 이미 길어서 새 세션이 낫습니다.

| 순서 | 작업 | 추론 수준 | 이유 |
|---|---|---|---|
| 0 | 이 문서 커밋 (사용자) | - | 나머지는 커밋됨 |
| 1 | 카탈로그: 6절 표의 "확인 필요" 칸을 번역기 코드와 작은 반례 실험으로 채움 | high | 코드 읽기와 실험. 깊은 증명은 아님 |
| 2a | formalize: mode/binding 전파 (check/compute, maude_rule, identifyFocus) | high | 판정 규칙과 건전성 증명 |
| 2b | formalize: 덮개 (maude_kind, sufficient completeness, ordered clauses와 otherwise) | high | 증명이 가장 까다로움 |
| 2c | formalize: 쌍 비교 (maude_disjoint, 함수성, 이행성) | high | critical pair 꼴 증명 |
| 2d | formalize: 모양 (sort/subsort, map/array, k_heatcool) | high | 규칙이 단순함 |
| 3 | 구현을 규칙에 맞춤 (maude_kind 핵심만 남기기 등), 정답 비교와 wast 재확인 | high | 지우는 작업 위주. 검사 스크립트가 있음 |
| 4 | CLI 정리 | medium | 출력 형식 |
| 5 | 평가 표 (손 hint 대비, 선택: 다른 스펙) | medium | 집계 |

2a–2d는 서로 독립이라 따로 진행할 수 있습니다. 끝날 때마다 semantic-reviewer 한 명이 증명을 검토합니다.
