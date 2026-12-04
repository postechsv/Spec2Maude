# 최적화 계획

## 1. `call_ref-hostfunc-res`의 불필요한 타입 계산

현재 조건 순서에서는 fib의 함수 정보를 가져오고, fib의 타입을 계산한 뒤, 코드가 `HOSTFUNC`인지 검사한다. fib는 일반 Wasm 함수이므로 마지막 검사에서 실패한다. 앞선 타입 계산이 반복해서 낭비된다.

`hint(check_first "hf")` 같은 명시적 순서 지정으로, 함수 정보를 가져온 다음 코드가 `HOSTFUNC`인지 먼저 검사하고, 실제 `HOSTFUNC`일 때만 타입을 계산하는 방안을 실험한다. 이 순서 변경은 **baseline이 아니라 최적화**이며, 원본 조건의 바인딩·부분성·가능한 결과를 보존하는지 확인해야 한다. 특정 Wasm 규칙에 맞춰 번역기가 순서를 추측하면 하드코딩이 될 수 있다. **아이디어:** 원본 조건의 변수 의존성과 안전한 교환 가능성을 정적 분석해 필요한 hint를 제안하거나 부여할 수 있을까? 자동 부여가 정당한지는 별도 검증한다.

## 2. K embedding

현재 main의 heating/cooling은 실행 요청과 hole을 만들고 다시 결합한다. 프로파일에서 관찰한 이 구조적 비용을 줄이기 위해 `opt/kstate-embedding`의 `kstate(C, K)` 방식을 비교한다. 이 방식은 열린 문맥을 `K`에 보관하고, 안쪽 실행을 이어가다가 결과를 원래 문맥에 되돌린다.

opt 브랜치의 코드를 그대로 baseline에 넣지 않는다. 특히 focus 위치와 앞뒤 부분의 역할은 원본 규칙과 명시적 hint에서 얻어야 하며, 특정 Wasm 목록 배치를 전제해서는 안 된다. 적용 가능한 문맥, 닫힌 내부를 다시 열지 않는 조건, 원본 상태와 `kstate`의 대응 관계를 먼저 정한다. 그다음 같은 입력·명령·도구 버전으로 main과 rewrite 수, 시간, 탐색 결과를 비교하고 가능한 결과와 상태 대응을 검증한다. fib에서 줄어든 rewrite 수만으로 의미 보존이나 일반성을 주장하지 않는다.

## 3. 문맥 분해의 partial evaluation (technique B)

2026-12-04 개인 미팅에서 정한 2차 목표다. 1차 목표인 "deterministic 실행의 search 경로가 condition 평가까지 포함해 일자"를 달성한 뒤에 진행한다.

**관찰.** `Step/ctxt-instrs`의 heat 규칙은 sequence를 identifyFocus로 분해한다. 그런데 `3 FRAME{...} ADD`처럼 sequence 안에 FRAME·LABEL·HANDLER가 있으면, 분해 결과는 항상 `{ 값들 | FRAME{...} | 나머지 }`로 정해져 있다. 그래도 identifyFocus를 매번 평가한다. 1204 슬라이드 5에 따르면 fib(10)에서 identifyFocus 결과의 약 78%가 이 경우다(학생 측정, 재실행 안 함).

**버린 안.** `hint(k_heatcool_ctxt "LABEL_ FRAME_ HANDLER_")`로 이 세 생성자만 identifyFocus 없이 LHS에서 바로 자르는 안(Idea 2)은 쓰지 않는다. 같은 원칙에서 어떤 규칙은 identifyFocus를 거치고 어떤 규칙은 손으로 고른 목록 때문에 거치지 않게 된다. 그러면 빠진 경우가 없다는 근거가 "테스트를 많이 했다"뿐이다. 슬라이드 6의 시간 단축은 이 방향이 얻을 수 있는 이득의 참고치일 뿐이고, 채택 근거가 아니다.

**방향.** 규칙은 지금처럼 하나의 원칙(`hint(k_heatcool)`)으로 만든다. 그다음 규칙마다, ground term 없이 LHS만으로 결과가 정해지는 계산을 미리 계산해 규칙에 반영한다(partial evaluation). 컴파일러가 컴파일 시점에 값이 확정되는 호출을 그 값으로 바꾸는 것과 같다.

- 일반형은 variant다. 어떤 term t에 대해 쌍 `(θ_i, u_i)`의 목록을 얻는다. 여기서 `u_i`는 `tθ_i`의 정규형이다. θ_i들의 instance를 합치면 t의 모든 instance가 덮여야 한다. 목록이 유한하면 규칙을 θ_i마다 instantiate해 쪼개고, 계산 결과를 u_i로 바꿔 쓴다. 목록이 무한하면 partial evaluation을 하지 않는다.
- FRAME 경우는 θ가 identity 하나뿐인 경우다. narrowing 없이 rewriting만으로 identifyFocus 결과가 나온다.
- 같은 기법이 `Step/ctxt-instrs`의 θ₁/θ₂ 분할에도 해당한다. 분할 뒤 `VAL* =/= eps or INSTR_1* =/= eps` 조건이 각 규칙에서 `true`로 정해지므로 지울 수 있다. 값만 남은 LABEL처럼 identifyFocus가 항상 실패하는 규칙은 partial evaluation으로 사라진다.
- 교수님 의견: deterministic한 identifyFocus는 이 방법으로 FRAME만이 아니라 모두 없앨 수 있다. 이 작업은 손으로 Wasm 규칙을 고치는 것이 아니라 Maude의 automated reasoning으로 기계적으로 해야 한다.

**정확성 조건.** 쪼갠 규칙들이 원래 규칙의 모든 instance를 덮어야 한다. 또 각 규칙에 반영한 결과가 그 instance들에서 원래 계산과 같아야 한다. 겹치는 θ가 있으면 같은 후속 상태가 중복되지 않는지도 확인한다. source 규칙의 binding, premise 순서, 가능한 결과, Step 경계는 그대로여야 한다.

**열린 문제.**
- identifyFocus는 현재 equation이 아니라 rule이다. 한 sequence를 여러 방식으로 나눌 수 있기 때문이다(`translator/heatcool.ml` 머리 주석). variant는 equational theory(FVP)에 대한 도구이므로 그대로 적용할 수 없다. 특정 LHS 모양에서 분해가 유일하다는 것을 무엇으로 보이는지, 그 경우에만 equation처럼 계산해도 되는지 정해야 한다.
- partial evaluation을 번역기가 할지(OCaml에서 Maude 호출), 생성된 모듈에 대한 별도 단계로 할지 정해야 한다. 어느 쪽이든 IL을 Maude로 옮기는 번역과 구분되는 최적화 단계로 기록한다.

**다음 단계.**
1. Maude 3.5.1 매뉴얼 14장 "Variants and Variant Unification"을 읽는다(`reference/manual/Maude3.5.1-manual.pdf`, 14.2 Term variants, 14.4 `get variants`). narrowing 관련 장도 함께 본다.
2. FRAME 하나를 대상으로 heat 규칙 LHS에 identifyFocus를 symbolic하게 적용한다. 결과가 identity substitution 하나로 정해지는지 손 예제로 확인한다.
3. 같은 입력·명령·Maude 버전으로 기존 규칙과 비교한다(`set profile on .`, `show profile .`, fib(10)/fib(20)). search 결과와 상태 대응을 확인한다.
