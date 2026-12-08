# 최적화 계획

technique B는 baseline(technique A, `BASELINE_PLAN.md`) 위에서 하는 최적화다. partial evaluation, POR(partial order reduction), invisible transition reduction을 다룬다. 각 기법은 의미 보존(또는 모델체킹 결과 보존)을 따로 논증해야 한다.

## 1. `call_ref-hostfunc-res`의 불필요한 타입 계산

현재 조건 순서에서는 fib의 함수 정보를 가져오고, fib의 타입을 계산한 뒤, 코드가 `HOSTFUNC`인지 검사한다. fib는 일반 Wasm 함수이므로 마지막 검사에서 실패한다. 앞선 타입 계산이 반복해서 낭비된다.

`hint(check_first "hf")` 같은 명시적 순서 지정으로, 함수 정보를 가져온 다음 코드가 `HOSTFUNC`인지 먼저 검사하고, 실제 `HOSTFUNC`일 때만 타입을 계산하는 방안을 실험한다. 이 순서 변경은 **baseline이 아니라 최적화**이며, 원본 조건의 바인딩·부분성·가능한 결과를 보존하는지 확인해야 한다. 특정 Wasm 규칙에 맞춰 번역기가 순서를 추측하면 하드코딩이 될 수 있다. **아이디어:** 원본 조건의 변수 의존성과 안전한 교환 가능성을 정적 분석해 필요한 hint를 제안하거나 부여할 수 있을까? 자동 부여가 정당한지는 별도 검증한다.

## 2. 문맥 분해의 partial evaluation (technique B)

**문제점.** `Step/ctxt-instrs`의 heat 규칙은 sequence를 identifyFocus로 분해한다. sequence 안에 FRAME이 있으면(예: `3 FRAME{fib(4)} ADD`) 분해 결과는 항상 `{ 값들 | FRAME{...} | 나머지 }`로 정해져 있다. 그런데도 실행할 때마다 identifyFocus를 평가한다. LABEL과 HANDLER도 같다. fib(10)에서는 identifyFocus 결과의 약 78%가 이 경우다(1204 슬라이드 5).

**교수님 해결책 (2026-12-04 미팅).**
- partial evaluation으로 해결한다. 결과가 이미 정해진 계산은 실행할 때 하지 말고 미리 계산해 규칙에 넣는다.
- ground term이 없어도 현재 규칙의 LHS만으로 symbolic하게 계산할 수 있다. FRAME 경우는 narrowing 없이 rewriting만으로 결과가 나온다.
- 일반적으로는 narrowing(variant)을 정확히 해야 한다. 가능한 경우를 모두 덮는 `(substitution, 결과)` 목록을 얻고, 목록이 유한하면 그만큼 규칙을 쪼갠다. FRAME은 이 목록이 identity substitution 하나인 경우다. Maude 매뉴얼의 Variant 장을 볼 것.
- `hint(k_heatcool_ctxt "LABEL_ FRAME_ HANDLER_")`처럼 손으로 목록을 정하지 않는다(Idea 2 기각). 규칙은 하나의 원칙으로 만들고, partial evaluation은 Maude의 automated reasoning으로 기계적으로 한다. 그래야 correctness를 주장할 수 있고, FRAME만이 아니라 deterministic한 identifyFocus 전부에 적용된다.
- 2차 목표다. 1차 목표인 "deterministic 실행은 condition까지 포함해 일자"를 먼저 이룬다.

## 3. 이미 떼어낸 focus의 재분해 (technique B)

**문제점.** K 방식에서 `Step(Z ; 2 3 add 나머지)`를 ctxt-instrs heat로 열면 `Step(Z ; 2 3 add)`가 된다. 이 상태에 ctxt-instrs heat가 다시 시도되어 identifyFocus를 평가하고, 결과가 `{ nil | 2 3 add | nil }`이라 `_or_(VAL* =/= nil, INSTR_1* =/= nil)`에서 버린다. 이어서 pure/read heat가 identifyFocusPure/Read로 같은 redex를 다시 확인하고, 명령 규칙의 LHS가 또 매칭한다. 분기는 아니고(새 상태를 만들지 않음) 조건 평가 낭비다. main과 K 방식 모두 fib(10)에서 618번이다.

**왜 technique A로는 안 되나.** `2 3 4 add`(앞에 2가 남음)와 `3 4 add`(전체가 focus)는 LHS 모양이 같다. 구분하려면 key 명령이 값을 몇 개 소비하는지 알아야 하고, 그 정보는 focus 규칙 안에만 있다. ctxt-instrs를 θ₁/θ₂ multiple rule로 나눠도 같은 경우가 θ₁에 걸린다.

**아이디어 (partial evaluation).**
- focus 규칙의 결과가 어느 하위 관계(Step_pure, Step_read, Step)로 가는지는 번역 시점에 정해져 있다. focus 규칙이 열린 요청을 바로 돌려주게 한다. 예: `{ VAL* | Step-pure(C1 C2 BINOP) ~> hole-Step-pure(Z) | INSTR_1* }`. 그러면 `Step(Z ; 2 3 add)` 상태가 생기지 않는다. driver 조건 search의 중간 상태도 Step마다 하나 준다(5번).
- 또는 key별로 소비하는 값의 개수를 focus 규칙에서 미리 계산해 heat 조건에 넣는다.
- heat 두 개를 하나로 합치므로 source rule과 Maude 문장의 대응이 바뀐다. 가능한 결과가 보존되는지 따로 논증해야 한다.

## 4. 분해(split)마다 반복되는 조건 계산 (technique B)

**문제점.** `(VAL*-1 VAL*)`처럼 값 접두를 다시 나누는 focus 규칙(block, loop, try_table, call_ref, throw, struct.new, array.new_fixed 등)은 가능한 split마다 조건을 처음부터 평가한다. 함수 정보 조회, 타입 계산(`Expand`, blocktype)을 한 뒤에야 `size(VAL*) = size(T_1*)`에서 틀린 split을 버린다. fib(10)에서 call_ref focus는 440번 시도 중 176번만 남는다. focus 규칙, context 식, 실제 Step 규칙에서 같은 일이 반복된다. 1번과 같은 종류의 문제다.

**아이디어.** split과 무관한 계산(함수 정보, 타입)은 split 열거 전에 한 번만 하고, split 열거 뒤에는 `size` 검사만 한다. 이는 source premise 순서를 바꾸는 최적화이므로 바인딩·부분성·가능한 결과 보존을 확인해야 한다. 1번처럼 명시적 hint로 고르거나, 변수 의존성 분석으로 안전한 순서 교환을 찾는다.

## 5. driver rewrite condition 안의 중간 상태 (technique B)

**문제점.** driver `crl [step] : exec(T) => exec(T2) if wrap(T) => T2`는 Step마다 조건 search를 새로 열고, 거치는 상태(heat한 상태, 하위 요청, 결과)를 store까지 포함해 hash-cons한다. K 방식 + 4인자 프로토타입의 fib(20)에서 이 부분이 시간의 대부분이다(측정용으로 조건을 뺀 driver: 7.3 s → 3.0 s).

**baseline에서는 조건을 유지한다.** Step 안의 rewrite를 상태로 보이지 않게 하는 방법은 rewrite condition과 equation뿐이다. 조건을 빼고 rule을 이으면 중간 상태가 모델체킹 상태가 되어 허용하지 않는다. heat를 equation으로 만들면(`opt/kstate-embedding` 방식) `trap-instrs`, `throw_ref-instrs`처럼 분해가 여러 개인 규칙에서 equation이 성립하지 않는다. 그 규칙만 예외로 두는 것은 일반성 때문에 기각되었다.

**아이디어.**
- 조건 search 안의 중간 상태 수를 줄인다(3번의 직접 dispatch).
- 도구 차원의 대안으로 strategy 언어와 opaque strategy를 쓰는 strategy-aware model checker(umaudemc)를 검토할 수 있다. 지원 여부와 비용은 확인하지 않았다.

## 6. substitution에 따른 premise 특수화 (technique B)

ctxt-instrs를 θ₁ = { VALS ↦ VAL+ }, θ₂ = { VALS ↦ nil, REST ↦ REST+ }로 나누면, θ₂에서는 결과의 `VAL*`가 항상 `nil`이다. 따라서 `val* =/= eps \/ instr_1* =/= eps`는 `instr_1* =/= eps`로 줄고, 결과 패턴 `{ nil | ... | INSTR_1+ }`로 바꿀 수 있다. 조건을 미리 계산해 지우는 것이므로 baseline의 multiple rule에서는 premise를 그대로 두고, 특수화는 2번의 partial evaluation 틀에서 다룬다.

## 열린 문제: cool 때의 identifyFocusContext 검사

K 방식에서는 label/frame/instrs hole 안에서 한 Step이 끝날 때마다 cool 조건 `identifyFocusContext(...) =/= true`를 평가한다. 대부분 "아직 남음"이라 cool하지 않고, 다음 Step의 heat가 같은 focus를 다시 찾는다(fib(10)에서 약 2,000번, Step당 약 1번). 검사 결과를 다음 heat에 넘길 방법은 아직 없다. 4인자 분해 덕에 한 번의 비용은 작지만 측정하지 않았다.

실험 기록: `WasmSuiteTest/spec2maude-results/20261208-kstate-cond/` (README.md, DESIGN-identifyfocus.md).
