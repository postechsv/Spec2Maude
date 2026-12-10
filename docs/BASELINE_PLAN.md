# Baseline 계획

baseline(technique A)은 source 규칙의 의미와 한 rewrite = 한 source Step 대응을 유지하면서, 실행마다 반복되는 identifyFocus 계산을 줄인다. 결과가 이미 정해진 계산을 미리 계산하는 것(partial evaluation)은 baseline이 아니며 `OPTIMIZATION_PLAN.md`에서 다룬다.

1. heatcool 번역을 hint로 고른다: `k_heatcool`, `k_heatcool_proper`(identifyFocus/Context 4인자), `multiple_rule`
2. 안이 다 끝났을 때만 cool (K 방식, 남아 있으면 열어 둔다)

## 1. hint 조합과 번역 결과

| hint | 결과 |
|---|---|
| `k_heatcool` | 1-1 |
| `k_heatcool` + `multiple_rule` | 1-2 |
| `k_heatcool_proper` (+ syntax의 `maude_proper`) | 1-3 |
| `k_heatcool_proper` + `multiple_rule` | 1-4 |

어느 경우에도 `step-ctxt-instrs-filter` 같은 보조 연산은 만들지 않는다.

### 1-1. `hint(k_heatcool "val* instr* instr_1*")`

규칙을 heating/cooling으로 번역한다. hint 인자는 LHS에서 묶을 변수를 정한다. 묶은 sequence를 identifyFocus에 통째로 넘긴다.

```spectec
rule Step/ctxt-instrs:
  z; val* instr* instr_1*  ~>  z'; val* instr'* instr_1*
  -- Step: z; instr* ~> z'; instr'*
  -- if (val* =/= eps \/ instr_1* =/= eps)
  hint(k_heatcool "val* instr* instr_1*")
```

```maude
crl [step-ctxt-instrs-heat] :
    Step(Z ; INSTRS)
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
    if identifyFocus(Z ; INSTRS) => { VAL* | (Z ; INSTR*) | INSTR_1* }
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .
```

### 1-2. 1-1 + `hint(multiple_rule)`

premise의 disjunction에 맞춰 규칙을 둘로 나눈다. 1-1에서는 `val*`, `instr_1*`가 identifyFocus의 결과로 묶이므로, substitution을 결과 패턴에 적용한다. θ₁ = { val* ↦ val+ }, θ₂ = { val* ↦ eps, instr_1* ↦ instr_1+ }. 두 경우는 겹치지 않고 `_or_`가 없어진다. 두 규칙이 같은 입력에 identifyFocus를 각각 평가한다.

```maude
--- θ₁ = { val* ↦ val+ }
crl [step-ctxt-instrs-heat-1] :
    Step(Z ; INSTRS)
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL+, INSTR_1*)
    if identifyFocus(Z ; INSTRS) => { VAL+ | (Z ; INSTR*) | INSTR_1* } .

--- θ₂ = { val* ↦ eps, instr_1* ↦ instr_1+ }
crl [step-ctxt-instrs-heat-2] :
    Step(Z ; INSTRS)
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(nil, INSTR_1+)
    if identifyFocus(Z ; INSTRS) => { nil | (Z ; INSTR*) | INSTR_1+ } .
```

hint가 `"instr* instr_1*"`이면 1-4에서 proper만 뺀 모양이다. θ₁은 LHS에서 앞에 값을 하나 이상 떼고, identifyFocus에는 sequence 전체를 넘긴다. `_or_`는 identifyFocus 결과의 `VAL*`로 건다.

```maude
--- θ₁ = { val* ↦ val+ }
crl [step-ctxt-instrs-heat-1] :
    Step(Z ; (VAL+ INSTRS))
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
    if identifyFocus(Z ; (VAL+ INSTRS)) => { VAL* | (Z ; INSTR*) | INSTR_1* }
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .

--- θ₂ = { val* ↦ eps }
crl [step-ctxt-instrs-heat-2] :
    Step(Z ; INSTRS+)
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(nil, INSTR_1+)
    if identifyFocus(Z ; INSTRS+) => { nil | (Z ; INSTR*) | INSTR_1+ } .
```

### 1-3. `hint(k_heatcool_proper "instr* instr_1*")` + `hint(maude_proper)`

`maude_proper`를 붙인 syntax에서 값(`val`)이 아닌 생성자를 sort `InstrProper`로 만든다. `k_heatcool_proper`는 묶는 sequence를 `VALS P REST`(앞의 값들 / 첫 proper 명령 / 나머지)로 두고, 그 셋을 identifyFocus / identifyFocusContext의 인자로 넘긴다.

```spectec
syntax instr hint(desc "instruction") hint(maude_sort) hint(maude_proper) = ...

rule Step/ctxt-instrs:
  z; val* instr* instr_1*  ~>  z'; val* instr'* instr_1*
  -- Step: z; instr* ~> z'; instr'*
  -- if (val* =/= eps \/ instr_1* =/= eps)
  hint(k_heatcool_proper "instr* instr_1*")
```

```maude
crl [step-ctxt-instrs-heat] :
    Step(Z ; (VALS (P REST)))
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
    if identifyFocus(Z, VALS, P, REST) => { VAL* | (Z ; INSTR*) | INSTR_1* }
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .
```

**identifyFocus / identifyFocusContext 4인자.** focus 규칙과 context 식의 LHS는 원래 sequence에서 앞의 값들을 2번째 인자, 첫 proper 명령을 3번째, 나머지를 4번째 인자로 둔다.

```maude
sort InstrProper .  subsort InstrProper < instr .
op NOP : -> InstrProper [ctor] .
op identifyFocus        : SpectecTerminal ValList InstrProper InstrList -> FocusSearch [frozen (1 2 3 4)] .
op identifyFocusContext : SpectecTerminal ValList InstrProper InstrList -> Bool .

--- k_heatcool (1-1, 1-2)
rl [focus-nop] : identifyFocus(Z ; (VAL* (NOP INSTR_1*))) => { VAL* | (Z ; NOP) | INSTR_1* } .
--- k_heatcool_proper (1-3, 1-4)
rl [focus-nop] : identifyFocus(Z, VAL*, NOP, INSTR_1*) => { VAL* | (Z ; NOP) | INSTR_1* } .
eq [context-focus-nop] : identifyFocusContext(Z, VAL*, NOP, INSTR_1*) = true .
```

`VALS : ValList`, `P : InstrProper`이므로 분해는 첫 proper 명령 한 곳으로 정해진다. 1인자 버전은 LHS마다 AU matching으로 자를 위치를 열거하다 실패한다. heat LHS만 분해하고 identifyFocus를 1인자로 두면 이 비용은 그대로다. identifyFocus는 결과(분해)가 여러 개일 수 있으므로 rule, identifyFocusContext는 `= true` 식만 있는 존재 판정이므로 equation이다.

**identifyFocusContext를 쓰는 다른 heatcool 규칙.** identifyFocusContext는 여러 규칙이 같이 쓰는 op이므로, `k_heatcool_proper`는 `Step/ctxt-instrs`와 함께 `Step/ctxt-label`, `Step/ctxt-handler`, `Step/ctxt-frame`, `Steps/trans`에 붙인다. 일부에만 붙어 있으면 진단을 낸다. 나머지 heatcool 규칙(`Step/pure`, `Step/read`, `Eval_expr`)은 각자의 identify 함수(sequence 전체를 매칭)를 쓰므로 해당하지 않는다.

```spectec
rule Step/ctxt-label:
  z; (LABEL_ n `{instr_0*} instr*)  ~>  z'; (LABEL_ n `{instr_0*} instr'*)
  -- Step: z; instr* ~> z'; instr'*
  hint(k_heatcool_proper "instr*")
```

```maude
crl [step-ctxt-label-heat] :
    Step(Z ; (LABEL- N { INSTR_0* } (VALS (P REST))))
    =>
    Step(Z ; (VALS (P REST))) ~> hole-Step-ctxt-label(INSTR_0*, N)
    if identifyFocusContext(Z, VALS, P, REST) .

crl [step-ctxt-handler-heat] :
    Step(Z ; (HANDLER- N { CATCH* } (VALS (P REST))))
    =>
    Step(Z ; (VALS (P REST))) ~> hole-Step-ctxt-handler(CATCH*, N)
    if identifyFocusContext(Z, VALS, P, REST) .

crl [step-ctxt-frame-heat] :
    Step((S ; F) ; (FRAME- N { F' } (VALS (P REST))))
    =>
    Step((S ; F') ; (VALS (P REST))) ~> hole-Step-ctxt-frame(N, F)
    if identifyFocusContext((S ; F'), VALS, P, REST) .

crl [steps-trans-heat] :
    Steps(Z ; (VALS (P REST)))
    =>
    Step(Z ; (VALS (P REST))) ~> hole-Steps-trans-Step
    if identifyFocusContext(Z, VALS, P, REST) .
```

### 1-4. 1-3 + `hint(multiple_rule)`

LHS의 분해 위에서 규칙을 둘로 나눈다. θ₁ = { VALS ↦ VAL+ }, θ₂ = { VALS ↦ nil, REST ↦ REST+ }. 두 LHS는 겹치지 않고, 합치면 길이 2 이상이고 proper 명령을 포함한 sequence 전체와 같다. source premise `_or_`는 두 규칙에 그대로 둔다(θ₂에서 premise를 줄이는 것은 partial evaluation, `OPTIMIZATION_PLAN.md` 6번).

```spectec
rule Step/ctxt-instrs:
  z; val* instr* instr_1*  ~>  z'; val* instr'* instr_1*
  -- Step: z; instr* ~> z'; instr'*
  -- if (val* =/= eps \/ instr_1* =/= eps)
  hint(k_heatcool_proper "instr* instr_1*")
  hint(multiple_rule)
```

```maude
--- θ₁ = { VALS ↦ VAL+ }
crl [step-ctxt-instrs-heat-1] :
    Step(Z ; (VAL+ (P REST)))
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
    if identifyFocus(Z, VAL+, P, REST) => { VAL* | (Z ; INSTR*) | INSTR_1* }
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .

--- θ₂ = { VALS ↦ nil, REST ↦ REST+ }
crl [step-ctxt-instrs-heat-2] :
    Step(Z ; (P REST+))
    =>
    Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
    if identifyFocus(Z, nil, P, REST+) => { VAL* | (Z ; INSTR*) | INSTR_1* }
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .
```

=> CLI 기본 option: 분석기가 기본으로 hint(k_heatcool_proper "instr* instr_1*"), hint(multiple_rule)을 뱉게하자 (CLI가 사용자한테 성능을 위해 달았다고 보고 해야함 / baseline이니까 괜찮음 / 나중에 POR 등을 껐다 키려면 CLI에 옵션을 주게 하면 됨) 
=> CLI Strict mode: --strict면 hint(k_heatcool) 등은 사용자가 달게끔 하자

## 2. 안이 다 끝났을 때만 cool

label/handler/frame/instrs hole을 한 번 열면, 안에 할 일이 남아 있는 동안 열어 둔다. 실행 상태는 `T : KCont`(config `~>` hole들)이고, driver는 가장 안쪽 config에 `Step`을 씌워 한 source Step을 간다. driver는 rewrite condition을 유지한다(`OPTIMIZATION_PLAN.md` 5번).

```maude
sort KCont .  subsort SpectecTerminal < KCont < Step-Request .
op _~>_ : KCont Hole-Step-ctxt-label -> KCont [frozen (2)] .   --- instrs, handler, frame도 같다
op wrap : KCont -> Step-Request .
eq wrap(C) = Step(C) .
eq wrap(T ~> HL) = wrap(T) ~> HL .
crl [step] : exec(T) => exec(T2) if wrap(T) => T2 .
```

cool은 안이 값만 남았으면 바로, 아니면 identifyFocusContext가 `true`가 아닐 때만 한다. `k_heatcool_proper`일 때:

```maude
eq  [step-ctxt-label-cool-vals] : (Z' ; VALS') ~> hole-Step-ctxt-label(INSTR_0*, N)
      = Z' ; (LABEL- N { INSTR_0* } VALS') .
ceq [step-ctxt-label-cool] : (Z' ; (VALS (P REST))) ~> hole-Step-ctxt-label(INSTR_0*, N)
      = Z' ; (LABEL- N { INSTR_0* } (VALS (P REST)))
    if identifyFocusContext(Z', VALS, P, REST) =/= true .
```

`k_heatcool`일 때는 `ceq (Z' ; INSTR'*) ~> hole... = ... if identifyFocusContext(Z' ; INSTR'*) =/= true` 하나다.

이 방식이 맞으려면 두 가지가 함께 필요하다.

- **2-a. identifyFocusContext가 더 갈 수 없는 모양에서 `true`가 아니어야 한다.** cool이 이 판정을 믿기 때문에, 갈 수 없는데 `true`면 상태가 멈춘다. 더 갈 수 없는 모양은 값만 남은 경우, `TRAP`, `val* BR l instr*`, `val* RETURN instr*`, `REF.EXN_ADDR a THROW_REF` 등이다. 지금 spec에서는 `Step_pure/trap-instrs`와 `Step_read/throw_ref-instrs`의 premise `val* =/= eps \/ instr* =/= eps`가 focus에서 빠져 있어 `TRAP` 하나만 남아도 `true`가 된다. enabling condition이므로 `hint(identifyFocus "1")`로 focus에 붙인다(1.0/2.0은 `Step_pure/trap-vals`).
- **2-b. 모든 driver가 KCont를 쓴다.** `init`, `exec`, modelcheck runtime, wast runtime. `init-step`이 `Step(C) => C2`(C2는 config)로 남아 있으면 hole 안에 일이 남은 경우 init 단계에서 멈춘다.

## 확인할 것

- 번역기 구현 후: 3.0/2.0/1.0 번역과 Maude 로드, fib 실행 결과, 비결정 입력(memory.grow)의 search 결과와 상태 수를 네 hint 조합 모두 main과 비교한다.
- 2-a의 "더 갈 수 없는 모양" 목록이 1.0/2.0에서도 맞는지, 다른 premise 누락이 없는지 확인한다.
- 1-2(결과 패턴으로 나누기)는 프로토타입으로 실행해 보지 않았다.

프로토타입과 측정 기록: `WasmSuiteTest/spec2maude-results/20261208-kstate-cond/` (DESIGN-identifyfocus.md, README.md의 protoK, protoKR, mainK 절). 프로토타입은 생성된 output.maude를 스크립트로 고친 측정용 복사본이다.
