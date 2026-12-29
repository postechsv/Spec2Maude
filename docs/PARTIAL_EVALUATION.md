# rule의 조건을 자동으로 없애기: 현재 상황과 할 일

대상: Wasm 3.0 번역 결과 (`k_heatcool_proper` 힌트만 사용, `substitution_partition` 힌트 제외)

> **코드 읽는 법**
> - "SpecTec 원본"은 `4.3-execution.instructions.spectec`에서 가져왔다. 번역용 `hint(...)` 줄만 뺐다. `~>`는 "왼쪽이 오른쪽으로 실행된다", `-- if`는 조건, `eps`는 빈 것이다.
> - "실제 rule"은 번역 결과 `output.maude`에서 가져왔다. 옆의 숫자는 줄 번호다. 읽기 쉽게 **변수 이름만** 바꿨다(`C-3` → `C`, `X-4` → `X`).
> - "바꾼 rule"은 조건을 없앤 뒤의 모습이다. `NE-VAL*`의 `NE`는 비어 있지 않다(non-empty)는 뜻이다.
> - 실행 결과는 Maude 3.5.1로 돌린 것이다.

## 0. 요약

- **목표:** 번역된 Maude rule에 붙은 조건을 실행 전에 미리 계산해서 없앤다. 손이 아니라 Maude의 narrowing과 variant로 한다.
- **현황:** rule 377개 중 261개에 조건이 있다. `crl` 261개에 모두 시도했고(다른 heating rule 7개 제외) **44개가 `rl`이 됐다.** 나머지는 조건이 일부만 없어지거나 그대로다.
- **`step-ctxt-instrs-heat`:** `identifyFocus` 조건을 narrowing으로 없앴다. rule 404개가 됐고 그중 316개가 `rl`이다.
- **속도:** `fib(20)` 실행이 4.3초에서 2.4초가 됐다. 거의 전부 `step-ctxt-instrs-heat`에서 나왔다. 나머지 `crl`을 `rl`로 바꾼 것은 도움이 되지 않았다.
- **다음 할 일:** 자동 unfolding.
- **교수님께 여쭐 것:** 값 검사 `typecheck(VAL, val)`을 남겨도 되는지, variant용 식을 번역기가 따로 만들어도 되는지.

---

## 1. 배경

### 1.1 Wasm은 스택으로 계산한다

값을 차례로 쌓아 두고, 명령어가 바로 앞의 값을 꺼내 쓴다.

```
7  1  MEMORY.GROW  NOP
```

값 `7`과 `1`이 쌓여 있고, `MEMORY.GROW`가 바로 앞의 `1`을 쓴다. 그다음 `NOP`이 실행된다.

### 1.2 rule과 조건

rule은 "왼쪽 모양이면 오른쪽으로 바꿔라"라는 뜻이다.

```maude
rl Step-pure(NOP) => nil .
crl Step-pure(CONST(I32, # C) BR-IF(L)) => BR(L)
  if C =/= 0 .
```

첫째는 조건 없는 rule이다. `NOP`은 아무 일도 안 하는 명령어라 지운다(`nil`은 빈 것).
둘째는 조건 있는 rule이다. "숫자 다음에 `BR-IF`가 있고 **그 숫자가 0이 아니면** 점프한다"는 뜻이다. `CONST(I32, # C)`은 32비트 정수라는 값이다.

`crl`은 두 단계로 실행된다.

1. 지금 상태가 왼쪽 모양과 맞는지 본다.
2. 맞으면 조건을 계산한다. 거짓이면 이 계산은 헛수고다.

### 1.3 왜 없애려고 하나

2번의 계산은 실행할 때마다 반복된다. 답이 미리 정해진 조건이라면 실행 전에 한 번만 계산해 두면 된다. 이렇게 미리 계산해 두는 것을 **partial evaluation(PE)** 이라고 한다.

미팅에서 교수님이 정하신 방향은 다음과 같다.

| 내용 | 녹취록 |
|---|---|
| rewrite 조건은 narrowing, equation 조건은 variant로 없앤다 | 00:34:07~00:34:30 |
| 빠지는 경우가 없을 때만 적용하고, 아니면 하지 않는다 | 00:33:46~00:33:53 |
| 먼저 어떤 한계가 있는지 파악한다. `typecheck`가 까다로울 것이다 | 01:27:16~01:27:33 |

---

## 2. 조건을 없애는 방법

### 2.1 조건을 왼쪽 모양으로 바꾼다

실제 rule 하나로 보자. `BR_IF`는 앞의 숫자가 0이 아니면 점프하는 명령어다.

**SpecTec 원본**

```
rule Step_pure/br_if-true:
  (CONST I32 c) (BR_IF l)  ~>  (BR l)
  -- if c =/= 0
```

번역하면 이렇게 된다.

```maude
crl Step-pure(CONST(I32, # C) BR-IF(L)) => BR(L)
  if C =/= 0 .
```

Maude에서 자연수는 `0`이거나 `s(N)`이다. `s(N)`은 "`N` 다음 수"다. `7`은 `s(6)`을 짧게 쓴 표기다. 그러므로 0이 아닌 수는 모두 `s(N)` 모양이고, 조건 대신 이 모양을 왼쪽에 쓸 수 있다.

```maude
rl Step-pure(CONST(I32, # s(N)) BR-IF(L)) => BR(L) .
```

- `7`이 들어오면 `s(N)`과 맞는다(`N`은 6). 실행 중인 숫자를 바꿀 필요는 없다.
- `0`이 들어오면 모양부터 맞지 않는다. 조건을 계산할 필요가 없다.

경우가 여러 개면 rule도 그만큼 만든다. 따라서 조건을 없애려면 **참이 되는 경우가 유한해야 한다.**

### 2.2 도구 두 가지

| 도구 | 답해 주는 질문 | 쓰는 조건 |
|---|---|---|
| **variant** | 변수에 무엇을 넣으면 이 식이 참이 되나? | `typecheck(...)`, `C =/= 0` 등 |
| **narrowing** | 변수에 무엇을 넣으면 이 rule을 쓸 수 있나? | `identifyFocus(...) => ...` |

둘 다 "변수에 넣을 값의 목록"을 준다. 이 값 하나하나를 **substitution**이라 하고 θ, σ로 적는다.

variant가 유한하게 끝나는 성질이 **FVP(finite variant property)** 다. 14.2절 예제에서 `X * Y`는 7개로 끝나고 `X + s(0)`은 끝없이 나왔는데, 그 차이가 여기서 "없앨 수 있다"와 "없앨 수 없다"를 가른다.

### 2.3 언제 쓸 수 있나

variant로 조건을 없애려면 세 가지가 필요하다.

1. **variant용 식이 있다.** 조건에 쓰인 함수의 식이 `[variant]`여야 한다. 조건 있는 식(`ceq`), `owise`, `=/=` 같은 내장 연산은 쓸 수 없다. 식이 없으면 Maude는 경고 없이 틀린 답을 낸다(7장).
2. **답이 유한하다.** Maude가 `No more unifiers.`를 출력하면 유한하다는 것이 확인된 것이다.
3. **답을 넣을 변수가 rule 왼쪽에 있다.** `VAL ? := spectec-local(Z, X)`의 `VAL`처럼 조건 안에서 정해지는 변수는 왼쪽에 없다.

반대로 **답이 계속 나온다는 것만으로는 무한하다는 증명이 아니다.** 오래 걸리는 것일 수도 있기 때문이다. 무한하다는 것은 따로 이유를 대야 한다. E와 F에 그 이유를 적었다.

narrowing은 `=>` 조건에 쓴다. rule을 한 번 적용하는 답만 구하므로, 적용할 rule이 조건 없는 `rl`이어야 한다.

---

## 3. 조건의 유형

`crl` 261개에 들어 있는 조건은 모두 700개다. heating과 `=>` 조건 20개를 뺀 680개를 8가지로 나눴다. 한 rule에 여러 유형이 있을 수 있으므로 rule 수는 겹친다.

| | 조건이 묻는 것 | 조건 수 | rule 수 | Maude에 물은 결과 | 없앨 수 있나 |
|---|---|---|---|---|---|
| A | 정해진 종류 중 하나인가? | 95 | 75 | 답 2개 또는 4개에서 끝남 | O |
| B | 0인가? | 30 | 30 | 답 1개에서 끝남 | O |
| C | 비었나? null인가? 등 | 30 | 30 | 답 1~9개에서 끝남 | O |
| D | (묻지 않음. 이름만 붙임) | 49 | 29 | variant를 쓰지 않음 (타입만 확인) | O |
| E | 올바른 값인가? | 83 | 77 | 답이 계속 나옴 | X |
| F | 크기나 범위가 맞나? | 130 | 68 | 대표 조건에서 답이 계속 나옴 | X |
| G | 지금 상태가 어떤가? | 89 | 77 | 판단 못 함 (variant용 식이 없음) | X |
| H | 결과가 있나? | 174 | 99 | 판단 못 함 (variant용 식이 없음) | X |

**직접 돌려 보기:** 터미널에서 `try/` 폴더로 가서 파일 하나를 돌리면 된다. 1초 안에 끝난다.

```bash
cd ~/Dev/projects/WasmSuiteTest/spec2maude-results/20261222-pe-conditions/try
maude a.maude
```

| 파일 | 묻는 것 |
|---|---|
| `a.maude`, `b.maude`, `trap.maude` | A, B, C: 답이 유한하게 끝남 |
| `trap-rule.maude` | C: 바뀐 rule 2개를 자동으로 출력 |
| `e.maude`, `f.maude` | E, F: 답이 끝없이 나와서 앞의 20개만 |
| `g.maude`, `h.maude`, `asis.maude` | G, H, 그리고 번역된 `typecheck`를 그대로 쓴 경우: `No unifiers.`라는 **틀린 답**이 나옴 |

아래에서 유형마다 **명령어 → SpecTec 원본 → 실제 rule → 조건의 뜻 → 바꾼 rule(또는 못 없애는 이유) → 실행 결과** 순서로 설명한다. 실행 기록은 `try/a.log`(A)와 `examples/ex.log`(나머지)다. 예시에 나오는 상태 `z`에는 참조 2개가 든 테이블 0번, 값이 5인 지역 변수 0번, 값이 없는 지역 변수 1번이 있다.

**조건은 어디서 왔나?** 원본과 비교하면 두 가지다.

- **원본에 있는 조건:** `-- if`로 적힌 것이다. B, C, D, F, G, H의 예시가 그렇다.
- **번역하면서 생긴 조건:** 원본에서는 변수 이름이 타입을 정한다. 예를 들어 `at`은 주소 타입만, `val`은 올바른 값만 뜻한다. Maude 변수는 더 넓은 것을 받으므로, 이 제한을 `typecheck` 조건으로 적는다. A와 E가 그렇다. 결과 식에 붙는 `RESULT := ...`도 번역기가 넣은 것이다.

### A. 정해진 종류 중 하나인가? — 없앨 수 있음

이 유형의 조건 **하나만** 가진 rule은 모두 `identifyFocus` rule이라 길다. 그래서 조건 모양이 같고 훨씬 짧은 함수 `lunpack`으로 설명한다. rule 예시는 5.3절에 있다.

**함수:** `lunpack`은 작은 정수 타입(`I8`, `I16`)을 계산할 때 쓰는 타입 `I32`로 바꾼다.

**SpecTec 원본**

```
syntax packtype = I8 | I16

def $lunpack(packtype) = I32
```

**실제 식** (3001)

```maude
ceq lunpack(PACKTYPE) = I32
  if typecheck(PACKTYPE, packtype) .
```

**조건의 뜻:** "`PACKTYPE`이 `I8`이나 `I16`인가?"다.

**Maude에 묻기** (`try/a.maude`)

```
variant unify in TRY : tc(P, packtype) =? true .

Unifier 1   P --> I8
Unifier 2   P --> I16
No more unifiers.
```

**바꾼 식:** `PACKTYPE` 자리에 두 답을 넣는다. 조건이 없어진다.

```maude
eq lunpack(I8) = I32 .
eq lunpack(I16) = I32 .
```

rule에는 주소 타입(`addrtype`, 2개: `I32`, `I64`), 숫자 타입(`numtype`, 4개), 압축 타입(`packtype`, 2개) 검사가 나온다. 방법은 같다.

### B. 0인가? — 없앨 수 있음

**명령어:** `BR_IF`는 앞의 숫자가 0이 아니면 점프하고, 0이면 그냥 지나간다.

**SpecTec 원본**

```
rule Step_pure/br_if-true:
  (CONST I32 c) (BR_IF l)  ~>  (BR l)
  -- if c =/= 0

rule Step_pure/br_if-false:
  (CONST I32 c) (BR_IF l)  ~>  eps
  -- if c = 0
```

**실제 rule** (6529, 6532)

```maude
crl Step-pure(CONST(I32, # C) BR-IF(L)) => BR(L)
  if C =/= 0 .

crl Step-pure(CONST(I32, # C) BR-IF(L)) => nil
  if C == 0 .
```

**PE를 적용한 rule**

```maude
rl Step-pure(CONST(I32, # s(N)) BR-IF(L)) => BR(L) .
rl Step-pure(CONST(I32, # 0) BR-IF(L)) => nil .
```

**Maude에 묻기** (`try/b.maude`): 답은 `C --> s N` 하나고, `No more unifiers.`로 끝난다.

**실행 결과**

| 입력 | 실제 rule | 바꾼 rule |
|---|---|---|
| `CONST(I32, # 7) BR-IF(3)` | `BR(3)` | `BR(3)` |
| `CONST(I32, # 0) BR-IF(3)` | `nil` | `nil` |

### C. 비었나? null인가? — 없앨 수 있음

**명령어:** `TRAP`은 실행이 중단됐다는 표시다. 앞뒤에 남은 것을 모두 버린다.

**SpecTec 원본**

```
rule Step_pure/trap-instrs:
  val* TRAP instr*  ~>  TRAP
  -- if val* =/= eps \/ instr* =/= eps
```

**실제 rule** (6574)

```maude
crl Step-pure(VAL* (TRAP INSTR*)) => TRAP
  if _or_(VAL* =/= nil, INSTR* =/= nil) .
```

**바꾼 rule**

```maude
rl Step-pure(NE-VAL* (TRAP INSTR*)) => TRAP .    --- 앞에 있음 (뒤는 상관없음)
rl Step-pure(TRAP NE-INSTR*) => TRAP .           --- 앞은 비었고 뒤에 있음
```

**Maude에 묻기** (`try/trap.maude`)

```
Unifier 1   VAL* --> NE-VAL*     INSTR* --> INSTR*
Unifier 2   VAL* --> nil         INSTR* --> NE-INSTR*
No more unifiers.
```

`try/trap-rule.maude`는 rule까지 자동으로 만든다. 거기서는 "뒤에 있음"을 먼저 나눠서 `VAL* TRAP NE-INSTR*`와 `NE-VAL* TRAP`으로 나온다. 나누는 순서만 다르고 뜻은 같다.

**실행 결과**

| 입력 | 실제 rule | 바꾼 rule |
|---|---|---|
| `CONST(I32, # 7) TRAP` | `TRAP` | `TRAP` |
| `TRAP NOP` | `TRAP` | `TRAP` |
| `TRAP` | 실행 안 됨 | 실행 안 됨 |

이 유형에는 `size(SX?) <= 1`(2가지), `VAL == (REF.NULL-ADDR)`(1가지), `lunpack(LNN) = INPUT-FIELD`(6가지)도 있다. `VAL =/= (REF.NULL-ADDR)`는 9가지라 rule이 크게 늘어나므로, 없앨 수는 있지만 남기는 편을 제안한다(5개 rule).

### D. 이름만 붙임 — 없앨 수 있음

**명령어:** `TESTOP`은 숫자를 검사해 1이나 0을 낸다. 

**SpecTec 원본**

```
rule Step_pure/testop:
  (CONST nt c_1) (TESTOP nt testop)  ~>  (CONST I32 c)
  -- if c = $testop_(nt, testop, c_1)
```

**실제 rule** (6649)

```maude
crl Step-pure(CONST(NT, C_1) TESTOP(NT, OP)) => CONST(I32, # C)
  if C := spectec-testop-(NT, OP, C_1) .
```

**조건의 뜻:** 계산 결과를 `C`이라고 부르겠다는 뜻이다. 결과의 타입이 항상 맞아서 실패하지 않는다. 즉 검사가 아니다.

**바꾼 rule:** `C` 자리에 식을 바로 쓴다. 

```maude
rl Step-pure(CONST(NT, C_1) TESTOP(NT, OP))
   => CONST(I32, # spectec-testop-(NT, OP, C_1)) .
```

**실행 결과**

| 입력 | 실제 rule | 바꾼 rule |
|---|---|---|
| `CONST(I32, # 0) TESTOP(I32, EQZ)` | `CONST(I32, # 1)` | `CONST(I32, # 1)` |
| `CONST(I32, # 7) TESTOP(I32, EQZ)` | `CONST(I32, # 0)` | `CONST(I32, # 0)` |

`:=`를 쓰더라도 **실패할 수 있으면** D가 아니라 H다.

### E. 올바른 값인가? — 없앨 수 없음 (경우가 무한함)

**명령어:** `DROP`은 값 하나를 버린다.

**SpecTec 원본**

```
rule Step_pure/drop:
  val DROP  ~>  eps
```

원본에는 조건이 없다. 이름 `val`이 이미 "올바른 값"이라는 뜻이라서, 번역하면 그것이 조건으로 나온다.

**실제 rule** (6495)

```maude
crl Step-pure(VAL DROP) => nil
  if typecheck(VAL, val) .
```

**조건의 뜻:** "`VAL`이 올바른 값인가?"다.

| 입력 | 결과 |
|---|---|
| `CONST(I32, # 7) DROP` | `nil` |
| `REF.EXTERN(REF.FUNC-ADDR(3)) DROP` | `nil` |
| `CONST(F32, # 1) DROP` | 실행 안 됨 (`F32`의 값으로 올바르지 않은 표현) |

셋째 줄처럼 걸러 내는 값이 있으므로 그냥 지울 수 없다.

**왜 못 없애나:** A와 같은 타입 검사지만 값의 종류가 유한하지 않다. 값은 숫자, 벡터, 참조 세 가지다. **참조(ref)** 는 함수나 배열 등을 가리키는 값인데, 그중 하나가 SpecTec에 이렇게 정의돼 있다.

```
syntax ref = ... | REF.EXTERN ref
```

`REF.EXTERN`은 Wasm 안의 참조를 JavaScript 같은 바깥 세계에 넘기려고 한 겹 포장한 값이다. `ref` 안에 또 `ref`가 들어가므로, 번역된 정의도 자기 자신을 다시 부른다(4025).

```maude
ceq typecheck(REF.EXTERN(VALUE), ref) = true
  if typecheck(VALUE, ref) .
```

그래서 variant로 물으면 답이 끝없이 나온다(`try/e.maude`).

```
REF.NULL-ADDR
REF.EXTERN(REF.NULL-ADDR)
REF.EXTERN(REF.EXTERN(REF.NULL-ADDR))
...
```

**정말 무한한가:** 그렇다. `REF.EXTERN(V)`처럼 안쪽을 변수로 두면 `V`에 올바르지 않은 값도 들어간다. 그러므로 답 하나는 정해진 겹 수만 다룰 수 있다. 겹 수에는 제한이 없으니 유한한 개수로는 모두 적을 수 없다.

교수님이 `typecheck`는 재귀라서 안 될 가능성이 높다고 하신 것(00:57:29)이 이 경우다. 이 유형 때문에만 막힌다고 본 rule이 47개였는데, 그중 5개는 풀렸다. `VAL == (REF.NULL-ADDR)`이 함께 있는 rule이다. `VAL`에 `REF.NULL-ADDR`을 넣으면 `typecheck(REF.NULL-ADDR, val)`이 바로 `true`가 된다. **남은 42개는 E가 해결되면 `rl`이 된다.**

### F. 크기나 범위가 맞나? — 없앨 수 없음 (대부분 경우가 무한함)

**명령어:** `BR_TABLE`은 `switch`문과 같다. label list `L*`의 `I`번째 label로 점프하고, 범위를 벗어나면 default label `L'`로 점프한다.

**SpecTec 원본**

```
rule Step_pure/br_table-lt:
  (CONST I32 i) (BR_TABLE l* l')  ~>  (BR l*[i])
  -- if i < |l*|

rule Step_pure/br_table-ge:
  (CONST I32 i) (BR_TABLE l* l')  ~>  (BR l')
  -- if i >= |l*|
```

`|l*|`는 list의 길이, `l*[i]`는 list의 `i`번째다.

**실제 rule** (6535, 6539)

```maude
crl Step-pure(CONST(I32, # I) BR-TABLE(L*, L')) => RESULT
  if I < size(L*)
    /\ RESULT := BR(#rat(L* [ I ])) .

crl Step-pure(CONST(I32, # I) BR-TABLE(L*, L')) => BR(L')
  if I >= size(L*) .
```

첫째 rule의 `RESULT := ...`는 유형 H다.

**실행 결과** (label list가 `4, 6`이고 default label이 `9`일 때)

| 입력 | 결과 |
|---|---|
| `CONST(I32, # 1) BR-TABLE((# 4) (# 6), 9)` | `BR(6)` (0부터 세어 1번째) |
| `CONST(I32, # 5) BR-TABLE((# 4) (# 6), 9)` | `BR(9)` (범위를 벗어나 default label) |

**왜 못 없애나:** list 길이가 정해져 있지 않아서 `I >= size(L*)`가 참인 경우를 다 적을 수 없다.

```
list 길이가 0: I는 0 이상
list 길이가 1: I는 1 이상
list 길이가 2: I는 2 이상
...
```

Maude에 물어도 이 순서로 답이 계속 나온다(`try/f.maude`). 답 하나에서 `I`는 "어떤 수 이상"까지만 말할 수 있으므로 list 길이도 정해져야 한다. 길이에는 제한이 없으니 답은 무한하다.

**F를 하나씩 다시 본 결과:** 답이 유한한 것도 있다. 하지만 그것을 풀어도 **새로 `rl`이 되는 rule은 없다.** 그 rule들에는 못 없애는 조건이 함께 있기 때문이다.

| 조건 | 답 | 그 rule에 남는 다른 조건 |
|---|---|---|
| `L > 0` | `L = s(N)` 하나 | `L - 1`이 32비트 범위인지 |
| `(lsize(F32) * M) == 128` 같은 벡터 크기 | `M = 4`처럼 유한 | 결과가 있는지(H) |
| `size(VAL*) = N` | list 길이마다 하나라 무한 | |
| `spectec-binop-(...) == nil` 같은 연산 결과 | 숫자를 계산해야 앎 | |

### G. 지금 상태가 어떤가? — 없앨 수 없음 (실행해야 앎)

**명령어:** `TABLE.GET X`는 X번 테이블에서 `I`번째 칸을 읽는다. 범위를 벗어나면 중단(`TRAP`)한다.

**SpecTec 원본**

```
rule Step_read/table.get-oob:
  z; (CONST at i) (TABLE.GET x)  ~>  TRAP
  -- if i >= |$table(z, x).REFS|

rule Step_read/table.get-val:
  z; (CONST at i) (TABLE.GET x)  ~>  $table(z,x).REFS[i]
  -- if i < |$table(z, x).REFS|
```

`$table(z, x)`는 상태 `z`에서 `x`번 테이블을 꺼내는 함수다. `.REFS`는 그 테이블의 칸들이다.

**실제 rule** (6872, 6876)

```maude
crl Step-read(Z ; (CONST(AT, # I) TABLE.GET(X))) => TRAP
  if typecheck(AT, addrtype)
    /\ I >= map-size(spectec-table(Z, X) . 'REFS) .

crl Step-read(Z ; (CONST(AT, # I) TABLE.GET(X))) => RESULT
  if typecheck(AT, addrtype)
    /\ I < map-size(spectec-table(Z, X) . 'REFS)
    /\ RESULT := map-read(spectec-table(Z, X) . 'REFS, I) .
```

**조건의 뜻:** 첫째 조건은 A이므로 없앨 수 있다. 둘째 조건이 G로, "`I`가 테이블 크기를 벗어났나?"를 묻는다. 마지막 `RESULT := ...`는 그 칸을 읽는 것으로 H다.

**실행 결과** (테이블 0번에 칸이 2개 있고, 0번 칸이 `REF.FUNC-ADDR(3)`일 때)

| 입력 | 결과 |
|---|---|
| `z ; CONST(I32, # 0) TABLE.GET(0)` | `REF.FUNC-ADDR(3)` |
| `z ; CONST(I32, # 9) TABLE.GET(0)` | `TRAP` |

**왜 못 없애나:** `Z`는 메모리와 테이블이 들어 있는 실행 상태다. 미리 계산할 때는 `Z`의 내용을 모르므로 테이블 크기도 알 수 없다.

**Maude에 물으면** (`try/g.maude`) `No unifiers.`가 나온다. 하지만 이것은 "참이 되는 경우가 없다"는 뜻으로 읽으면 안 된다. 위 표처럼 `I = 9`면 참이다. 상태를 읽는 함수에 variant용 식이 없어서 Maude가 더 계산하지 못한 것이다. 그래서 G와 H는 도구의 답이 아니라 조건의 뜻을 보고 판단했다.

### H. 결과가 있나? — 없앨 수 없음 (지우면 틀림)

**명령어:** `LOCAL.GET X`는 X번 지역 변수를 읽는다.

**SpecTec 원본**

```
rule Step_read/local.get:
  z; (LOCAL.GET x)  ~>  val
  -- if $local(z, x) = val
```

**실제 rule** (6866)

```maude
crl Step-read(Z ; LOCAL.GET(X)) => VAL
  if VAL ? := spectec-local(Z, X) .
```

**조건의 뜻:** `VAL ?`는 "값이 들어 있다"는 모양이다. D처럼 `:=`를 쓰지만, 값이 없으면 실패한다.

**실행 결과** (0번 변수에는 5가 있고, 1번 변수에는 값이 없을 때)

| 입력 | 결과 |
|---|---|
| `z ; LOCAL.GET(0)` | `CONST(I32, # 5)` |
| `z ; LOCAL.GET(1)` | 실행 안 됨 |

**왜 못 없애나:** 조건을 지우면 `LOCAL.GET(1)`도 실행되어 **틀린 rule**이 된다.

---

## 4. rule 377개의 분류 결과

아래 두 표는 돌리기 전에 조건의 모양으로 분류한 **예상**이다. 실제 결과는 그 뒤에 있다.

| 가진 조건 | 개수 | 결과 |
|---|---|---|
| 없음 | 116 | 그대로 `rl` |
| A~D만 | 39 | `crl` → `rl` |
| A~D와 E~H가 섞임 | 104 | A~D만 지우고 `crl`로 남음 |
| E~H만 | 104 | 그대로 `crl` |
| `step-ctxt-instrs-heat` | 1 | 5장의 방법으로 처리 |
| 다른 heating rule | 7 | 마지막 unfolding에서 처리 |
| 그 밖의 `=>` 조건 | 6 | 보류 (모듈 초기화 4, 벡터 연산 2) |

rule의 종류별로 보면 다음과 같다.

| 종류 | 전체 | 조건 없음 | 모두 없앰 | 일부만 | 못 없앰 | 따로 |
|---|---|---|---|---|---|---|
| `Step-pure` | 78 | 15 | 8 | 19 | 34 | 2 |
| `Step-read` | 103 | 13 | 3 | 53 | 34 | 0 |
| `Step` | 36 | 1 | 0 | 20 | 9 | 6 |
| `identifyFocus` | 148 | 81 | 28 | 12 | 27 | 0 |
| 그 외 | 12 | 6 | 0 | 0 | 0 | 6 |
| 합계 | 377 | 116 | 39 | 104 | 104 | 14 |

**실제로 돌린 결과 (12-29)**

| 대상 | `crl` | 조건이 모두 없어짐 |
|---|---|---|
| `identifyFocus` | 67 | 28 |
| `Step-pure`, `Step-read`, `Step` 등 | 186 | 16 |
| `step-ctxt-instrs-heat` | 1 | rule 404개로 나뉘고 그중 316개 |
| 다른 heating rule | 7 | 아직 안 함 |

없어진 것은 28 + 16 = **44개**다. 예상한 39개보다 많은 5개는 E에서 설명한 `REF.NULL-ADDR` rule이다.

---

## 5. `step-ctxt-instrs-heat` 처리

### 5.1 이 rule이 하는 일

지금 실행할 부분만 꺼내고 나머지는 옆에 치워 둔다.

```
상태:        7  1  MEMORY.GROW  NOP
실행할 것:      1  MEMORY.GROW
치워 둔 것:  7                  NOP
```

SpecTec 원본은 이렇다. `val*`와 `instr_1*`가 치워 두는 부분이다.

```
rule Step/ctxt-instrs:
  z; val* instr* instr_1*  ~>  z'; val* instr'* instr_1*
  -- Step: z; instr* ~> z'; instr'*
  -- if (val* =/= eps \/ instr_1* =/= eps)
```

번역하면 조건이 2개인 rule이 된다.

**실제 rule** (8323)

```maude
crl [step-ctxt-instrs-heat] : Step(Z ; (VALS (PINSTR INSTRS))) => Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
  if identifyFocus(Z, VALS, PINSTR, INSTRS) => { VAL* | (Z ; INSTR*) | INSTR_1* }
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .
```

- **조건 1:** 어디를 꺼낼지 찾는다. 결과는 { 앞에 치울 것 | 실행할 것 | 뒤에 치울 것 }이다.
- **조건 2:** 치울 것이 하나는 있어야 한다. 없으면 꺼낼 필요가 없다.
- `hole-Step-ctxt-instrs(...)`은 치워 둔 것을 기억하는 자리다.

조건 1을 없애는 것은 `identifyFocus`의 rule을 이 자리에 미리 펼쳐 넣는 일이다. 그래서 **`identifyFocus`를 unfolding하는 것**과 같다. heating rule 자체가 없어지는 것은 아니다. 꺼내는 단계는 남는다. 그 단계까지 없애는 것이 6장 4번의 unfolding이다.

### 5.2 왜 narrowing이 먼저인가

조건 2의 `VAL*`와 `INSTR_1*`는 rule 왼쪽에 없다. 조건 1이 끝나야 정해진다. 조건 2를 먼저 나누면 그 답을 왼쪽에 넣을 곳이 없다.

### 5.3 `MEMORY.GROW`로 따라가기

조건 1의 `identifyFocus`는 명령어마다 rule이 있다. `MEMORY.GROW`는 바로 앞의 숫자만큼 메모리를 늘리는 명령어다. SpecTec 원본은 이렇다.

```
rule Step/memory.grow-succeed:
  z; (CONST at n) (MEMORY.GROW x)  ~>  $with_meminst(z, x, mi); (CONST at $(|$mem(z, x).BYTES| / $($(64 * $Ki))))
  -- if mi = $growmem($mem(z, x), n)
```

왼쪽의 `(CONST at n) (MEMORY.GROW x)`를 찾는 rule이 다음 것이다. `at`은 주소 타입(`I32`, `I64`)을 뜻하므로 A 유형의 조건이 붙는다.

**실제 rule** (8261)

```maude
crl [focus-memory-grow-succeed] : identifyFocus(Z, VAL* CONST(AT, # N), MEMORY.GROW(X), INSTR_1*) => { VAL* | (Z ; (CONST(AT, # N) MEMORY.GROW(X))) | INSTR_1* }
  if typecheck(AT, addrtype) .
```

**1단계. 조건 1에 narrowing을 한다.** 변수가 무엇이어야 이 rule을 쓸 수 있는지 묻는다. 답(θ)은 하나다.

```
VALS   = VAL* CONST(AT, # N)
PINSTR = MEMORY.GROW(X)
INSTRS = INSTR_1*
```

**2단계. θ를 rule 전체에 넣는다.** 조건 1이 없어지고, 왼쪽에 `VAL*`와 `INSTR_1*`가 생긴다. `typecheck`는 위의 `identifyFocus` rule에 있던 조건이 따라온 것이다.

```maude
crl Step(Z ; (VAL* CONST(AT, # N) (MEMORY.GROW(X) INSTR_1*)))
 => Step(Z ; (CONST(AT, # N) MEMORY.GROW(X))) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
  if typecheck(AT, addrtype)                          --- A: I32, I64
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .         --- C: 앞에 있음, 앞은 없고 뒤에 있음
```

**3단계. 남은 조건에 variant를 한다.** A가 2가지, C가 2가지라 모두 4가지(σ)다.

**결과: 조건 없는 rule 4개**

```maude
rl Step(Z ; (NE-VAL* CONST(I32, # N) (MEMORY.GROW(X) INSTR_1*)))
 => Step(Z ; (CONST(I32, # N) MEMORY.GROW(X))) ~> hole-Step-ctxt-instrs(NE-VAL*, INSTR_1*) .
rl Step(Z ; (NE-VAL* CONST(I64, # N) (MEMORY.GROW(X) INSTR_1*)))
 => Step(Z ; (CONST(I64, # N) MEMORY.GROW(X))) ~> hole-Step-ctxt-instrs(NE-VAL*, INSTR_1*) .
rl Step(Z ; (CONST(I32, # N) (MEMORY.GROW(X) NE-INSTR_1*)))
 => Step(Z ; (CONST(I32, # N) MEMORY.GROW(X))) ~> hole-Step-ctxt-instrs(nil, NE-INSTR_1*) .
rl Step(Z ; (CONST(I64, # N) (MEMORY.GROW(X) NE-INSTR_1*)))
 => Step(Z ; (CONST(I64, # N) MEMORY.GROW(X))) ~> hole-Step-ctxt-instrs(nil, NE-INSTR_1*) .
```

이 과정은 Maude 메타레벨에서 자동으로 돌렸다. 위의 rule은 출력에서 변수 이름만 읽기 쉽게 바꾼 것이다.

**실행 결과** (`7`, `1`은 `CONST(I32, # 7)`, `CONST(I32, # 1)`을 줄인 것)

| 입력 | 꺼낸 것 | 치워 둔 것 (앞, 뒤) | 실제 rule과 바꾼 rule |
|---|---|---|---|
| `7 1 MEMORY.GROW(0) NOP` | `1 MEMORY.GROW(0)` | `7`, `NOP` | 같음 |
| `1 MEMORY.GROW(0) NOP` | `1 MEMORY.GROW(0)` | `nil`, `NOP` | 같음 |
| `1 MEMORY.GROW(0)` | 실행 안 됨 (치울 것이 없음) | | 같음 |
| `7 CONST(F32, # 1) MEMORY.GROW(0) NOP` | 실행 안 됨 (`F32`는 주소 타입이 아님) | | 같음 |

이와 별도로 입력 27개를 비교했고 모두 같았다(16개는 결과 1개, 11개는 결과 없음).

### 5.4 힌트를 쓰는 방법과의 차이

`substitution_partition` 힌트를 붙이면 번역기가 rule을 3개로 나눈다(`heat-1`, `heat-2`, `heat-3`).

| | 힌트 | narrowing + variant |
|---|---|---|
| rule 수 | 3개 | 명령어마다 생김 |
| `identifyFocus` 조건 | 남음 | 없어짐 |
| 앞뒤가 모두 빈 경우 (`heat-3`) | rule이 있고 항상 실패함 | rule이 생기지 않음 |

교수님은 variant를 쓰면 항상 거짓인 경우가 자동으로 빠진다고 하셨다(00:36:12~00:36:35). 위 결과가 그렇다.

### 5.5 전체로 넓히면

`identifyFocus` rule은 148개다. narrowing은 조건 없는 rule에만 쓸 수 있는데 67개에 조건이 있다. 그래서 A~D는 variant로 풀고, 못 푸는 조건은 결과 rule에 옮겨 적는다.

실제로 148개에 모두 돌려 rule 404개를 얻었다(12-29). 316개는 `rl`이고, 88개에는 `typecheck(VAL, val)` 같은 조건이 남는다. 앞에 치울 것과 뒤에 치울 것이 있는 경우를 나누기 때문에 focus rule 수보다 많다.

**404개를 그대로 쓰면 느려진다.** Maude가 매번 404개를 차례로 맞춰 보기 때문이다. instruction별로 rule을 묶어 해당하는 것만 보게 하니 빨라졌다. 이 묶기는 narrowing이나 variant가 아니라 따로 추가한 것이다.

| `fib(20)` | 실행(`rew`) | 전체 탐색(`search`) |
|---|---|---|
| 원래 | 4.3초 | 5.5초 |
| 404개 그대로 | 약 8초 | 안 잼 |
| 404개 + instruction별로 묶기 | **2.4초** | **3.4초** |
| 위 + 나머지 `crl` 186개도 PE | 2.6초 | 3.8초 |

---

## 6. 할 일

| 순서 | 할 일 | 상태 |
|---|---|---|
| 1 | 조건 분류 | 완료 |
| 2 | `step-ctxt-instrs-heat` 처리 | 완료 (실험용 복사본에서) |
| 3 | 나머지 `crl`에서 A~D 없애기 | 완료 (실험용 복사본에서). F도 다시 봤고 더 늘지 않음 |
| 4 | 자동 unfolding | 시작 전. **다음 할 일** |

4번 unfolding은 여러 rule을 거쳐 가던 실행을 rule 하나로 합치는 일이다. 지금은 `Step`이 `Step-pure`를 부르고, `Step-pure`가 실제 rule을 실행한다. 이것도 narrowing으로 한다(01:21:39~01:22:26).

---

## 7. 확인된 것과 아닌 것

| 구분 | 내용 |
|---|---|
| **돌려서 확인** | A, B, C의 대표 조건이 유한하게 끝남. E와 F의 대표 조건에서 답이 계속 나옴(`try/`). 3장의 예시 입력에서 실제 rule과 바꾼 rule의 결과가 같음. heating rule 404개는 입력 5,845개에서, 나머지 `crl` 186개는 공식 테스트 249개에서 원래와 결과가 같음. 이때 바뀐 rule 105개 중 102개가 실제로 쓰임 |
| **이유를 적음** | E와 F가 무한하다는 것. 정식 증명은 아님 |
| **뜻을 보고 판단** | G, H를 없앨 수 없다는 것 |
| **손으로 쓴 것** | variant용 식, 3장 B~D의 "바꾼 rule"과 A의 "바꾼 식" |
| **아직 없음** | 번역기에 넣기, 올바르다는 증명, `fib` 말고 다른 프로그램의 속도, unfolding |

**주의할 점:** 번역기가 만든 식은 variant에 그대로 쓸 수 없다. `typecheck`에는 "나머지는 모두 거짓"이라는 식이 있다.

```maude
eq typecheck(VALUE, TYPE) = false [owise] .
```

variant는 `owise`를 지원하지 않는다. 그대로 돌리면 경고 없이 "참이 되는 경우가 없다"는 틀린 답이 나온다. Maude에 원래 있는 `=/=`와 `or`를 그대로 쓰면 반대로 "아무 값이나 넣어도 참"이라는 틀린 답이 나온다(`try/builtin.maude`). 그래서 지금은 같은 뜻의 식을 손으로 다시 써서 돌렸고(`addrtype`, `numtype`, `packtype`의 식은 번역 결과에서 자동으로 읽는다), 두 식이 같다는 증명은 없다. `try/asis.maude`로 이 틀린 답을 직접 볼 수 있다.

---

## 8. 교수님께 말씀드릴 것

**질문 1. 값 검사를 남겨도 되는가**

> `typecheck(VAL, val)`은 값의 정의가 재귀적이라 variant가 끝나지 않습니다. 이것 때문에만 막힌 rule이 42개입니다. 이 조건은 결과 rule에 남겨도 될까요, 아니면 없앨 방법을 찾아야 할까요?

우선 남기고 진행하는 것을 제안한다. 교수님이 말씀하신 proof obligation 기법(00:58:05)은 나중에 하라고 하셨다.

**질문 2. variant용 식을 따로 만들어도 되는가**

> `owise`나 `=/=`가 있는 식은 variant에 쓸 수 없습니다. 번역기가 같은 뜻의 variant용 식을 따로 만들게 해도 될까요?

손으로 쓴 식이 남아 있으면 "자동"이라고 할 수 없으므로, 번역기가 만들게 하는 것을 제안한다.

**보고. 큰 피보나치 결과**

`fib(30)`은 우리 도구가 554초, SpecTec 인터프리터가 301초로 우리가 더 느리다. 이 측정은 memo를 켠 baseline으로 한 것이고, 이번 작업은 들어 있지 않다.

---

## 부록. 용어

| 용어 | 뜻 |
|---|---|
| `rl` / `crl` | 조건 없는 rule / 조건 있는 rule |
| LHS | rule의 왼쪽 |
| substitution (θ, σ) | 변수에 무엇을 넣을지 적은 것 |
| variant | 변수에 무엇을 넣으면 식이 어떤 결과가 되는지 모두 찾는 기능 |
| narrowing | 변수에 무엇을 넣으면 rule을 쓸 수 있는지 모두 찾는 기능 |
| FVP | variant가 유한하게 끝나는 성질 |
| heating | 실행할 부분만 꺼내고 나머지를 치워 두는 것 |
| 메타레벨 | Maude 프로그램이 다른 Maude 코드를 다루는 기능 |

## 부록. 근거 파일

`~/Dev/projects/WasmSuiteTest/spec2maude-results/20261222-pe-conditions/` 폴더 기준이다. 본문의 `try/`, `examples/`도 이 폴더에 있다.

- `plan/RULE_PLAN.md`: 조건 있는 rule 261개의 조건별 처리
- `plan/classified.json`: 3장과 4장 개수의 원본
- `exp/a-asis.log`: 번역기의 식을 그대로 썼을 때 틀린 답이 나오는 기록
- `exp/b-addrtype.log`, `exp/e-isZero.log`: A와 B가 끝나는 기록
- `exp/j-ref6.log`, `exp/e-leq.log`: E와 F의 답이 계속 나오는 기록
- `try/`: 3장의 조건을 직접 돌려 보는 파일
- `allfocus/README.md`: 5.5절의 404개와 속도
- `allrules/README.md`: 4장의 나머지 186개
- `onerule/`: 5.3절의 변환과 비교 (`show.log`가 실행 결과표)
- `examples/ex.log`: 3장의 실행 결과
- `../20261218-guard-variant/spec/`: SpecTec 원본
- `../20261216-interp-bottleneck/README.md`: `fib(30)` 측정
