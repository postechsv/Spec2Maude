# 지원 범위와 hint 계약

Spec2Maude를 Wasm이 아닌 SpecTec에 쓰려는 사람을 위한 문서다. 번역기 OCaml은 고치지 않고, `.spectec`에 hint를 붙이고 builtin Maude 파일을 넘겨서 쓴다.

이 문서의 내용은 번역기 코드(`translator/*.ml`)와 실제 실행에서 뽑았다. 각 항목 끝의 표시는 확인 수준이다.

- **[실행]** 작은 예제를 번역하고 Maude로 돌려 확인했다 (`test/non-wasm/`, `test/non_wasm.sh`).
- **[코드]** 코드를 읽어 확인했고 실행으로는 확인하지 않았다.

## 1. 번역기가 하는 일

입력 spec에 대해 번역기는 둘 중 하나를 한다.

- 번역한다.
- 위치와 이유를 담은 `Unsupported` 진단을 내고 멈춘다.

예외가 하나 있다. 쓰이지 않는 정의 때문에 전체가 막히지 않도록, 아래 세 경우는 **경고만 내고 넘어간다**. 그 정의를 호출하는 곳이 있으면 그때 `Unsupported`로 멈춘다. **[실행]**

- `maude_compute`/`maude_check` hint가 없는, 실행 relation이 아닌 relation.
- 그런 relation을 premise로 쓰는 함수 (선언만 나오고 본문이 없다). spec 안에서 아무도 부르지 않고 실행 환경만 부르는 함수는 번역이 멈추지 않으므로 주의한다. 예: Wasm 3.0에서 `$instantiate`의 `maude_assume "Module_ok" "Externaddr_ok"`를 빼면 `$instantiate`의 rule이 사라져 실행 시 `instantiate(..)`가 멈춘다. 번역은 멈추지 않고 경고(`definitions not translated ...: $instantiate (파일:줄)`)로 알린다.
- `maude_array`/`maude_map` 필드를 지원되지 않는 위치에서 레코드 패턴으로 꺼내는 함수 (5절).

## 2. 사용 방법

```sh
dune exec bin/spec2maude.exe -- -o OUT/output.maude --builtins BUILTIN.maude... SPEC.spectec...
```

- `OUT/types.maude`와 `OUT/output.maude`가 생긴다.
- `--builtins`에는 `hint(builtin)` 함수의 op 선언 파일(`*-ops.maude`)과 구현 파일을 넘긴다. 번역기는 그 파일의 `op`/`ops` 선언 이름만 읽어서, 생성하는 이름이 겹치지 않게 한다 (겹치면 `spectec-` 접두사를 붙인다). `hint(builtin)` 함수의 op가 그 파일에 없으면 번역 오류다. **[실행]**
- Maude에서는 `translator/backend/spectec-sorts.maude`, `types.maude`, `translator/backend/spectec-semantics.maude`, builtin op 선언 파일, `output.maude`, builtin 구현 파일 순서로 load한다.

## 3. 사용자가 보장해야 하는 가정

번역기는 아래를 검사하지 않는다. 어기면 틀린 번역이 나올 수 있다.

| 가정 | 설명 | 확인 |
|---|---|---|
| 처음 넣는 항은 타입이 맞다 | relation과 함수에 넣는 항은 선언된 타입이어야 한다. 예: `syntax v = C nat -- if nat < 10`일 때 `C(11)`을 직접 넣으면 받아들여진다. 실행 중에는 이런 값이 만들어지지 않는다 (만드는 쪽이 조건을 검사한다). | [실행] |
| 실행은 한 step씩 감싼다 | `hint(k_heatcool)` 규칙은 중간 항 `R(..) ~> hole`을 거친다. 실행·모델체킹은 `crl exec(< C | HS >) => exec(< K | HS >) if Step(C) => K .` (`K : KCont`)처럼 한 step 전체를 조건으로 감싸서, 중간 항이 상태로 남지 않게 해야 한다 (`wasm2maude/*-runtime.maude`가 이렇게 한다). 열린 hole 항(`KOpen`)만 `KCont`이고, cooling이 안 된 `R(..) ~> hole`은 `KCont`가 아니다 (6절). 감싸지 않고 `search`하면 중간 항이 해로 보인다. `split_head`가 있으면 조건은 `Step(Z, VS, H, RS) => K`이다. | [실행] |
| `k_focus_det` | 그 생성자가 값이 아닌 첫 원소일 때 `identifyFocus`의 결과가 많아야 하나다. 아니면 후속 상태 일부가 사라진다. | [실행] |
| `split_head` | 값만 있는 sequence는 실행되지 않는다. 그 relation의 규칙이 직접 어기면 Unsupported로 멈춘다. sequence 전체를 다른 relation에 넘기는 규칙(`unfold_bridge`가 없는 `Step/pure` 등)에서는 넘겨받는 relation이 어겨도, hint가 붙은 sequence context(`unfold_context`, `k_heatcool_proper`)가 없으면 검사되지 않고 그 실행이 사라진다. | [실행] |
| `maude_disjoint` | 그 함수의 clause는 어떤 입력에도 많아야 하나만 적용된다. | [실행] |
| `maude_assume "R"` | 생략한 premise `R`은 받아들이는 모든 입력에서 성립한다. | [코드] |
| `maude_compute` | 그 relation은 입력마다 출력이 많아야 하나다 (함수적). 규칙마다 등식이 되므로, 아니면 등식이 서로 다른 결과를 낸다. | [코드] |

## 4. hint 목록

번역기가 읽는 hint는 아래 23개뿐이다. 다른 hint(`desc`, `show`, `macro` 등)는 무시한다.

### 타입에 붙이는 것

| hint | 위치 | 하는 일 | 확인 |
|---|---|---|---|
| `maude_sort` | `syntax` | 그 타입에 자기 Maude sort를 준다. 없으면 일반 sort `SpectecTerminal`과 `typecheck` 조건으로 표현한다. 이 타입의 `t*`는 typed list sort가 된다. | [코드] |
| `maude_subsort "u"` | `syntax` | 이 sort를 `u`의 subsort로 선언한다. 양쪽 모두 `maude_sort`가 있어야 한다. | [코드] |
| `maude_array` | 레코드 필드 (`x*`) | 그 필드를 크기와 prelude ARRAY로 저장한다. 값이 0인 칸은 저장하지 않는다. `|e.f|`, `e.f[i]`로 읽는다. | [실행] |
| `maude_map` | 레코드 필드 (`x*`) | 그 필드를 크기와 prelude MAP으로 저장한다. | [실행] |
| `k_proper "v"` | `syntax e` (`maude_sort`) | `v`(`e`의 `maude_sort` subsort)를 `e`의 값으로 본다. `e`의 list에 `Proper<E>List`(값이 아닌 첫 원소가 `maude_result`가 아님), `NonProper<E>List`(값만, 또는 그 원소가 `maude_result`), 값이 아닌 원소 하나의 sort `<E>NonValue`가 생긴다. | [코드] |
| `maude_result` | variant case | 값은 아니지만 context 안에서 실행되지 않고 바깥 context가 소비하는 생성자(jump, trap). 위쪽 타입에 `k_proper`가 필요하다. | [코드] |
| `k_focus_det` | variant case (`k_proper` 타입 아래, 값이 아님) | 이 생성자가 값이 아닌 첫 원소인 `identifyFocus` 규칙의 결과가 유일하다고 선언한다. 그 규칙들은 `eq`/`ceq`가 되고, 생성자 sort는 `<C>ProperDet`(`maude_result`면 `<C>ResultDet`), `<E>Det < <E>NonValue`와 `identifyFocus`의 `<E>Det` overload가 생긴다. 유일성은 hint의 가정이며 번역기가 증명하지 않는다. | [코드] |

### 함수에 붙이는 것

| hint | 하는 일 | 확인 |
|---|---|---|
| `builtin` | 선언도 본문도 번역하지 않는다. 사람이 op 선언(`->`/`~>` 포함)을 `translator/builtins/*-ops.maude`(모듈 `SPEC2MAUDE-BUILTIN-OPS`)에, 등식을 같은 이름의 구현 파일에 쓴다. 생성 모듈은 `SPEC2MAUDE-BUILTIN-OPS`를 including한다. `~>` op은 구현 파일에 공식 정의역 중 결과가 있는 입력에만 membership(`mb`/`cmb`)을 둔다. builtin에 `maude_kind`를 붙이면 번역 오류다. | [실행] |
| `maude_kind` | 결과가 없을 수 있는 함수로 선언한다 (부분 함수). | [코드] |
| `maude_rule` | rewrite premise가 있거나 마지막 `x <- xs`에서 반환할 `x`를 선택하는 함수에 붙인다. 후자는 선택을 rule로, clause를 등식으로 번역한다. 뒤 clause는 앞 clause가 안 맞을 때만 적용된다. | [실행] |
| `maude_disjoint` | clause에 "앞 clause가 안 맞을 때"라는 조건을 붙이지 않는다. 3절의 가정이 필요하다. `otherwise` clause가 있으면 거부한다. 그 조건을 만들 수 없는 함수(`$vcvtop__`)에는 필요하고, 만들 수 있는 함수(`$signed_`)에는 중복 조건을 없앤다. | [실행] |
| `maude_memo` | 연산자에 Maude `[memo]`를 붙여, 같은 입력의 결과를 다시 계산하지 않는다. 등식으로 번역되는 함수에만 붙일 수 있고, `builtin`, `maude_rule`, def 매개변수가 있는 함수에는 번역 오류다. | [코드] |
| `inverse $g` | `$f(x) = y` 꼴의 premise에서 `y`를 알고 `x`를 모를 때 `$g`를 호출해 `x`를 구한다. | [코드] |
| `maude_assume "R" ...` | 이름 붙인 relation의 premise를 생략한다. 규칙에도 붙일 수 있다. | [코드] |

### relation과 규칙에 붙이는 것

| hint | 위치 | 하는 일 | 확인 |
|---|---|---|---|
| `maude_compute` | relation | 입력에서 출력을 계산하는 등식으로 번역한다. 입력과 출력은 `:` 또는 `~~` 표기 하나로 나뉜다. | [코드] |
| `maude_check` | relation | 성립 여부를 검사하는 등식으로 번역한다. | [코드] |
| `maude_memo` | `maude_compute` relation | 그 연산자에 Maude `[memo]`를 붙여, 같은 입력의 결과를 다시 계산하지 않는다. 등식만으로 계산하므로 결과는 같다. 다른 relation이나 규칙에 붙이면 번역 오류다. | [실행] |
| `maude_subsume` | `maude_compute` relation의 규칙 | 그 규칙의 결론을 계산과 별도의 검사 연산자로 번역한다. | [코드] |
| `maude_trans "C" ...` | `maude_check` relation의 이행 규칙 | 가운데 항을 나열한 생성자들에서만 찾는다. | [코드] |
| `k_heatcool` | 실행 premise(`~>`, `~>*`)가 있는 규칙 | 선택이다. 없으면 실행 premise를 rewrite condition으로 쓰는 `crl` 하나로 번역한다. 붙이면 heating(rule)과 cooling(등식)으로 번역한다. | [실행] |
| `k_heatcool "v_1 ... v_k"` | 위와 같음 | 추가로 이 규칙을 sequence context로 본다. `v_1 ... v_k`는 결론 입력 sequence에서 하나의 변수로 묶어 매칭할 연속된 변수들(그룹)이고, 그중 정확히 하나(hole)가 실행 premise의 입력 sequence여야 한다. 그룹 밖 부분은 heating 패턴에 그대로 남는다. 다른 premise(`-- if x =/= eps` 등)는 heating rule의 조건으로 남는다. relation에 `identifyFocus` 규칙이 생긴다 (6절). 매개변수가 있는 relation의 sequence context는 Unsupported. | [실행] |
| `k_heatcool_proper "v_1 ... v_k"` | 위와 같음 | `k_heatcool "v_1 ... v_k"`와 같고, 그룹을 sort로 값이 아닌 첫 원소에서 `VALS PINSTR INSTRS`(이름은 source 타입에서)로 나눈다. 값만 있는 sequence는 heating하지 않는다. 그룹이 실행 premise의 입력 sequence `x*` 하나뿐이면 sequence context가 아니고, 규칙 전체에서 `x*`를 그렇게 나눌 뿐이다. premise relation의 context가 `k_heatcool_proper`이면 이 hint가 필요하다. | [코드] |
| `unfold_bridge` | 실행 premise가 다른 relation 하나뿐인 규칙 | 그 relation의 규칙마다 premise를 미리 맞춰 넣은 규칙 하나를 만든다. heating과 cooling이 없다. 예: `Step/pure`와 `Step_pure/nop`에서 `Step(Z ; NOP) => Z ; nil`. 두 relation 모두 매개변수가 없고, premise의 입력은 구조 패턴이고, 결과는 새 변수 하나여야 한다. 하위 규칙 하나라도 맞지 않으면 전체가 Unsupported. | [실행] |
| `unfold_context` | 자기 relation을 premise로 부르는 sequence context 규칙 | 같은 relation의 실행 규칙마다 앞뒤 문맥을 붙인다. 예: `Step(Z ; VAL* NOP INSTR_1*) => Z ; VAL* INSTR_1*`. 규칙의 다른 premise는 "문맥 리스트 중 하나가 비어 있지 않다" 하나뿐이어야 한다. 모두 빈 경우는 원래 규칙이므로 이 조건은 사라진다. 실행이 hole로 미뤄지는 규칙(block)은 빈 문맥과 비어 있지 않은 문맥의 규칙 둘로 남는다. `identifyFocus`를 만들지 않으므로 `k_focus_det`는 실행 규칙에 영향이 없다. | [실행] |
| `split_head` | relation | 입력 sequence를 값들, 값이 아닌 첫 원소, 나머지의 세 인자로 나눈다. 예: `Step(Z, VAL*, NOP, INSTR_1*)`. 그 relation을 부르는 곳도 모두 바꾼다. 원소 타입에 `k_proper`가 필요하고, 입력이 하나이며 매개변수가 없어야 한다. 값만 있는 입력을 실행하는 규칙은 Unsupported. 외부 driver도 같은 모양으로 불러야 한다. | [실행] |
| `substitution_partition` | `k_heatcool "v_1 ... v_k"` 규칙 | heating rule을, 패턴의 sequence 변수 중 처음으로 비어 있지 않은 것으로 나눈 instance들로 만든다. 조건은 모두 유지한다. | [코드] |
| `partial_eval "i"` | `k_heatcool_proper`와 `substitution_partition`을 함께 쓴 sequence context | 그룹에 원소가 하나만 남으면 양쪽 잔여 열은 모두 빈다. 이때 원본의 i번째 전제(1부터 시작)가 거짓이면 해당 규칙만 제거한다. 잔여 열과 eps의 같음·다름 비교 및 그 논리합을 지원한다. | [코드] |
| `identifyFocus "i_1 ... i_k"` | sequence context relation의 규칙 (bridge로 패턴이 되는 규칙 포함) | 이 규칙에서 만든 `identifyFocus` 규칙에 source premise `i_1 < ... < i_k`번(1부터)을 조건으로 넣는다. `val^n`의 `n`처럼 focus 길이를 정하는 premise에 쓴다. 실행 premise, `otherwise`, 반복 premise, 없는 번호, sequence context가 있는데 `identifyFocus` 규칙이 안 생기는 규칙은 Unsupported. spec에 `k_heatcool` sequence context가 하나도 없으면 `identifyFocus` 규칙이 없으므로 이 hint는 무시된다(출력이 hint를 지운 spec과 같다). | [실행] |

## 5. 지원 범위: 거부되는 모양

실행 relation은 mixop에 `~>` 또는 `~>*`가 있는 relation이다. 그 밖의 relation은 `maude_compute`나 `maude_check`가 있어야 번역된다.

| 모양 | 결과 | 확인 |
|---|---|---|
| `otherwise`와, 아직 값이 정해지지 않은 변수가 있는 `\/`가 한 규칙에 같이 있음 | Unsupported | [실행] |
| 한 relation에서 `k_heatcool` 규칙 뒤에 `otherwise` 규칙이 옴 | Unsupported | [실행] |
| `k_heatcool` 규칙 안의 `otherwise`, 반복 premise | Unsupported | [코드] |
| 한 규칙에 `k_heatcool`, `k_heatcool_proper`, `unfold_bridge`, `unfold_context` 중 둘 이상 | Unsupported | [실행] |
| sequence context가 한 relation에 둘 이상 | Unsupported | [코드] |
| sequence context의 hole 주변이 변수가 아님 (예: `val* x* (FOO y)`) | Unsupported | [코드] |
| hole이 실행 premise의 입력이 아니거나 결론 입력에 없음 | Unsupported | [실행] |
| hole이 든 sequence가 configuration 생성자의 직접 인자가 아님 | Unsupported | [코드] |
| 함수에서 앞 clause가 membership choice(`-- if x <- xs`)이거나 `maude_rule` 함수를 호출하는데, 뒤 clause가 그것과 겹침 | Unsupported (`maude_disjoint`로 해결 가능) | [실행] |
| `maude_array`/`maude_map` 필드를 `m = {F x*}`, `{F x*} = m` premise 밖에서 레코드 패턴의 변수로 꺼냄 (`maude_map` 필드를 변수가 아닌 패턴으로 맞추는 것은 지원: 저장된 순서대로 list로 바꿔 맞춘다) | 함수면 경고 후 본문 생략, 규칙이면 Unsupported | [실행] |
| `maude_compute` relation에 `:`/`~~` 표기가 없거나 둘 이상 | Unsupported | [코드] |
| grammar를 인자로 받는 호출 | Unsupported | [코드] |

이 표는 대표적인 것만 적었다. 번역기에는 이 밖에도 식·패턴 단위의 `Unsupported` 진단이 있다.

## 6. sequence context와 identifyFocus

`hint(k_heatcool "l* x* r*")`가 붙은 규칙 (그룹 `l* x* r*`, hole `x*`)

```
rule R/ctxt:
  C[l* x* r*]  ~>  C'[l* x'* r*]
  -- R: ...x*... ~> ...x'*...
```

에 대해 번역기는 "sequence 안에서 `R`이 실행할 수 있는 부분"을 찾는 `identifyFocus` 규칙을 만든다.

- **패턴은 규칙마다 하나다.** `R`의 다른 규칙 각각에 대해, 그 규칙의 결론 입력 모양을 sequence 안 어디서든 찾는 rule을 만든다. `identifyFocus(C[l p r]) => {l | C[p] | r}`.
- **조건은 두 가지만 붙인다.** (1) 결론 입력 패턴 자체의 조건 (`typecheck(VAL, val)`, 다른 곳에서 정해진 `n`에 대한 `size(VAL*) = N`). (2) 그 규칙에 `hint(identifyFocus "i ...")`가 있으면 그 번호의 premise들 (예: `Step_read/block`의 `-- if $blocktype_(z, bt) = t_1^m -> t_2^n`이 `val^m`의 `m`을 정한다). 둘 다 그 규칙이 적용될 때 항상 참인 조건이다. 나머지 조건은 focus가 실제로 실행될 때 그 규칙이 검사한다. 힌트가 없으면 `val^n`이 아무 길이로나 잘려 실행할 수 없는 자리도 후보로 나오고, 그 후보는 실행 단계에서 버려진다 (3절의 "한 step씩 감싼다" 가정). **[실행]**
- **bridge.** premise가 다른 실행 relation 하나뿐이고, 규칙의 sequence가 그 premise에 나오는 변수인 규칙(sequence 전체를 넘긴다. 예: `Step/pure: z; instr* ~> z; instr'*  -- Step_pure: instr* ~> instr'*`)은 결론 입력에 모양이 없다. 이 규칙은 "premise의 relation이 실행되면 이 relation도 실행된다"는 뜻이므로, premise의 relation의 규칙들로 패턴을 만든다. sequence의 일부만 실행하는 규칙(`z; (BOX instr*)  -- Steps: z; instr* ~>* ...`)은 자기 패턴이 된다. **[코드]**
- **focus가 있는지만 묻는 곳은 Bool이다.** focus rule마다 같은 패턴과 조건으로 `eq hasFocus(C[l p r]) = true`도 만든다. `Step/ctxt-label`, `-handler`, `-frame`, `Steps/trans`의 heat 조건은 분할 결과를 쓰지 않으므로 검색 대신 `hasFocus(..) = true`를 쓴다. 분할을 쓰는 sequence context 규칙(`Step/ctxt-instrs`)만 `identifyFocus`를 쓴다. **[코드]**
- **slot의 sort는 context 변수의 타입에서 온다.** `k_heatcool_proper`가 없으면 값과 명령어를 구분하지 않는다. 있으면 `identifyFocus`/`hasFocus`는 configuration의 sequence 외 성분, 그리고 sort로 나눈 sequence (앞의 값들, 값이 아닌 첫 원소, 나머지)를 받는다. 값이 아닌 원소가 없는 패턴은 Unsupported. **[코드]**
- **`enabled<Rule>`의 이름은 규칙에서 온다.** context가 없는 relation을 실행하는 premise의 시작 조건은 `enabled` + 힌트 붙은 규칙의 이름(`Step/pure` → `enabledPure`)이다. 이름 없는 규칙은 relation 이름을 쓴다(`enabledEval-expr`). 규칙 이름은 relation마다 겹칠 수 있으므로, 다른 시작 조건과 이름이 겹치면 relation 이름을 붙인다(`RunA/w` → `enabledRunA-w`). **[코드]**
- **열린 hole.** context가 있는 relation `R`에는 `KCont`(configuration과 열린 항), `KOpen < KCont`, `close`(모든 hole을 plug), 그리고 step 사이의 상태 `< C | H1 H2 >`(다음 step이 실행할 configuration `C`와 그 뒤의 열린 hole 스택, `KState`)가 생긴다. driver는 `C`만 실행하고 스택은 그대로 둔다. 한 step이 열어 둔 hole은 스택으로 옮겨지고, 그 hole의 cooling 식이 스택 위에서도 적용된다. `R`을 실행하는 premise의 hole `H`는 규칙이 다시 적용될 때만 열린 항 위에서 열린 채 남는다 (`KOpen ~> H`): 출력이 입력에서 premise 입력 변수를 같은 자리의 premise 출력 변수로 바꾼 것이고, 출력 변수는 새롭고 서로 다르며 입력과 선언 타입이 같고, 입력 변수도 서로 다르고, 다른 premise는 이 변수들을 쓰지 않는 `IfPr`뿐이어야 한다. sequence context가 아닌 규칙은 실행 premise가 마지막 premise여야 한다 (뒤의 조건은 cooling에서만 검사되는데 열린 hole은 cooling을 미룬다). 아니면 `K-OPEN ~> H = close(K-OPEN) ~> H`. block hole(premise 입력 sequence가 결론 configuration sequence 안 생성자 인자 하나 전체)은 추가로 규칙에 `k_heatcool_proper`가 있고 `k_proper`가 있을 때만 열리고 (그동안 다른 규칙이 그 configuration을 실행하지 않는다는 것은 hint의 가정이며 번역기는 검사하지 않는다) `ProperConfig ~> H`로도 열리며, 안쪽 sequence가 `NonProper<E>List`일 때만 cooling한다. 다른 relation의 규칙은 받은 `KCont`를 `close`한다 (`heatcool.ml:open_hole`, `hole_stacks`, `opens_block`, `hintd.ml:reapplies_with_block`). **[코드]**

## 7. 확인하지 않은 것

- Wasm이 아닌 실제 언어 spec 전체를 번역해 본 적은 없다. 비-Wasm 근거는 `test/non-wasm/`의 작은 예제들이다.
- [코드] 표시 항목은 실행으로 확인하지 않았다.
- 번역이 원본 의미를 보존한다는 증명은 없다.
