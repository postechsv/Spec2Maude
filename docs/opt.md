# 최적화 목록

## baseline:
### 1. Step/ctxt-instrs heat를 rule 2개로 (instr-proper)
- premise `val* =/= eps \/ instr_1* =/= eps`로 heat-1(`VAL+ (P REST)`), heat-2(`P REST+`)를 만든다.
  `P:instr-proper` = 값도 LABEL/FRAME/HANDLER도 아닌 instr. 조건은 identifyFocus + `_or_` 그대로.
- hint: `syntax instr … hint(maude_proper)`, ctxt-instrs에 `hint(k_heatcool_proper "instr* instr_1*")`.

### 2. LABEL/FRAME/HANDLER는 identifyFocus 없이 자르기
- heat-3(`VAL+ (C REST)`), heat-4(`C REST+`)를 `rl`로, `C:instr-ctxt`. focus-ctxt-label/handler/frame 삭제.
- hint: ctxt-instrs에 `hint(k_heatcool_ctxt "LABEL_ FRAME_ HANDLER_")`.

### 3. LABEL/FRAME/HANDLER 본문에 실행할 명령이 있을 때만 heat (분기 제거)
- 본문 LHS를 `VAL* (L:instr-local REST)`로. BR, RETURN, RETURN_CALL_REF는 L에서 뺀다.
- hint: ctxt-label/handler/frame에 `hint(k_heatcool "instr*" "VAL* L REST" "BR RETURN RETURN_CALL_REF")`.

### 4. val^n focus에 n을 정하는 premise만 복사 (분기 제거)
- n을 정하는 premise와 그 입력 premise만 focus 조건으로 복사하고 `size(VAL*) = N`.
  identifyFocus 쪽(block, loop, try_table, call_ref-func, call_ref-hostfunc, throw, struct.new, array.new_fixed)과
  identifyFocusRead 쪽(block, loop, try_table) 모두.
- hint: 해당 rule에 `hint(k_focus "n")` (block/loop/try_table은 `"m"`).

## opt
### 5. `call_ref-hostfunc-res`의 불필요한 타입 계산
- 코드가 `HOSTFUNC`인지 먼저 검사하고 그때만 타입을 계산한다(`hint(check_first "hf")` 등).

### 6. K embedding (opt/kstate-embedding)
- `kstate(C, K)`로 열린 문맥을 `K`에 보관해 box/unbox 비용을 줄인다.

hint 이름은 모두 임시이고, SpecTec hint 이름에는 `-`를 쓸 수 없다.
