# P1 분석 명세: `maude_rule`

`static_analysis/docs/STATIC_ANALYSIS_PLAN.md` §2.0 양식. 구현: `static_analysis/maude_rule.ml`, 명령 `main.exe infer`.

## 0. 쉬운 설명

함수는 보통 Maude 등식(`eq`)으로 번역된다. 등식은 "왼쪽을 오른쪽으로 계산"만 한다. 그런데 함수 안에서
Wasm 코드를 **실행**해야 하면(`~>*` premise) 등식으로는 안 되고 rewrite rule(`rl`)로 번역해야 한다.
`hint(maude_rule)`이 그 표시다.

```
def $evalexprs(z, expr expr'*) = (z'', ref ref'*)
  -- Eval_expr: z; expr ~>* z'; ref          ← 실행. 그래서 $evalexprs는 rule이어야 한다
  -- if (z'', ref'*) = $evalexprs(z', expr'*)

def $evalexprss(z, expr* expr'**) = (z'', ref* ref'**)
  -- if (z', ref*) = $evalexprs(z, expr*)    ← rule 함수를 부름. 그래서 $evalexprss도 rule이어야 한다
```

규칙은 둘이다. ① 실행 premise가 있으면 rule. ② rule 함수를 부르면 나도 rule. ②가 문제다:
`$instantiate`는 `$evalexprss`를 부르고, `$evalexprss`는 `$evalexprs`를 부르고, `$evalexprs`는 자기 자신을
부른다. "누가 rule인가"를 알려면 서로를 참조하는 답을 동시에 구해야 한다. 이것을 푸는 표준 방법이
**최소 고정점(least fixpoint)** 이다: 전부 "아님"에서 시작해, 규칙으로 "맞음"이 되는 것을 바꾸고, 더 바뀌는 것이
없을 때까지 반복한다. 값은 "아님 → 맞음" 한 방향으로만 바뀌고 함수 수는 유한하므로 반드시 끝난다.

## 1. 번역기 계약 (이 분석이 맞춰야 하는 것)

코드와 실험으로 확인한 사실:

- 함수 clause에 실행 premise가 있는데 hint가 없으면 Unsupported:
  "DecD with a rewrite premise requires source-directed rule lowering". 실행 relation은 mixop에 `~>`/`~>*`가 있는
  relation이다(`translator/prescan.ml` `classify_relation`).
  실험: 정답지에서 `maude_rule`만 빼고 번역하면 3.0은 `$evalexprs`, 1.0은 `$instantiate`에서 이 오류로 멈춘다
  (`WasmSuiteTest/static-analysis/p1-probe`).
- 함수 clause가 "rewrite 호출"을 포함하는데 hint가 없으면 Unsupported:
  "DecD calls a maude_rule definition without hint(maude_rule)" (`translator/decd.ml` `equation_clause`).
  rewrite 호출 = `maude_rule` 함수 또는 membership choice 함수(clause에 `-- if x <- xs`가 있는 함수) 호출
  (`translator/prem.ml` `is_rewrite_call`, `translator/prescan.ml` `definition_requires_rewrite`).
- membership choice 함수(예: `$vcvtop__`의 `-- if v <- $inv_lanes_(..)*`)의 clause는 `maude_rule` 없이 등식(`ceq`)으로
  번역된다. 선택 한 걸음만 따로 만든 helper의 rule이 된다: `ceq f(..) = choose-f(후보 list)`,
  `rl choose-f(PREFIX (# V) REST) => V` (`translator/generated/output.maude`의 `spectec-vcvtop--`). 그래서 f의 결과
  sort는 `f-Request`다. f에 `maude_rule`을 붙이면 Unsupported
  ("membership choice conflicts with hint(maude_rule)", `translator/decd.ml` `translate`).
- `hint(builtin)` 함수는 본문을 번역하지 않는다.

정답지(손 hint)의 `maude_rule`: 1.0, 2.0은 `$instantiate` 하나, 3.0은 `$evalexprs`, `$evalexprss`,
`$evalglobals`, `$instantiate` 넷.

따라서 앞의 설명과 달리 "결과가 여러 개일 수 있음"(`<-` 선택)은 그 함수 자신의 `maude_rule` 사유가 아니다. 그 함수의
clause는 등식이고 선택만 helper rule이다. 다만 결과가 rewrite로만 정해지므로, 그 함수를 **부르는** 다른 함수는
`maude_rule`이 필요하다(Wasm에서는 실행 relation 규칙만 이 함수들을 불러서 해당 사례가 없다).

## 2. 명세

1. **질문**: 함수 f에 `hint(maude_rule)`이 필요한가.
2. **추상 값과 lattice**: 함수마다 Bool(`false` ⊑ `true`), 전체는 Bool^n (SPA §4.2–4.3의 곱 lattice).
   `true` = "rule이어야 한다". 높이가 유한하다.
3. **방정식** (함수 f마다 하나, f가 builtin이 아니고 choice 함수도 아닐 때):

   ```
   rule(f) = exec(f)  ∨  ⋁ { rule(g) ∨ choice(g)  |  g ∈ calls(f) }
   ```

   builtin 함수와 choice 함수는 `rule(f) = false`(hint를 붙이지 않음).
   - `exec(f)`: f의 어떤 clause에 실행 relation의 `RulePr`가 있다(`IterPr` 안도 포함).
   - `calls(f)`: f의 clause(인자 패턴, 결과 식, 모든 premise) 안의 `CallE`가 부르는 함수들. 번역기의
     `is_rewrite_call`이 보는 범위와 같다. 함수를 값으로 넘기는 `DefA`는 호출이 아니다.
   - `choice(g)`: g의 clause에 membership choice premise가 있다. 번역기와 같은 판정을 쓴다.
   - `exec`, `choice`, `calls`는 IL 모양만 보고 정하는 상수다(반복 없음).
4. **방향**: may 분석, join은 ∨, 시작값 ⊥ = 모두 `false` (SPA §5.8). 
5. **풀이**: SPA §5.3 worklist 알고리즘. `dep(g)` = g를 부르는 함수들(역 call graph). `rule(g)`가 바뀌면 그 호출자만
   다시 계산한다. Kleene 고정점 정리(SPA §4.4)에 따라 결과는 최소 해다.
6. **건전성 주장**:
   - 필요하면 붙인다: 번역기가 위 두 오류로 요구하는 함수는 모두 `true`다(방정식이 그 두 조건을 그대로 적음).
   - 필요 없으면 붙이지 않는다: 최소 해이므로 `true`인 함수마다 ①이나 ②의 이유 사슬이 있다. 이것이 중요한 이유:
     `maude_rule`을 붙이면 그 함수를 부르는 함수도 rule이 되어야 하므로, 불필요하게 붙이면 다른 곳의 번역이
     깨질 수 있다. 그래서 "많이 붙여도 안전"이 아니라 최소 해가 정답이다.
   - 가정: 위 계약은 현재 번역기 코드에서 읽은 것이다. 계약이 바뀌면 방정식을 바꾼다.

## 3. 근거 출력

`true`인 함수마다 이유 하나를 적는다. 예:

```
def $evalexprs    maude_rule   exec: Eval_expr (4.4-execution.modules.spectec:164)
def $evalexprss   maude_rule   calls $evalexprs (rule)
```

## 4. 진단 (hint를 붙이지 않고 보고만)

- choice 함수인데 `exec`가 참: 번역기 계약 밖이므로 보고한다.
- 사용자가 이미 `maude_rule`을 붙였는데 분석은 `false`: 보고한다(손 hint가 불필요할 수 있음).

## 5. 완료 조건

- `static_analysis/main.exe infer`가 위 방정식으로 `maude_rule` 목록과 근거를 낸다.
- 1.0/2.0/3.0에서 `compare`로 정답지와 대조하고, 차이마다 IL 사례와 이유를 적는다.
- `maude_rule`만 분석기 결과로 바꾼 hint 목록으로 번역해서 생성 Maude를 기존과 비교한다.

## 6. 같이 읽을 곳

- SPA 4장 §4.1–4.4 (lattice, 단조 함수, 고정점): "왜 반복이 끝나고 최소 해가 나오는가".
- SPA §5.3 (worklist, `dep`): 위 5번 그대로.
- SPA §5.8 (may/must): 위 4번.
