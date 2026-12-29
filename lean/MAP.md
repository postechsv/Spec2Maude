# MAP: SpecTec IL ↔ formal IL 의미 ↔ Spec2Maude 번역기

1단계 결과물이다. 7절 e, f, h와 8절은 2026-12-09에 사용자가 확정했다 (✅).

## 1. 기준 자료 (고정)

| 무엇 | 위치 | 리비전 |
|---|---|---|
| OCaml IL AST (번역기 입력) | `../spectec/lib/il/ast.ml` | `b07507e8` (upstream과 SHA-256 동일 확인) |
| formal IL 의미 | `upstream/il-semantics/*.spectec` (+`REVISION`) | `b07507e8`, `spectec/doc/semantics/il/` |
| SpecTec 언어 문서 (formal에 없는 의미 보충) | upstream `spectec/doc/Language.md` | `b07507e8` |
| Wasm 스펙 | `../spectec/wasm-{1.0,2.0,3.0}` | `b07507e8` + Spec2Maude hint |

formal IL 파일의 역할:
`1-syntax`(문법), `2-env`(환경 S/E), `3-primitives`(수/불 연산), `4-subst`(치환, refresh),
`5-reduction`(Step/Reduce: typ, exp, path, arg, param, prems, 매칭), `6-typing`(Ok_*, Sub_typ).

## 2. "같은 동작"에서 쓸 IL 쪽 판단

| 대상 | formal IL 판단 | 뜻 |
|---|---|---|
| rule (`RelD`) | `Reduce_prems: S ⊢ [REL x a* : e] ~>* (ε)` | 결과가 `(ε)`(빈 전제 목록)이면 성립. `ε`(값 없음)은 실패 |
| def (`DecD`) | `Reduce_exp: S ⊢ CALL x a* ~>* v` | `CALL-apply`로 `MATCH a* WITH clause*`가 되고, clause를 **순서대로** 시도 |
| syntax (`TypD`) | `val`, `Ok_exp`, `Expand_typ`, `Sub_typ` | 값의 모양과 타입 |
| 매칭 | `Step_argmatch/expmatch`, `MATCH-guess`, `Step_prems/REL` | 치환을 "추측"(존재 양화)한다. Maude 매칭이 찾는 치환과 같음을 보여야 함 |

Wasm의 실행 한 스텝 `c ~> c'` = `REL Step (c, c')`가 위 의미로 성립하는 것.

## 3. 현재 번역 범위 (번역기를 직접 실행해서 확인)

명령: `test/spectec_to_maude.sh`와 같은 builtins로 `spec2maude.exe` 실행. 세 버전 모두 출력이
체크인된 `translator/generated*/output.maude`와 바이트 단위로 같다.

| | 1.0 | 2.0 | 3.0 |
|---|---|---|---|
| 번역 안 하는 relation (경고) | 31 | 36 | 72 |
| 번역 안 하는 def (경고) | 1 (`growtable`) | 0 | 0 |

번역 안 하는 relation은 모두 validation(`*_ok`, `*_sub`, `*_const` 등)이고, 사유는
"non-execution relation requires hint(maude_compute) or hint(maude_check)"이다.
**범위 = 이 경고에 걸리지 않고 번역되는 syntax, def, rule 전부.**

번역기는 lowering 전에 IL→IL 변환을 먼저 한다 (`translator/def.ml` `translate_script`):
`assume_script` → `specialize_script` → `stored_script` → `fold_script` → `binder_type_script`
→ `disjunction_script` → `case_premise_script`.
Maude 출력은 **변환된 IL**에 대응하므로, `check`는 원래 IL과 비교할 때 이 변환들의 의미
보존까지 덮어야 한다 (7단계 이후 각 조각에서 처리).

## 4. IL 구문 사용량 (`upstream/inventory/`)

전체 표: `upstream/inventory/all.tsv` (버전별 `wasm-*.tsv`, 집계 도구 `il_inventory.ml`).
검증 relation까지 포함한 스크립트 전체 기준이다.

| 범주 | 3.0 사용량 (요약) |
|---|---|
| def | TypD 186 (family 31), RelD 85 (rule 508), DecD 440 (clause 757, clause 없음 90), RecD 58, GramD 0 |
| deftyp | AliasT 59, StructT 17, VariantT 127 (case 461) |
| exp | VarE 11181, CaseE 3908 (+checked 352), TupE 4569, ListE 1750, IterE 1551, CallE 1447, SubE 1276, ProjE/UncaseE 424, DotE 338, CvtE 309, CatE 247, IdxE 202, OptE 196, CompE 77, 기타 |
| prem | IfPr 554, RulePr 285, ElsePr 64, IterPr 39, **LetPr 0** |
| iter | `*` 1328, `?` 147, `^n` 96, `^(i<n)` 19, **`+` 0** |
| 사용 0 | `TheE`, `TextE`, `LetPr`, `List1`, `GramD` (1.0/2.0/3.0 모두) |
| param/arg | `DefP` 32, `DefA` 69 (3.0만, 고차 def) |
| 수 타입 | nat, int, rat (real 없음) |

## 5. 구문 대응: `ast.ml` ↔ formal IL 문법

formal 문법은 OCaml AST와 **같지 않다**. 아래 대응을 Lean 함수(`toFormal`)로 명시한다.

| `ast.ml` | formal IL | 비고 |
|---|---|---|
| `VarE`, `BoolE`, `NumE`, `TextE` | `VAR`, `BOOL`, `num`, `TEXT` | |
| `UnE/BinE/CmpE (op, optyp, …)` | `UN/BIN/CMP op …` | formal은 optyp 없음 |
| `TupE`, `OptE`, `ListE`, `LiftE`, `MemE`, `LenE` | `TUP`, `OPT`, `LIST`, `LIFT`, `MEM`, `LEN` | |
| `ProjE (e, i)` | `SEL e i` | |
| `CaseE (m, e, check)` | `INJ t m e - quantprems?` | `t`는 note 타입. `Checked` ↔ 전제 검사 완료 |
| `UncaseE (e, m)` | `ACC e (PROJ ROOT m)` | |
| `TheE e` | `ACC e (THE ROOT)` | 사용 0 |
| `DotE (e, a)` | `ACC e (DOT ROOT a)` | |
| `IdxE`, `SliceE` | `ACC e (IDX …)`, `ACC e (SLICE …)` | |
| `StrE (fs, check)` | `STR t expfield*` | |
| `CatE` (목록 `++`), `CompE` (레코드 합성) | 둘 다 `CAT` | `CAT-list`, `CAT-opt*`, `CAT-str` 규칙 |
| `UpdE`, `ExtE` + `RootP/IdxP/SliceP/DotP` | `UPD`, `EXT` + `ROOT/IDX/SLICE/DOT` | formal에는 `THE`, `PROJ` 경로도 있음 |
| `CallE` | `CALL` | |
| `IterE (e, (it, [(x, e')]))` | `ITER e it (x : t <- e')*` | `t`는 note 타입 |
| `CvtE`, `SubE` | `CVT`, `SUB` | |
| 없음 | `MATCH arg* WITH clause*` | `CALL` 축약 중에만 생김 |
| `Opt`, `List`, `List1` | `QUEST`, `STAR`, `PLUS` | |
| `ListN (e, Some i)` | `SUP i e` | |
| `ListN (e, None)` | `SUP y e` (y fresh, 미사용) | 🔍 g |
| `VarT/BoolT/NumT/TextT/TupT/IterT` | `VAR/BOOL/numtyp/TEXT/TUP/ITER` | formal `MATCH` 타입은 대응 없음 |
| `AliasT/StructT/VariantT` (+hint) | `ALIAS/STRUCT/VARIANT` | hint는 버림 |
| `RulePr (x, a*, m, e)` | `REL x a* : e` | mixop 버림 |
| `IfPr`, `LetPr`, `ElsePr` | `IF`, `LET`, `ELSE` | `ELSE` 의미는 🔍 e |
| `IterPr (p, (it, xes))` | `ITER p it exppull* exppush*` | pull/push 구분 🔍 f |
| 없음 | `NOT prem` | formal 전용 |
| `TypD/RelD/DecD/GramD/RecD` | `TYP/REL/FUN/GRAM/REC` | `RelD`의 mixop 버림 |
| `RuleD (x, q*, m, e, pr*)` | `RULE {q*} e - pr*` | 규칙 이름, mixop 버림 |
| `DefD`, `InstD` | `CLAUSE`, `INST` | |
| `HintD` | 없음 | 🔍 h |

## 6. 판단 ↔ 번역기 모듈

| formal 판단 | 번역기 (`translator/`) | Maude 쪽 |
|---|---|---|
| syntax: `val`, `Expand_typ`, `Sub_typ` | `typd.ml`, `hintd.ml` (sort/subsort/kind/list), `term.ml` `translate_sort` | sort, subsort, ctor op |
| `Step_exp` (값 계산) | `term.ml` `translate_exp`, `iter.ml`, `iter_helpers.ml` | 항, 방정식 |
| `3-primitives` (`$numun/$numbin/$numcvt/$numcmp`) | `term.ml` `translate_unop/binop/comparison` | Maude prelude NAT/INT/RAT, `builtins/core.maude` |
| def: `CALL-apply` + `MATCH` | `decd.ml` (clause 순서 → `complement`, `disjoint_clauses`), `param.ml` | `eq`/`ceq` |
| 매칭 (`Step_*match`, guess) | `prem.ml` pattern 함수들, `mixop.ml` | Maude 매칭 (assoc/id) |
| `Step_prems` (IF, ITER, ELSE) | `prem.ml`, `iter_helpers.ml` premise 함수들, `reld.ml` `direct_complement` | 조건 |
| `Step_prems/REL` (relation) | `prescan.ml` `classify_relation`, `reld.ml` | `rl`/`crl` |
| execution premise (`~>` 전제) | `heatcool.ml` (`hint(k_heatcool)`), `identifyFocus` | split/plug, focus |
| hint 의미 | `hintd.ml`, `prescan.ml` | 가정/증명 의무 |

번역기가 읽는 의미 hint: `builtin`, `identifyFocus`, `inverse`, `k_heatcool`, `maude_array`,
`maude_assume`, `maude_check`, `maude_compute`, `maude_disjoint`, `maude_kind`, `maude_map`,
`maude_rule`, `maude_sort`, `maude_subsort`, `maude_subsume`, `maude_trans`.
읽지 않는 표시용 hint: `desc`, `show`, `macro`, `name`, `prose*`, `tabular`, `partial`.

## 7. 기준 의미가 비거나 어긋나는 곳 (제안)

| | 문제 | 근거 | 제안 기준 |
|---|---|---|---|
| a | `LetPr`의 식별자 목록 무시 (README TODO) | README는 2026-02-13(`fa840176`) 이후 그대로. 그 뒤 `7ee14a68` "Formalise binding semantics for let premises"(2026-04-28)가 들어옴 (`LET-good/bad`가 `MATCH`로 정의됨) | TODO는 낡은 것으로 보임. 어쨌든 **범위 밖**: Wasm 1.0/2.0/3.0 사용 0. 나타나면 `check`가 거부 |
| b | 치환이 capture를 못 피함 (README TODO) | 현재 `4-subst`에 `$refresh_*`와 `Fresh_id hint(builtin)`이 있음. `7a366e15` "Handle shadowing"(2026-06-04)은 `2-env/5-reduction/6-typing`을 고침 | TODO는 낡은 것으로 보임. `$refresh_*`를 그대로 옮기고 `Fresh_id`는 fresh 이름 가정 |
| c | `Sub_typ`가 귀납적 (coinductive여야 함) | `6-typing:37` | 쓰여 있는 귀납 정의 그대로. 실제로 쓰이는 곳은 `Step_expmatch_plain/SUB`(`5-reduction:1237`)와 타이핑. 4단계에서 Wasm의 재귀 타입에 대해 부족한 유도가 있는지 확인 |
| d | 매칭/전제가 치환 "추측"(비실행) | README, `MATCH-guess`, `Step_prems/REL` | 존재 양화 그대로. "Maude 매칭이 찾는 치환 = 존재하는 치환"이 증명 의무 |
| e ✅ | **`ELSE`**: formal은 `ELSE ~> IF true`(무조건 참) | `5-reduction:1431` | def는 clause를 순서대로 시도하므로 차이 없음. **rule은 다름**: formal대로면 otherwise 규칙이 앞 규칙이 적용될 때도 적용됨. `Language.md:1146`은 "the negation of all premises previously used for the same left-hand side"라고 정의하고, 번역기(`reld.ml` `direct_complement`)는 이 뜻을 따름 (`reld.ml:227` 주석: ElsePr로 시작하는 규칙은 앞 규칙이 적용되지 않을 때만 적용. 실행 relation은 맨 앞 ElsePr 하나만 지원). **제안: rule의 `ElsePr`는 `Language.md` 의미를 기준으로 하고, formal 파일과 다르다는 것을 명시**. **확정**: rule의 otherwise = 앞 규칙들이 적용되지 않을 때만 |
| f ✅ | `IterPr`의 변수 방향: AST `(x, e)` 목록에는 pull/push 구분이 없음 | `ast.ml:162`, formal `ITER prem iter exppull* exppush*` | **확정**: 이미 묶인 변수는 pull, 이 전제가 묶는 변수는 push. `toFormal`(4단계)에서 결정하고 번역기 판단과 기계 비교. 2단계 조사 결과는 아래 |
| | f의 2단계 조사 | `prem.ml` `translate_prems`, `translate_barrier` | (1) 번역기는 전제를 엄격히 왼쪽부터 읽지 않는다. 변수가 아직 안 묶인 `IfPr`는 미뤄 두고 나중에 다시 시도한다(dataflow 순서). (2) 한 `IterPr`에서 안 묶인 generator는 최대 1개만 허용(출력). (3) formal `Step_prems/ctx`는 앞 전제의 치환을 **뒤 전제에만** 적용하고, `Step_prems/REL`은 rule 양화 변수를 추측(`Ok_subst s : q*`)하지만 `s`를 결론 `e'`에만 적용한다. 이 둘의 상호작용(전제가 묶는 변수 ↔ 추측한 변수)은 4단계에서 formal 규칙을 옮기며 정확히 정한다. (4) Wasm 3.0 relation rule의 `IterPr` generator 56개는 모두 소스가 `VarE`이고 모두 rule 양화 변수다 (`data/wasm-3.0.il.json`에서 집계) |
| g | `ListN (e, None)`: formal `SUP`은 index 이름이 필수 | `1-syntax` `SUP id exp` | 쓰이지 않는 fresh 이름 |
| h ✅ | hint는 formal IL에 없음 | `1-syntax` | **확정**: 표시용 hint는 무시. 우리가 쓴 의미 hint는 하나씩 "증명" 또는 "가정"으로 분류 (1차: 값 표현/번역 방식 hint = 증명, `builtin`·`maude_assume` = 가정). 정확한 contract는 `docs/SUPPORT_AND_HINTS.md`와 코드로 hint마다 확인해 표로 확정 |

## 8. 이후 단계에 주는 결정 (✅ 확정)

1. **Lean AST는 `ast.ml`을 따른다**: 번역기 입력과 JSON 임포트가 이 모양이다.
2. **formal 문법과 의미는 upstream 파일 그대로 옮기고**, `ast.ml` → formal은 위 5절의
   `toFormal` 함수로 잇는다. 이 함수는 작고 대조표로 검토할 수 있어야 한다
   (대안인 "의미를 `ast.ml` 위에 바로 다시 쓰기"는 upstream 규칙과 1:1 대조가 어려워짐).
3. `check`가 덮어야 하는 것: syntax/def/rule lowering, 3절의 IL→IL 변환, 의미 hint.

## 9. 4단계: formal IL 받아쓰기 기록

파일: `Spec2MaudeLean/Formal/` — `Syntax`(1-syntax), `Prelim`(0-aux, 2-env, 3-primitives),
`Subst`(4-subst, `SubstR`), `Semantics`(5-reduction, 6-typing, `Ok_subst`를 한
귀납 판단 `Holds`로), `FromIL`(`toFormal`), `Examples`(작은 증명).

규칙 이름 대응 (`scripts/check-formal-rules.sh`): upstream 규칙 429개, `Holds` constructor
436개. 이름은 `Rel_name/RULE-x` → `relName_RULE_x`. 차이는 아래 분할 4개(+8, −4),
추가 4개(G1, G2, G4), 생략 1개(G3)뿐.

| 분할 | 이유 |
|---|---|
| `Step_exp/ITER-QUEST` → `_none`/`_some` | `?` 반복의 `eps`/값 경우를 한 규칙에 담을 수 없음 |
| `Step_expmatch/ITER-QUEST` → `_some`/`_none` | 〃 |
| `Step_expmatch_plain/OPT-good` → `_none`/`_some` | 〃 |
| `Step_prems/ITER-QUEST-good` → `_some`/`_none` | 〃 |

받아쓰기 방식: `~> eps` = `none`, `(eps)` = `some []`, `val` = `Exp` + `IsVal`,
`x*[n]` = `xs[n]? = some x`, `(P)*` = `AllL/All2/All3` + 길이 전제, `-- otherwise` =
앞 규칙 조건의 부정. `Fresh_id`(builtin)는 매개변수 `Fresh : Id → Prop`.

### 고친 오타 (DEV, 코드에 `DEV Dn` 주석)

| | 위치 | upstream | Lean |
|---|---|---|---|
| D1 | `$numbin` DIV int | `INT $nat$(i_1 / i_2)` (음수 몫이면 정의 안 됨) | 나누어떨어질 때 정수 몫 |
| D2 | `$numbin` MOD | `$(n_1 / n_2)` | 나머지; int는 `Int.tmod` (SpecTec `Z.rem`) |
| D3 | `$subst_typbind` | 오른쪽에 묶이지 않은 `x'` | `x` |
| D4 | `$subst_prem` LET | 묶이지 않은 `eq'*`에 치환 | `eq*` |
| D5 | `$subst_expprems` | refresh 전 `pr*`에 치환 | refresh한 `pr'*` |
| D6 | `Step_exp/UPD-THE-none` | 전제가 `ACC e_1 p ~> eps`(실패) | `~> OPT eps` (`ACC-THE-none`과 같게) |
| D7 | `Step_exp/MATCH-match-fail` | 결과에 묶이지 않은 `a''*` | `a*` |
| D8 | `Step_exp/MATCH-match` | 추측한 `s`를 인자에만 적용 | `$subst_expprems(s, e - pr*)` |
| D9 | `Step_exp/BIN-ctx2`, `CMP-ctx2` | ctx1에서 복사한 결과 | `e_1 e_2'` |
| D10 | `Step_expmatch_plain/ctx2` | 결과 `e' / e''` | `e / e''` |
| D11 | `Step_expmatch_plain` 같은 값 | `val / val ~> eps`(실패로 읽힘) | `(eps)` 성공 |
| D12 | `Step_param/FUN-ctx1`, `GRAM-ctx1` | 묶이지 않은 `t'` | `t` |
| D13 | `Step_prems/REL` | `s`를 결론 `e'`에만 적용 | 전제에도 `$subst_prem(s, pr')*` |
| D14 | `Step_prems/ITER-SUP-good` | push 타입에 pull의 `t_1*` 재사용 | push 타입은 제약 없음 (`ITER-QUEST-good`과 같게) |
| D15 | `Step_prems/LET-ctx-fail2` | ctx3에서 복사해 `e_2`를 진행 | `e_1` |
| D16 | `Ok_exp/SUB` | 결론이 `CVT e t_1 t_2` | `SUB` |
| D17 | `Ok_prem/ITER` | 반복 환경과 본문 출력을 모두 `E'` | 본문 출력 `E''`, push 식은 `E ++ E' ++ E''`에서 |
| D18 | `Ok_args` cons | 나머지 매개변수에 자기 출력 `s` 적용 | 첫 인자의 `s_1` |

### 빈 곳 (GAP)

| | 내용 | 처리 |
|---|---|---|
| G1 | 평범한 매칭 실패를 `Step_argmatch`/`Step_expmatch` 실패로 올리는 규칙이 없음 → 맞지 않는 clause를 건너뛸 수 없음 | `stepArgmatch_plain_fail`, `stepExpmatch_plain_fail` 추가 |
| G2 | 서로 다른 두 값의 매칭 실패 규칙이 없음 (`NAT 2 / NAT 0`) | `stepExpmatchPlain_neq` 추가 |
| G3 | `Step_expmatch_plain/SUB-TUP`: `^n` 안의 패턴 `e'`, 반복된 `e`의 `SEL e i` 등 읽는 법이 분명하지 않음 | 생략. Wasm에서 필요해지면 `check`가 거부하고 다시 정함 |

| G4 | `hint(builtin)` 정의(clause 없음, Wasm 3.0에 88개: 부동소수 연산 등)의 의미 규칙이 없음 → 그런 호출은 계산 불가 | `stepExp_CALL_builtin` 추가: 값 인자에 대한 결과는 매개변수 `Bi`(oracle)가 정함 (`Fresh_id`처럼). `Goal.lean`에서 `Bi`는 builtin 정의에만 답하고, Maude `builtins.maude`와 일치한다고 가정(`BuiltinsAgree`) |

G1/G2가 없으면 `$f(0) = 1; $f(n) = n`의 `$f(2)`도 계산되지 않는다 (`Examples.lean` 3번).

| G5 | 값 `INJ t op v`/`STR t …`의 타입 주석 `t`는 정규형일 필요가 없고 `INJ-ctx1`이 값 안에서도 `t`를 한 걸음 바꾼다. `CMP EQ`는 문법적으로 비교하므로 주석만 다른 두 값(`INJ u32 …`, `INJ uN(32) …`)에 `false`가 나올 수 있고, 축약 순서에 따라 `true`/`false`가 둘 다 나올 수 있음 | **9단계에서 수정** (`Formal/Semantics.lean`): `CMP EQ/NE`, `MEM`, `Step_expmatch_plain` eq/neq가 `SameVal`로 비교 (SpecTec `Eq.eq_exp`도 타입 note를 무시). 인코딩/`DefCorrect`도 `SameVal`로 말함 (`Goal.lean`) |
| G6 | `MATCH-guess`(`5-reduction:516`)의 `Ok_subst`(`4-subst:345`)는 추측한 인자를 타입으로만 검사(`Ok_arg/EXP`, `6-typing:583`: `Ok_exp e : t`). 값이 아닌 식이 패턴과 본문에 복사되어 따로 계산될 수 있어, 결과가 여러 개인 def가 있으면 `$M(N) = $signif(N)`도 다른 결과를 낼 수 있음. 또 `s`의 정의역 제한이 없어 함수 이름 치환(`signif` → 다른 함수)까지 추측 가능하고, 한 변수를 두 번 묶으면(`x ↦ 1`, `x ↦ 2`) 패턴의 `x`와 본문의 `x`가 다른 값이 될 수 있음 | **9c에서 수정** (사용자 승인 2026-12-09, `Formal/Semantics.lean` `stepExp_MATCH_guess`의 `hv`, `hd`): 추측한 치환은 그 절의 양화 변수만, 변수마다 한 번(`hn`), 식 변수는 값(`IsVal`)으로 묶음. SpecTec 구현도 계산된 인자를 패턴 변수에 묶음(`il/eval.ml` `match_exp'`). 같은 모양의 `Step_prems/REL`은 G9에서 고침 (`Step_quantprems` guess는 그대로). upstream 문의는 오타 보고와 함께 나중에. 보강 (H7, 사용자 승인 2026-12-22): 추측한 값은 선언된 모양이어야 한다 (`ht`, `ValOf`) |
| G7 | `$refresh_params`(`4-subst`)는 이름마다 따로 `Fresh_id`를 써서, 한 절의 두 양화 변수가 같은 새 이름이 될 수 있음. 그런 절을 다시 refresh하면 패턴과 본문의 같은 이름이 서로 다른 이름으로 갈려 틀린 결과가 가능 (예: 절 3개 이상인 def에서 `$f(x₁, x₂) = $g(x₁)` → `$f(z, z)` → `$f(a, b) = $g(b)`) | **9c에서 수정** (사용자 승인 2026-12-09, `Formal/Subst.lean` `refreshParams_cons`의 `hd`): 한 매개변수 목록의 새 이름은 서로 다름 |
| G8 | 반복(`x*`)의 새 색인 변수는 `Fresh_id`이기만 하면 되어 반복 변수 `x`와 같은 이름이 될 수 있음. 그러면 `[7]`을 도는 `x*`가 `[0]`으로 계산됨 (Lean으로 확인) | **10단계에서 수정** (사용자 승인 2026-12-22): `ITER-STAR` 세 규칙(식·전제·패턴)의 `hyp`, `exp/sym/prem_ITER`의 `hd`: 한 반복이 새로 만드는 이름은 서로 다르고, `hc`: 치환이 본문에 넣는 변수 이름과도 다름 |
| G9 | `Step_prems/REL`의 추측 `s`에 G6과 같은 빈틈. 한 변수를 두 번 묶어, 규칙이 `x ~> x`뿐인 관계에서 `0 ~> 1`이 성립 (Lean으로 확인) | **10단계에서 수정** (사용자 승인 2026-12-22): `stepPrems_REL`의 `hv`, `hn`, `hq` (G6과 같은 조건). `Step_quantprems` guess는 그대로 |
| G10 | `$subst_exp`(`4-subst`)은 `s ++ s'`에서 `x`의 아무 짝이나 쓰므로, binder의 새 이름이 `s`에도 있으면 바깥 값이 안쪽 변수에 들어갈 수 있음. `def $g(x, y*) = y*`에서 `$g(1, [2])`가 `[1]`이 됨 (Lean으로 확인) | **H7에서 수정** (사용자 승인 2026-12-22): 마지막 짝만 쓴다 (`Last`). 양화 변수의 새 이름은 `s`의 값에 나오지 않는다 (`NoCap`) |
| G11 | `Step_exp/MATCH-guess`(`5-reduction:516`)로 틀린 값을 추측한 뒤 `MATCH-match-fail`로 절을 건너뛸 수 있음. `$min(1, 2)`가 `2`도 됨 (Lean으로 확인). README는 추측이 패턴 매칭과 증인 찾기를 대신한다고 적음 | **H7에서 수정** (사용자 지시 2026-12-22): SpecTec evaluator처럼, 추측은 패턴이 인자와 같고 premise가 성립할 때만 (`hm`, `hpr`). 2026-12-23에 보완 (사용자에게 보고할 것): 추측한 값의 타입 표기가 계산되지 않으면 맞는 절도 건너뛸 수 있어서, 추측이 성공하면 뒤의 절을 버리고, 양화 변수가 없으면 추측하지 않는다 (`hne`) |
| G12 | `Step_exp/UPD-DOT`는 바꾼 필드 하나만 검사 전 상태로 되돌리는데 `Step_exp/STR`는 모든 필드가 검사 전일 것을 요구함. 그래서 record 필드를 바꾼 식(`f[.LOCALS[x] = v]`)이 값이 되지 못하고 `$with_local`에 결과가 없음 | **H7에서 수정** (2026-12-22, "실제 SpecTec IL대로" 지시에 따름, 사용자에게 보고할 것): `stepExp_STR`는 검사 전인 필드가 하나라도 있으면 적용되고, 이미 검사한 필드는 그대로 둔다. SpecTec의 `reduce_path`(`spectec/lib/il/eval.ml`)도 record를 바로 다시 만든다 |
| G13 | `Step_exp/CALL-apply`가 아직 계산하지 않은 인자에도 정의를 적용해서, 인자에 결과가 없어도 `$f(e)`에 결과가 있을 수 있음. SpecTec은 인자를 먼저 계산하고(`il/eval.ml:361`, `map_results (reduce_arg ..)`), 인자가 실패하면 호출도 실패함 | **H7에서 수정** (2026-12-22, "실제 SpecTec IL대로" 지시에 따름, 사용자에게 보고할 것): 식 인자가 모두 값일 때만 적용 (`ha`). 남는 차이: SpecTec은 더 줄지 않는 기호 인자도 패턴에 맞춰 보지만, 우리는 그런 호출에 결과를 주지 않는다 |
| G14 | `Step_expmatch/ITER-*`가 만드는 새 변수 이름은 `Fresh_id`이기만 하면 됨. 목록 원소 두 개가 같은 이름을 받으면 `$f([1, 2])`의 `x*` 패턴이 맞지 않는 것으로 나와 절을 건너뛸 수 있음 | **H7에서 수정** (2026-12-22, "실제 SpecTec IL대로" 지시에 따름, 사용자에게 보고할 것): 새 이름은 서로 다르고 양화된 이름과도 다름 (`hnd`, `hqd`, `hfr`). SpecTec에서는 이 변수가 지역 변수 (`il/eval.ml`, `match_exp'`의 `IterE`) |
| G15 | `Step_expmatch_plain/STR`가 필드를 이름으로 찾기만 해서, 필드가 빠지거나 겹친 record도 맞을 수 있음 | **H7에서 수정** (같은 지시): 필드를 순서대로 맞춘다. SpecTec은 이름이 같다고 `assert`한다 (`il/eval.ml:1072`, `match_expfield`) |
| G16 | `Step_clause/CLAUSE-ctx3`, `ctx4`가 인자를 맞추기 전에 절의 본문과 premise를 줄임. 적용되지 않을 절의 본문이 실패하면 호출 전체가 실패할 수 있음 | **H7에서 수정** (같은 지시): 본문은 `MATCH-true` 뒤에, premise는 남은 패턴이 없을 때만 줄인다 (`il/eval.ml:640`, `reduce_exp_call`) |
| G17 | `Step_clause/CLAUSE-ctx4`가 절의 premise를 아무 순서로나 줄임. SpecTec은 왼쪽부터 차례로 계산함 (`il/eval.ml`, `reduce_prems`) | **H7에서 수정** (2026-12-23, "실제 SpecTec IL대로" 지시에 따름, 사용자에게 보고할 것): 함수의 절에서는 첫 premise만 줄인다. 관계 규칙의 premise는 바꾸지 않았다 |
| G18 | `STR-ctx-fail1`, `INJ-ctx-fail1`, `exppull-ctx-fail1`: 값에 붙은 *타입* 표기를 줄이다 실패하면 식 전체가 실패함. 그래서 맞는 절도 건너뛸 수 있음. SpecTec은 이 타입을 줄이지 않음 (`il/eval.ml`, `reduce_exp`, `match_exp'`) | **H7에서 수정** (2026-12-29, "실제 SpecTec IL대로" 지시에 따름, 사용자에게 보고할 것): 세 규칙을 뺐다. 경우와 필드의 premise 검사가 실패하는 규칙은 SpecTec에도 있으므로 그대로 둔다 |
| G19 | `Step_quantprems/guess`의 `Ok_subst`가 추측의 범위를 제한하지 않음. `SUBNORM m -- if m < 2^$M(N) -- if ... = exp`에서 `exp`를 추측할 때 함수 이름 `$M`까지 바꿀 수 있어서, 값이 없는 조건(`$M(5)`)도 통과할 수 있음 (G6, G9와 같은 문제). SpecTec의 premise는 변수에 값만 줌 (`il/eval.ml`, `reduce_prems`) | **H7에서 수정** (2026-12-29, "실제 SpecTec IL대로" 지시에 따름, 사용자에게 보고할 것): 추측은 양화된 변수에만, 한 번씩만, 값으로만 준다 (`hv`, `hn`, `hq`) |
| G20 | 식에는 `MATCH-guess`가 있는데 타입에는 없음. 값과 패턴 `x <: t`를 맞추는 규칙도 없어서 `syntax val_(Inn)`의 인스턴스가 `val_(I32)`에 적용되지 않고, `$default_(I32)`의 값이 나오지 않음. SpecTec은 타입의 인자도 함수의 인자와 같은 `match_arg`로 맞춤 (`il/eval.ml`, `reduce_typ_app`, `match_exp'`의 `VarE`) | **H7에서 수정** (2026-12-29, "실제 SpecTec IL대로" 지시에 따름, 사용자에게 보고할 것): `stepTyp_MATCH_guess`를 넣었다. 추측의 조건은 식의 `MATCH-guess`(G6, G11)와 같다 |

옮겨 적을 때 드러낸 조건: `stepExp_SUB_STR`의 `hla` (필드 이름과 식의 개수가 같다). `fieldsT ats es`가 `zip`이라서 upstream의 필드 나열을 옮기려면 필요하다.

G8의 `hc`는 승인받은 두 조건을 구현하면서 추가한 세 번째 조건이다: 치환이 넣는 변수 `y`가
반복의 새 이름 `y`에 잡히면(variable capture) 뜻이 바뀐다.

### 그 밖의 upstream 문제 (아직 손대지 않음)

- `$refresh_prem`, `$subst_prem`에 `NOT` 경우가 없음 (formal 전용 전제라 `toFormal` 결과에는 안 나옴).
- `$subst_binds`가 잘못 정의됨 (쓰이는 곳에서는 `paramenv`/`Ok_subst`로 대신함).
- 전치 `eps^n`이 모호함 (`transposeN n`으로 길이를 명시).
- `Sub_typ`는 coinductive여야 함 (upstream TODO). 지금은 귀납 그대로.
- `Ok_*` 타이핑에서 store 판단에 `E`를 넘김 → `E.store`.

### 결정 e, f의 상태

- **e (rule의 otherwise)**: 반영함 (2026-12-22). `Holds`는 그대로 두고 `FromIL.expandElse`가
  규칙 `k`의 `ElsePr`를 `IF $x/otherwise-k(입력)`으로 바꾼다. 관계 `x/otherwise-k`는 앞 규칙들의
  결론을 입력만 남긴 것이고, 같은 이름의 정의(clause 없음)의 값은 `Goal.ILOracle.otherwise`가
  "그 관계가 성립하지 않을 때만 `true`"로 정한다. 번역기의 `...-enabled` 연산자와 같은 모양이다.
  앞 규칙이 `x` 자신에 의존하면 정의가 순환하는데, `scripts/check-otherwise.py`로 1.0 1개, 2.0 17개,
  3.0 34개 모두 순환이 없음을 확인했다. 이 조건에서 oracle이 실제로 존재한다는 것은 Lean으로
  증명하지 않았다. 함수 clause의 `ElsePr`는 순서대로 시도하므로 `ELSE` 그대로다.
- **f (IterPr pull/push)**: `toFormal`은 모든 generator를 pull로 둔다. formal
  `Step_prems/REL`이 rule 양화 변수 전부를 먼저 추측하므로, 이미 묶인 변수 = pull이다.
  실제 집계 (`lake exe il-to-formal data/wasm-V.il.json`): relation rule의 IterPr
  generator가 1.0 24개, 2.0 30개, 3.0 56개이고 **모두 rule 양화 변수 위의 `VarE`(pull)**,
  그 밖 0개. 번역기는 이 중 일부를 Maude 매칭/계산으로 묶는다(출력 generator).
  이것은 "번역기가 계산한 값 = formal이 추측해야 하는 유일한 값"이라는 증명 의무로
  10·11단계 `check`에서 다룬다. 번역기 쪽 출력 generator 목록과의 기계 비교는 아직 안 함.
