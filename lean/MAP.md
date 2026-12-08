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
