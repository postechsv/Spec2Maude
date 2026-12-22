# Spec2MaudeLean

Lean 4 translation validation for Spec2Maude: a checker over SpecTec IL and the
generated Maude module, with a soundness proof. Plan and scope: [PLAN.md](PLAN.md).

```bash
cd lean
lake exe cache get   # Mathlib build cache
lake build
./scripts/check-il-import.sh     # step 2: dump Wasm IL (bin/il2json.exe), import, compare
./scripts/check-maude-import.sh  # step 3: export Maude metamodules, import, compare (MAUDE=path/to/maude)
./scripts/check-formal-rules.sh  # step 4: upstream formal IL rule names vs `Formal.Holds` constructors
lake exe il-to-formal data/wasm-3.0.il.json  # step 4: `toFormal` on Wasm IL (after step 2's dump)
lake exe maude-fragment data/wasm-3.0.maude.txt  # step 5: the Maude module is inside the modelled fragment
lake exe tv-check data/wasm-3.0.il.json data/wasm-3.0.maude.txt  # steps 7-8: run `check`, list encoded types and accepted definitions
./scripts/check-hintfree.sh      # translate without optimization hints, export, check the driver
```

- `Spec2MaudeLean/IL/Ast.lean`: `spectec/lib/il/ast.ml` in Lean.
- `Spec2MaudeLean/IL/Json.lean`: importer for `bin/il2json.exe` output (`data/`, not committed).
- `Spec2MaudeLean/IL/Inventory.lean`, `JsonOut.lean`, `Tools/`: import checks.
- `Spec2MaudeLean/Maude/Meta.lean`: reader for Maude's printed metaterms
  (`set print mixfix off`, `set print flat on`).
- `Spec2MaudeLean/Maude/Ast.lean`: Maude modules (sorts, ops, eqs, rules, attributes).
- `Spec2MaudeLean/Maude/Import.lean`: metaterm ↔ `Maude.Module`.
- `scripts/export-maude.sh`: loads `translator/backend/main*.maude` and prints
  `upModule`/`upView` of every added module and view, plus the flattened
  `WASM-BUILTINS`, to `data/wasm-VERSION.maude.txt`.
- `Spec2MaudeLean/Formal/`: upstream formal IL (`upstream/il-semantics/`) in Lean —
  `Syntax`, `Prelim` (aux, env, primitives), `Subst` (`SubstR`), `Semantics` (`Holds`:
  reduction, typing, `Ok_subst`), `FromIL` (`toFormal`: `IL.Ast` → formal syntax),
  `Examples` (small derivations). Deviations from upstream: `MAP.md` §9.
- `Tools/FormalRules.lean`, `Tools/IlToFormal.lean`: step-4 checks.
- `Spec2MaudeLean/Maude/Semantics.lean`: Maude semantics (equality modulo axioms, sorts,
  matching, equations with `owise`, rules, transitions); `Assumptions.lean`: everything
  assumed about Maude (`reduce`, built-ins); `Examples.lean`: small derivations.
- `Tools/MaudeFragment.lean`: step-5 fragment check and the list of built-ins in use.
- `Spec2MaudeLean/Goal.lean`: the goal theorem statement (`Correct`, `CheckSound`).
- `Spec2MaudeLean/Exec.lean`: `exec_bisim`: `Correct` makes IL `Step` and the driver
  `exec(C) => exec(C2) if Step(C) => C2` strongly bisimilar. `ExecCheck.lean`,
  `Tools/DriverCheck.lean`: a proved-sound test of its assumptions on a real module.
- `Spec2MaudeLean/RelIL.lean`: a formal IL relation instance holds iff a rule instance has
  premises that all hold (`relHolds_sound`, `relHolds_complete`); when an `otherwise`
  premise holds (`premOk_otherwise`).
- `Spec2MaudeLean/RelRules.lean`, `RelRulesCheck.lean`: `RelCorrect` follows from the
  correctness of each rule (`relCorrect_of_rules`); `reqB` tests its module conditions.
- `Spec2MaudeLean/SubstEx.lean`: substitution always has a result (`subst_ex`).
- `Spec2MaudeLean/RelClosed.lean`: rules without variables and premises are translated
  correctly (`closedB_correct`).
- `Spec2MaudeLean/RelEv.lean`, `View.lean`, `IlDen.lean`: values of IL expressions; the elements
  of a `__` sequence.
- `Spec2MaudeLean/Rule*.lean`: rules with variables and conditions that call no function.
  `RuleTr`: an IL expression and its Maude term; `RuleTh`: both directions for one rule
  (`rule_sound`, `rule_completeW`); `RulePu`, `RuleBi`: the conditions; `RuleSo`, `RuleNa`: tests
  on the module; `RuleEq`, `RuleCk`, `RuleCb`: the tests on a rule; `RuleCr`: `checked_rule`, a rule
  that passes `ruleC` is translated correctly. `tv-check` counts these rules and says which ones
  have a condition in the IL → Maude direction (see `PLAN.md`, H6c-1).
- `Spec2MaudeLean/Semi.lean`: `S ; F` has equal arguments when it is equal, although `_;_` is
  also the concatenation of record fields.
- `Spec2MaudeLean/Fun*.lean`: definitions with one clause, without premises, whose body reads a
  component of the arguments. `FunPat`, `FunMa`, `FunSd`, `FunCa`: calls in the IL; `FunRo`, `FunRd`:
  values of one type have the same field order; `FunDo`, `FunIx`, `FunSk`, `FunAt`, `FunBd`: the
  Maude side; `FunFn`: `fun_correct`, both directions; `FunCb`: the tests and `checked_fun`.
  `tv-check` lists these definitions as `PROVED` (see `PLAN.md`, H7).
- `scripts/check-otherwise.py`: the `otherwise` rules of an IL dump are not circular.
- `Spec2MaudeLean/Maude/Invariant.lean`: invariants of equality modulo axioms (operator
  counts), canonicity of natural number literals, no rule steps from them.
- `Spec2MaudeLean/Maude/Obs.lean`: a normal form `obs` of terms modulo `assoc`/`comm`/`id:`/
  `iter` (by operator name) and `axEq_obs`: equal modulo the axioms → equal `obs`.
- `Spec2MaudeLean/Encode.lean`: the value encoding `Enc R mo τ v t` over a representation
  table `R`, and `encOk` (functional up to annotations, injective modulo the axioms, canonical,
  total on the covered types).
- `Spec2MaudeLean/DefIL.lean`: IL side of closed definitions (`CLAUSE [] p* => r`, no
  quantifiers or premises): `callEval_sound`, `callEval_complete`.
- `Spec2MaudeLean/DefMaude.lean`: Maude side: `closed_correct` (a matching clause reduces by its
  equation; no matching clause → no equation applies).
- `Spec2MaudeLean/Check.lean`: the table (`table`, `cover`, `encOkB`), `check` for closed
  definitions ↔ `eq f(P*) = R .` (`closedEntry`), and `check_sound : CheckSound check`
  (no `sorry`); `Tools/TvCheck.lean` runs it.
