import Spec2MaudeLean.Formal.FromIL
import Spec2MaudeLean.Formal.Semantics
import Spec2MaudeLean.Maude.Assumptions

/-!
# The goal theorem (step 6 of `PLAN.md`)

What `check` must guarantee when it accepts an IL script `S` and a Maude module `M`.
The checker and the proof are later steps; here only the statement is fixed:

* `Correct S M E O c`: the IL meaning of `S` (formal IL, `Formal/Semantics.lean`, read through
  `toFormal`) and the Maude meaning of `M` (`Maude/Semantics.lean`) agree, through the
  certificate `c` that `check` returns (value encoding and the operator of each
  definition and relation).
* The value encoding is typed (`c.enc τ v t`): the translator's representation depends on the
  type (a `%`-wrapped value such as `uN` is the bare number, so `num 5` and `INJ uN % (5)` are
  both `5`), and it ignores the type annotations of `INJ`/`STR`, which formal reduction
  rewrites (`Step_exp/INJ-ctx1` reduces the annotation, so one IL result has several
  annotated forms). Hence injectivity is up to annotations (`SameVal`), and totality is over
  the declaration-directed values of a type (`ValOf`).
* `CheckSound check`: whenever `check` accepts, `Correct` holds, under the stated
  assumptions only (`Maude/Assumptions.lean` and `ILOracle`).
* `exec_bisim`: for the model-checking driver
  `crl [step] : exec(C) => exec(C2) if Step(C) => C2` (`wasm2maude/modelcheck-runtime.maude`),
  `Correct` makes the encoding a bisimulation between IL `Step` transitions and Maude
  transitions between `exec` states.

"Agree" is set equality of results (`DefCorrect`, `RelCorrect`): every Maude result is an IL
result, and every IL result is a Maude result. So partiality (no result on either side) and
nondeterminism (several results) are preserved.
-/

namespace Goal

open Formal

/-! ## IL side -/

/-- `hint(builtin)` definitions of an IL script (including those inside `rec` groups). -/
def builtinDefs : IL.Script → List Id
  | [] => []
  | .recD ds _ :: rest => builtinDefs ds ++ builtinDefs rest
  | .hintD (.decH x hs) _ :: rest =>
    (if hs.any (·.id == "builtin") then [x] else []) ++ builtinDefs rest
  | _ :: rest => builtinDefs rest

/-- The two parameters of the formal IL semantics: fresh names (`Fresh_id`, builtin in
upstream) and the results of `hint(builtin)` definitions (GAP G4). -/
structure ILOracle (S : IL.Script) where
  fresh : Id → Prop
  bi : Builtins
  /-- There is always a fresh name. -/
  fresh_inf : ∀ xs : List Id, ∃ x, fresh x ∧ x ∉ xs
  /-- The oracle only answers for built-in definitions. -/
  bi_only : ∀ x as v, bi x as v → x ∈ builtinDefs S

/-! ## The certificate -/

/-- How an IL relation is translated (translator `prescan.ml` `relation_policy`). -/
inductive RelMode where
  /-- `Execution` (rules, `hint(k_heatcool)`) or `Compute` (equations): `op(ins) ⟶* out`.
      The first `nIn` components of the relation's tuple are inputs; `resultSort` is the
      Maude sort of results (`SpectecTerminal` for `Step`). -/
  | func (op : Maude.Name) (nIn : Nat) (resultSort : Maude.Name)
  /-- `Check`: a Boolean operator on all components, `op(args) ⟶* true`. -/
  | check (op : Maude.Name)

/-- What `check` returns when it accepts. -/
structure Cert where
  /-- `enc τ v t`: the IL value `v` of type `τ` is represented by the Maude term `t`. -/
  enc : Typ → Exp → Maude.Term → Prop
  /-- The Maude operator of an IL definition and its result sort (a nullary operator is a
      constant `'f.S` in Maude terms). -/
  defOp : Id → Option (Maude.Name × Maude.Name)
  /-- The translation of an IL relation. -/
  relMode : Id → Option RelMode
  /-- The input types of the covered definitions and relations: every well-typed value of
      these types must be represented. -/
  inputTypes : List Typ

/-! ## What "the same behaviour" means -/

open Maude in
/-- The values that Maude can produce from `t`: reduce `t` (equations), then any number of
rule transitions, ending at the representation of a value. This is also what a rewrite
condition `t => P` explores (`RJ.cond_rw`). -/
def MaudeResults (M : Module) (E : Engine) (c : Cert) (τ : Typ) (t : Term) (v : Exp) : Prop :=
  ∃ t₀ w tv, E.red t = some t₀ ∧ RJ M E (.star t₀ w) ∧ c.enc τ v tv ∧ AxEq M w tv

/-- The Maude term of an operator applied to arguments. -/
def callTerm : Maude.Name × Maude.Name → List Maude.Term → Maude.Term
  | (f, s), [] => .const f s
  | (f, _), ts => .app f ts

/-- Encoded argument lists of types `τs` (`All3` alone does not fix the length). -/
def EncAll (c : Cert) (τs : List Typ) (vs : List Exp) (ts : List Maude.Term) : Prop :=
  τs.length = vs.length ∧ vs.length = ts.length ∧ All3 c.enc τs vs ts

/-- The value of an output tuple: one component stands for itself. -/
def outVal : List Exp → Exp
  | [v] => v
  | vs => .tup vs

/-! ## Values of a type -/

/-- Two values that differ at most in the type annotations of `INJ` and `STR`. Formal
reduction rewrites annotations (`Step_exp/INJ-ctx1`, `STR`), so one IL result has several
annotated forms, and the Maude representation keeps none of them. -/
inductive SameVal : Exp → Exp → Prop where
  | num (n : Num) : SameVal (.num n) (.num n)
  | bool (b : Bool) : SameVal (.bool b) (.bool b)
  | text (s : String) : SameVal (.text s) (.text s)
  | tup {vs ws : List Exp} (hl : vs.length = ws.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), SameVal vs[i] ws[i]) :
      SameVal (.tup vs) (.tup ws)
  | inj {e e' : Exp} (t t' : Typ) (m : Mixop) (qp : Option QuantPrems) (h : SameVal e e') :
      SameVal (.inj t m e qp) (.inj t' m e' qp)
  | none : SameVal (.opt none) (.opt none)
  | some {e e' : Exp} (h : SameVal e e') : SameVal (.opt (some e)) (.opt (some e'))
  | list {vs ws : List Exp} (hl : vs.length = ws.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), SameVal vs[i] ws[i]) :
      SameVal (.list vs) (.list ws)
  | str {fs gs : List ExpField} (t t' : Typ) (hl : fs.length = gs.length)
      (ha : ∀ i (h₁ : i < fs.length) (h₂ : i < gs.length), fs[i].a = gs[i].a ∧ fs[i].qp = gs[i].qp)
      (h : ∀ i (h₁ : i < fs.length) (h₂ : i < gs.length), SameVal fs[i].e gs[i].e) :
      SameVal (.str t fs) (.str t' gs)

/-- The values of a type, read off the declarations of the store `S` (non-parametric types
with one instance `INST [] [] deftyp`, built-in types, tuples, iterations). Like `Ok_exp`,
case premises are not checked (`Ok_exp/INJ` checks only the value's own `quantprems`).
`Ok_exp` itself is not used: relating it to the declared cases goes through `Ok_exp/conv`
(`Eq_typ`, a common reduct), which would need confluence of formal type reduction. -/
inductive ValOf (S : Store) : Typ → Exp → Prop where
  | nat (n : ℕ) : ValOf S natT (.num (.nat n))
  | int (i : ℤ) : ValOf S (.op (.num .int)) (.num (.int i))
  | rat (q : ℚ) : ValOf S (.op (.num .rat)) (.num (.rat q))
  | real (r : ℝ) : ValOf S (.op (.num .real)) (.num (.real r))
  | bool (b : Bool) : ValOf S boolT (.bool b)
  | text (s : String) : ValOf S (.op .text) (.text s)
  | list {t : Typ} {vs : List Exp} (h : ∀ v ∈ vs, ValOf S t v) : ValOf S (.iter t .star) (.list vs)
  | plus {t : Typ} {vs : List Exp} (hn : vs ≠ []) (h : ∀ v ∈ vs, ValOf S t v) :
      ValOf S (.iter t .plus) (.list vs)
  | sup {t : Typ} {vs : List Exp} (y : Id) (e : Exp) (h : ∀ v ∈ vs, ValOf S t v) :
      ValOf S (.iter t (.sup y e)) (.list vs)
  | opt {t : Typ} {o : Option Exp} (h : ∀ v ∈ o, ValOf S t v) : ValOf S (.iter t .quest) (.opt o)
  | tup {tbs : List TypBind} {vs : List Exp} (hl : vs.length = tbs.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < tbs.length), ValOf S tbs[i].t vs[i]) :
      ValOf S (.tup tbs) (.tup vs)
  | syn {x : Id} {t : Typ} {v : Exp} (hx : lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t)]⟩)
      (h : ValOf S t v) : ValOf S (.var x []) v
  | inj {x : Id} {tcs : List TypCase} {m : Mixop} {t' : Typ} {qp : QuantPrems} {e : Exp} (t : Typ)
      (hx : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : .mk m (.mk t' qp) ∈ tcs)
      (h : ValOf S t' e) : ValOf S (.var x []) (.inj t m e (some trueqpr))
  | str {x : Id} {tfs : List TypField} {efs : List ExpField} (t : Typ)
      (hx : lookupTyp S x = some ⟨[], [.mk [] [] (.struct tfs)]⟩) (hl : efs.length = tfs.length)
      (ha : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length),
        efs[i].a = tfs[i].a ∧ efs[i].qp = some trueqpr)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), ValOf S tfs[i].tp.t efs[i].e) :
      ValOf S (.var x []) (.str t efs)

section
variable (S : Store) (M : Maude.Module) (E : Maude.Engine) (fr : Id → Prop) (bi : Builtins)
  (c : Cert)

/-- The encoding is a faithful representation of IL values. -/
structure EncOk : Prop where
  val : ∀ {τ v t}, c.enc τ v t → IsVal v
  /-- Functional up to annotations and Maude's axioms. -/
  fn : ∀ {τ v v' t t'}, SameVal v v' → c.enc τ v t → c.enc τ v' t' → Maude.AxEq M t t'
  /-- Injective: different IL values of a type are different Maude values. -/
  inj : ∀ {τ v v' t t'}, c.enc τ v t → c.enc τ v' t' → Maude.AxEq M t t' → SameVal v v'
  /-- Representations are canonical: Maude does not reduce them further. -/
  canon : ∀ {τ v t}, c.enc τ v t → Maude.Canonical M E t
  /-- Total on the input types: every value of these types is represented, so the
      statements below cover all inputs. -/
  total : ∀ {τ v}, τ ∈ c.inputTypes → ValOf S τ v → ∃ t, c.enc τ v t

/-- The parameter types of a definition. -/
def paramTypes (ps : List Param) : List Typ := ps.filterMap fun | .exp _ t => some t | _ => none

/-- A definition `$x` translated to the operator `f`: on represented value arguments (as many
as `$x` has parameters, each of its parameter's type), the Maude results are exactly the IL
results, read at the result type. -/
def DefCorrect (x : Id) (f : Maude.Name × Maude.Name) : Prop :=
  ∃ d, lookupFun S x = some d ∧ (∀ y t, Param.exp y t ∈ d.ps → t ∈ c.inputTypes) ∧
    ∀ vs ts, vs.length = d.ps.length → EncAll c (paramTypes d.ps) vs ts → ∀ v,
      (MaudeResults M E c d.t (callTerm f ts) v ↔ CallEval fr bi S x (vs.map .exp) v)

/-- The component types of a relation's tuple type. -/
def relComps : Typ → List Typ
  | .tup tbs => tbs.map fun | .mk _ t => t
  | t => [t]

/-- The type of the outputs `outVal outs` of a relation with `nIn` inputs. -/
def outTyp (r : RelDef) (nIn : Nat) : Typ :=
  match (relComps r.t).drop nIn with
  | [t] => t
  | ts => .tup (ts.map (.mk "_" ·))

/-- The input types of a relation with mode `m` are covered. -/
def RelInputsCovered (r : RelDef) : RelMode → Prop
  | .func _ nIn _ => ∀ t ∈ (relComps r.t).take nIn, t ∈ c.inputTypes
  | .check _ => ∀ t ∈ relComps r.t, t ∈ c.inputTypes

/-- A relation `x` (declared as `r`) with mode `m`. For `func`, the Maude results of `op(ins)`
are exactly the IL outputs, and every result-sort term Maude reaches is a represented value (no
junk results for a rewrite condition `op(C) => C2` to pick up). -/
def RelCorrect (x : Id) (r : RelDef) : RelMode → Prop
  | .func op nIn rs =>
    (∀ ins ts outs, EncAll c ((relComps r.t).take nIn) ins ts → ins.length = nIn →
      (MaudeResults M E c (outTyp r nIn) (.app op ts) (outVal outs) ↔
        RelHolds fr bi S x [] (.tup (ins ++ outs)))) ∧
    (∀ ins ts t₀ w, EncAll c ((relComps r.t).take nIn) ins ts → ins.length = nIn →
      E.red (.app op ts) = some t₀ → Maude.RJ M E (.star t₀ w) → Maude.HasSort M w rs →
      ∃ v tv, c.enc (outTyp r nIn) v tv ∧ Maude.AxEq M w tv)
  | .check op =>
    ∀ args ts, EncAll c (relComps r.t) args ts →
      (MaudeResults M E c boolT (.app op ts) (.bool true) ↔ RelHolds fr bi S x [] (.tup args))

end

/-- Everything `check` promises for the IL script `S` and the Maude module `M`. -/
structure Correct (S : IL.Script) (M : Maude.Module) (E : Maude.Engine) (O : ILOracle S) (c : Cert) :
    Prop where
  formal : ∃ F, FromIL.script S = .ok F ∧
    let st := FromIL.storeOf F
    EncOk st M E c ∧
    (∀ x f, c.defOp x = some f → x ∉ builtinDefs S → DefCorrect st M E O.fresh O.bi c x f) ∧
    (∀ x m, c.relMode x = some m → ∃ r, lookupRel st x = some r ∧ RelInputsCovered c r m ∧
      RelCorrect st M E O.fresh O.bi c x r m)

/-- Assumptions on the `hint(builtin)` definitions: Maude's implementation
(`translator/builtins/*.maude`) gives the oracle's results. These are tested with the
official test suite, not proved. -/
def BuiltinsAgree (S : IL.Script) (M : Maude.Module) (E : Maude.Engine) (O : ILOracle S) (c : Cert) :
    Prop :=
  ∀ F, FromIL.script S = .ok F →
    ∀ x ∈ builtinDefs S, ∀ f, c.defOp x = some f → DefCorrect (FromIL.storeOf F) M E O.fresh O.bi c x f

/-- **The goal.** `check` is sound if, whenever it accepts, the IL script and the Maude
module behave the same, for every Maude engine and IL oracle that satisfy the assumptions.
Proved for the actual `check` in steps 7–14. -/
def CheckSound (check : IL.Script → Maude.Module → Except String Cert) : Prop :=
  ∀ S M c, check S M = .ok c →
    ∀ (E : Maude.Engine) (O : ILOracle S),
      E.Sound M → Maude.Hooks M E → BuiltinsAgree S M E O c →
      Correct S M E O c

/-! ## Consequence for model checking -/

open Maude in
/-- The driver (checked syntactically): `exec` is a constructor with a frozen argument, no
equation rewrites an `exec` term, the rule `crl [step] : exec(C) => exec(C2) if Step(C) => C2`
is present, and every other rule for `exec` leaves the `exec` states (e.g. `[finished]`). -/
structure DriverShape (M : Module) (exec stepOp rs : Name) : Prop where
  frozen : Frozen M exec 0
  no_eq : ∀ e ∈ M.eqs, topOp e.lhs ≠ some exec
  step_rule : ∃ r ∈ M.rls, ∃ C C2, r.lhs = .app exec [.var C rs] ∧ r.rhs = .app exec [.var C2 rs] ∧
    r.cond = [.rw (.app stepOp [.var C rs]) (.var C2 rs)] ∧ C ≠ C2
  others : ∀ r ∈ M.rls, topOp r.lhs = some exec →
    (∃ C C2, r.lhs = .app exec [.var C rs] ∧ r.rhs = .app exec [.var C2 rs] ∧
      r.cond = [.rw (.app stepOp [.var C rs]) (.var C2 rs)]) ∨ topOp r.rhs ≠ some exec
  /-- No rule applies at the top of an arbitrary term (every left-hand side has an operator). -/
  rules_rooted : ∀ r ∈ M.rls, topOp r.lhs ≠ none
  /-- `exec` is a plain constructor: no built-in, no axioms. -/
  plain : ∀ d ∈ M.ops, d.name = exec → ∀ a ∈ d.attrs, a = .ctor ∨ ∃ ns, a = .frozen ns

open Maude in
/-- With `Correct`, the IL transition system of the relation `step` (states: values of the
configuration type `τ`, `c ⟶ c'` iff `step: c ~> c'` holds) and the Maude transition system on `exec` states are
bisimilar through the encoding: every IL step is matched by one Maude transition and vice
versa. A strong bisimulation preserves every LTL and CTL* property whose atomic
propositions are evaluated on the IL value of a state. Stated here; proved in step 14. -/
def ExecBisim (S : IL.Script) (M : Module) (E : Engine) (O : ILOracle S) (c : Cert)
    (step : Id) (τ : Typ) (exec rs : Name) : Prop :=
  ∀ F, FromIL.script S = .ok F →
    ∀ v t, c.enc τ v t → HasSort M t rs →
      ∀ u, (Step M E (.app exec [t]) (.app exec [u]) ↔
        ∃ v' t', RelHolds O.fresh O.bi (FromIL.storeOf F) step [] (.tup [v, v']) ∧ c.enc τ v' t' ∧
          AxEq M u t')

open Maude in
/-- The model-checking consequence of `Correct` (proof: step 14). -/
theorem exec_bisim (S : IL.Script) (M : Module) (E : Engine) (O : ILOracle S) (c : Cert)
    (step : Id) (τ : Typ) (exec stepOp rs : Name)
    (hc : Correct S M E O c) (hE : E.Sound M)
    (hτ : ∀ F, FromIL.script S = .ok F → ∃ r, lookupRel (FromIL.storeOf F) step = some r ∧
      relComps r.t = [τ, τ])
    (hm : c.relMode step = some (.func stepOp 1 rs)) (hd : DriverShape M exec stepOp rs) :
    ExecBisim S M E O c step τ exec rs := by
  sorry

end Goal
