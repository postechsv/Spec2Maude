import Spec2MaudeLean.Maude.Ast

/-!
# Maude semantics (step 5 of `PLAN.md`)

What a Maude module means, over the module AST of `Maude/Ast.lean` (a flattened module, so
the prelude is included). Sources: Maude 3.5.1 manual, ch. 4 (functional modules:
§4.4 operator attributes, §4.5.4 `owise`), ch. 6 (system modules), and the logic it
implements: equational logic modulo axioms `A` for equations, rewriting logic for rules.

* `AxEq`: equality modulo the operator axioms `assoc`, `comm`, `id:`/`left id:`/`right id:`,
  and the `iter` notation (`s_^3(t)` is `s_(s_(s_(t)))`). Assoc operators are flattened in
  metaterms (`'__[a, b, c]`), so `assoc` regroups argument lists.
* `HasSort`: sorts from operator declarations and subsorts, closed under `AxEq`.
* `Match p t σ`: `σ` is well-sorted, binds exactly the variables of `p`, and `σ(p) =_A t`. This is the declarative meaning of
  matching modulo axioms; there may be several matches (e.g. for list patterns).
* Equations step by `EqStep` (any position, modulo `A`); conditions `t = t'`, `p := t`,
  `t : s` are evaluated on canonical forms.
* Rules step by `RJ.one` (any position not under a `frozen` argument, modulo `A`); a Maude
  transition `RJ.step` is one rule application followed by equational reduction.

**Why `Engine.red` is a parameter.** `owise` (manual §4.5.4: an `owise` equation for `f`
applies only if no other equation for `f` applies) and `=/=` refer to the *failure* of
equational reduction, a negative occurrence that an inductive definition cannot contain.
Following the manual's own construction, conditions and `owise` are evaluated with Maude's
reduction function `red` (canonical forms), and `Assumptions.lean` states what `red` must
satisfy: its results are canonical forms of `EqStep` defined with `red` itself, and they are
unique modulo `A` (Church–Rosser and termination). Built-in operators (`special` hooks,
e.g. `_+_` on `Nat`, `_==_`) are C++ code in Maude; their steps are the relation
`Engine.builtin`, also constrained in `Assumptions.lean`.

Membership axioms (`mb t : s if C`) give sorts, and sorts occur in `AxEq` and `Match`, on which
reduction is built; `C` in turn is evaluated by reduction. So, like `red`, "`C` holds" is a
parameter (`Mbs`), whose meaning is an assumption in `Assumptions.lean`.

Not modelled: `idem`, `nonexec`, `frozen` on `assoc` operators,
`owise` equations for operators with a `strat` attribute, overloads of one kind with
different axioms, overloads with different `frozen`/`strat`; `lake exe maude-fragment` checks
that the real modules use none of these. `memo` and `format`/`prec`/`gather` do not change
results. Kind-level (error) terms have no sort here, so a variable of a kind `[S]` matches
only well-sorted terms of that kind.
-/

namespace Maude

/-! ## Substitutions -/

/-- A substitution maps a variable `(name, sort)` to a term. -/
abbrev Subst := List ((Name × Name) × Term)

def Subst.lookup (σ : Subst) (x s : Name) : Option Term :=
  match σ with
  | [] => none
  | ((y, r), t) :: σ => if x = y ∧ s = r then some t else Subst.lookup σ x s

mutual
def Term.subst (σ : Subst) : Term → Term
  | .var x s => (σ.lookup x s).getD (.var x s)
  | .const c s => .const c s
  | .app f as => .app f (Term.substs σ as)
def Term.substs (σ : Subst) : List Term → List Term
  | [] => []
  | t :: ts => t.subst σ :: Term.substs σ ts
end

theorem Term.substs_eq_map (σ : Subst) (ts : List Term) : Term.substs σ ts = ts.map (·.subst σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.substs, ih]

/-! ## Signature facts -/

def isKind (s : Name) : Bool := s.startsWith "["

/-- The sorts listed in a kind name `[A,B]`. -/
def kindSorts (k : Name) : List Name :=
  let cs := (k.toList.drop 1).dropLast
  (cs.splitOn ',').map String.ofList

/-- Some declaration of `f` has attribute `a`. Used only for `frozen`, whose overloads must
agree (checked on the real modules by `lake exe maude-fragment`); the equational axioms are
looked up per declaration and kind in `AxEq`. -/
def HasAttr (M : Module) (f : Name) (a : Attr) : Prop := ∃ d ∈ M.ops, d.name = f ∧ a ∈ d.attrs

/-- The sort that names a kind: `baseSort "[A,B]" = "A"`, `baseSort "A" = "A"`. -/
def baseSort (s : Name) : Name := if isKind s then (kindSorts s).headD s else s

def IsSpecial (d : OpDecl) : Prop := ∃ hs, Attr.special hs ∈ d.attrs

/-- Argument position `i` (from 0) of `f` is frozen: rules do not rewrite below it. -/
def Frozen (M : Module) (f : Name) (i : Nat) : Prop := ∃ ns, HasAttr M f (.frozen ns) ∧ i + 1 ∈ ns

/-- `iterName f n` is Maude's name for `n` nested applications of an `iter` operator `f`. -/
def iterName (f : Name) (n : Nat) : Name := f ++ "^" ++ toString n

inductive SubsortStar (M : Module) : Name → Name → Prop
  | refl : SubsortStar M s s
  | step (h : (s, s') ∈ M.subsorts) (h' : SubsortStar M s' s'') : SubsortStar M s s''

inductive SameKind (M : Module) : Name → Name → Prop
  | refl : SameKind M s s
  | up (h : (s, s') ∈ M.subsorts) (h' : SameKind M s' s'') : SameKind M s s''
  | down (h : (s', s) ∈ M.subsorts) (h' : SameKind M s' s'') : SameKind M s s''

/-- The sorts of the subsort declarations are no kinds. -/
def NoKindSub (M : Module) : Prop := ∀ p ∈ M.subsorts, isKind p.1 = false ∧ isKind p.2 = false

theorem baseSort_sort {s : Name} (h : isKind s = false) : baseSort s = s := by simp [baseSort, h]

theorem SameKind.base {M : Module} (hn : NoKindSub M) {s s' : Name} (h : SameKind M s s') : SameKind M (baseSort s) (baseSort s') := by
  induction h with
  | refl => exact .refl
  | up h _ ih => have := hn _ h; rw [baseSort_sort this.2] at ih; rw [baseSort_sort this.1]; exact .up h ih
  | down h _ ih => have := hn _ h; rw [baseSort_sort this.1] at ih; rw [baseSort_sort this.2]; exact .down h ih

/-! ## Equality modulo axioms

From here on, metavariables in constructors are implicit (as in `Formal/Semantics.lean`). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-
`AxEq`, `HasSort`, `Fits`, `InKind` are mutually inductive: an axiom of an overloaded operator
applies only to arguments in the kind of the declaration that has it (Maude's `_+_` is
`assoc comm` on `Nat` but not on `Float`), and sorts are closed under the axioms.
-/
/-- `holds M q σ`: the membership axiom `q` applies with the substitution `σ`. -/
class Mbs where
  holds : Module → Mb → Subst → Prop

variable [Mbs]

mutual
inductive AxEq (M : Module) : Term → Term → Prop
  | refl : AxEq M t t
  | symm (h : AxEq M t u) : AxEq M u t
  | trans (h₁ : AxEq M t u) (h₂ : AxEq M u v) : AxEq M t v
  | cong (h : AxEq M a b) : AxEq M (.app f (xs ++ a :: ys)) (.app f (xs ++ b :: ys))
  /-- `assoc`: an inner application of `f` among the arguments of `f` is flattened. -/
  | assoc (hd : d ∈ M.ops) (hn : d.name = f) (ha : Attr.assoc ∈ d.attrs)
      (hk : ∀ t ∈ xs ++ ys ++ zs, InKind M t (d.domain.headD ""))
      (hy : 2 ≤ ys.length) (hxz : xs ++ zs ≠ []) :
      AxEq M (.app f (xs ++ .app f ys :: zs)) (.app f (xs ++ ys ++ zs))
  | comm (hd : d ∈ M.ops) (hn : d.name = f) (ha : Attr.comm ∈ d.attrs)
      (ha' : InKind M a (d.domain.headD "")) (hb : InKind M b (d.domain.headD "")) :
      AxEq M (.app f [a, b]) (.app f [b, a])
  | leftId (hd : d ∈ M.ops) (hn : d.name = f) (he : Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs)
      (hk : InKind M a (d.domain.headD "")) : AxEq M (.app f [e, a]) a
  | rightId (hd : d ∈ M.ops) (hn : d.name = f) (he : Attr.id e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs)
      (hk : InKind M a (d.domain.headD "")) : AxEq M (.app f [a, e]) a
  | iter1 (hd : d ∈ M.ops) (hn : d.name = f) (ha : Attr.iter ∈ d.attrs)
      (hk : InKind M t (d.domain.headD "")) : AxEq M (.app (iterName f 1) [t]) (.app f [t])
  | iterSucc (hd : d ∈ M.ops) (hn : d.name = f) (ha : Attr.iter ∈ d.attrs)
      (hk : InKind M t (d.domain.headD "")) :
      AxEq M (.app (iterName f (n + 2)) [t]) (.app f [.app (iterName f (n + 1)) [t]])
inductive HasSort (M : Module) : Term → Name → Prop
  | const : HasSort M (.const c s) s
  | app (hd : d ∈ M.ops) (hn : d.name = f) (hl : as.length = d.domain.length)
      (h : ∀ (i : Nat) a s, as[i]? = some a → d.domain[i]? = some s → Fits M a s)
      (hr : d.range ≠ "Universal") :
      HasSort M (.app f as) d.range
  /-- Polymorphic operators (`if_then_else_fi`): the result has the sort shared by the
      arguments at `Universal` positions. -/
  | poly (hd : d ∈ M.ops) (hn : d.name = f) (hl : as.length = d.domain.length)
      (h : ∀ (i : Nat) a s', as[i]? = some a → d.domain[i]? = some s' → s' ≠ "Universal" → Fits M a s')
      (hu : ∀ (i : Nat) a, as[i]? = some a → d.domain[i]? = some "Universal" → HasSort M a s)
      (hr : d.range = "Universal") :
      HasSort M (.app f as) s
  | sub (h : HasSort M t s) (hs : (s, s') ∈ M.subsorts) : HasSort M t s'
  | mb (hq : q ∈ M.mbs) (h : Mbs.holds M q σ) : HasSort M (q.term.subst σ) q.sort
  | ax (h : AxEq M t u) (h' : HasSort M u s) : HasSort M t s
/-- A term fits a declared argument or variable sort: a sort, a kind `[...]`, or `Universal`. -/
inductive Fits (M : Module) : Term → Name → Prop
  | sort (hk : isKind s = false) (hu : s ≠ "Universal") (h : HasSort M t s) : Fits M t s
  | kind (hk : isKind k = true) (h₀ : s₀ ∈ kindSorts k) (h : HasSort M t s) (hs : SameKind M (baseSort s) s₀) :
      Fits M t k
  | universal : Fits M t "Universal"
/-- `t` has a sort in the kind of the sort or kind `s`. An operator may be declared with a kind as
its range (`op _[_] : [L] [Nat] -> [L]`); its terms are in this kind (`baseSort s'`), and Maude
applies the axioms of the kind to them. -/
inductive InKind (M : Module) : Term → Name → Prop
  | mk (h : HasSort M t s') (hs : SameKind M (baseSort s') (baseSort s)) : InKind M t s
end

/-- The membership axiom `q` is about an operator that satisfies `P`. -/
def Mb.AppOf (P : Name → Prop) (q : Mb) : Prop := ∃ f as, q.term = .app f as ∧ P f

def Mb.appB (p : Name → Bool) (q : Mb) : Bool :=
  match q.term with | .app f _ => p f | _ => false

omit [Mbs] in
theorem Mb.appB_sound {p : Name → Bool} {q : Mb} (h : q.appB p = true) : q.AppOf (p · = true) := by
  unfold Mb.appB at h
  split at h
  · rename_i f as ht; exact ⟨f, as, ht, h⟩
  · cases h

/-! ## Matching -/

def SubstOk (M : Module) (σ : Subst) : Prop := ∀ x s t, ((x, s), t) ∈ σ → Fits M t s

mutual
/-- The variables of a term. -/
def Term.vars : Term → List (Name × Name)
  | .var x s => [(x, s)]
  | .const .. => []
  | .app _ as => Term.varsL as
def Term.varsL : List Term → List (Name × Name)
  | [] => []
  | t :: ts => t.vars ++ Term.varsL ts
end

/-- `σ` binds exactly the variables of the pattern `p`, as Maude's matcher does. Without
this, a "match" could bind a variable that is not in the pattern (e.g. the `C2` of
`exec(C) => exec(C2) if Step(C) => C2` while matching `exec(C)`), or leave one unbound. -/
def Binds (σ : Subst) (p : Term) : Prop := ∀ x, x ∈ σ.map Prod.fst ↔ x ∈ p.vars

/-- `σ` matches the pattern `p` against `t` modulo axioms. -/
def Match (M : Module) (p t : Term) (σ : Subst) : Prop :=
  (SubstOk M σ ∧ Binds σ p) ∧ AxEq M (p.subst σ) t

/-! ## Equations -/

/-- Maude's reduction to canonical form (`none`: no result, e.g. non-termination) and its
built-in (`special`) operator steps. Constrained in `Assumptions.lean`. -/
structure Engine where
  red : Term → Option Term
  builtin : Term → Term → Prop

/-- Conditions of equations, evaluated on canonical forms; `p := t` extends the substitution. -/
inductive CondE (M : Module) (E : Engine) : Subst → List Cond → Subst → Prop
  | nil : CondE M E σ [] σ
  | eq (hl : E.red (l.subst σ) = some v) (hr : E.red (r.subst σ) = some w) (h : AxEq M v w)
      (h' : CondE M E σ cs σ') : CondE M E σ (.eq l r :: cs) σ'
  | match_ (ht : E.red (t.subst σ) = some v) (hm : Match M (p.subst σ) v θ)
      (h' : CondE M E (σ ++ θ) cs σ') : CondE M E σ (.match_ p t :: cs) σ'
  | mem (ht : E.red (t.subst σ) = some v) (h : HasSort M v s)
      (h' : CondE M E σ cs σ') : CondE M E σ (.mem t s :: cs) σ'

def IsOwise (st : Stmt) : Prop := Attr.owise ∈ st.attrs

def topOp : Term → Option Name
  | .app f _ => some f
  | .const c _ => some c
  | .var .. => none

/-- An ordinary (non-`owise`) equation for `f` applies to `t` at the top. -/
def OrdinaryApplies (M : Module) (E : Engine) (f : Name) (t : Term) : Prop :=
  ∃ st ∈ M.eqs, ¬ IsOwise st ∧ topOp st.lhs = some f ∧
    ∃ σ σ', Match M st.lhs t σ ∧ CondE M E σ st.cond σ'

/-- One equation applied at the top of a term. -/
inductive EqTop (M : Module) (E : Engine) : Term → Term → Prop
  | ordinary (he : st ∈ M.eqs) (ho : ¬ IsOwise st) (hm : Match M st.lhs t σ)
      (hc : CondE M E σ st.cond σ') : EqTop M E t (st.rhs.subst σ')
  /-- Manual §4.5.4: `f(y*) = t' if enabled_f(y*) =/= true /\ enabled_f(v*) := enabled_f(y*) /\ C'`.
      The equation is one for `f` (its left-hand side has `f` on top); the arguments are
      first reduced (`as'`); no ordinary equation for `f` applies to `f(as')`; the `owise`
      equation's left-hand side matches `f(as')`. -/
  | owise (he : st ∈ M.eqs) (ho : IsOwise st) (htop : topOp st.lhs = some f)
      (hl : as.length = as'.length)
      (hr : ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → E.red a = some a')
      (hn : ¬ OrdinaryApplies M E f (.app f as'))
      (hm : Match M st.lhs (.app f as') σ) (hc : CondE M E σ st.cond σ') :
      EqTop M E (.app f as) (st.rhs.subst σ')

/-- One equational step anywhere in a term, modulo axioms. -/
inductive EqStep (M : Module) (E : Engine) : Term → Term → Prop
  | top (h : EqTop M E t u) : EqStep M E t u
  | builtin (h : E.builtin t u) : EqStep M E t u
  | cong (h : EqStep M E a b) : EqStep M E (.app f (xs ++ a :: ys)) (.app f (xs ++ b :: ys))
  | ax (h : AxEq M t t') (h' : EqStep M E t' u) : EqStep M E t u

inductive EqStar (M : Module) (E : Engine) : Term → Term → Prop
  | ax (h : AxEq M t u) : EqStar M E t u
  | step (h : EqStep M E t t') (h' : EqStar M E t' u) : EqStar M E t u

def Canonical (M : Module) (E : Engine) (t : Term) : Prop := ∀ u, ¬ EqStep M E t u

/-! ## Rules -/

def Cond.isRw : Cond → Bool
  | .rw .. => true
  | _ => false

inductive RJudg where
  /-- one rule application, before equational reduction -/
  | one (t u : Term)
  /-- a Maude transition: one rule application, then reduction to canonical form -/
  | step (t u : Term)
  | star (t u : Term)
  /-- rule conditions, which may contain rewrite conditions `t => p` -/
  | cond (σ : Subst) (cs : List Cond) (σ' : Subst)

inductive RJ (M : Module) (E : Engine) : RJudg → Prop
  | top (hr : r ∈ M.rls) (hm : Match M r.lhs t σ) (hc : RJ M E (.cond σ r.cond σ')) :
      RJ M E (.one t (r.rhs.subst σ'))
  | cong (hf : ¬ Frozen M f xs.length) (h : RJ M E (.one a b)) :
      RJ M E (.one (.app f (xs ++ a :: ys)) (.app f (xs ++ b :: ys)))
  | ax (h : AxEq M t t') (h' : RJ M E (.one t' u)) : RJ M E (.one t u)
  | step (h : RJ M E (.one t t')) (hr : E.red t' = some u) : RJ M E (.step t u)
  | refl : RJ M E (.star t t)
  | trans (h : RJ M E (.step t t')) (h' : RJ M E (.star t' u)) : RJ M E (.star t u)
  | cond_nil : RJ M E (.cond σ [] σ)
  | cond_eq (hc : c.isRw = false) (h : CondE M E σ [c] σ'') (h' : RJ M E (.cond σ'' cs σ')) :
      RJ M E (.cond σ (c :: cs) σ')
  /-- `t => p`: the canonical form of `t` rewrites in zero or more transitions to a term
      that `p` matches (manual §6.3). -/
  | cond_rw (ht : E.red (t.subst σ) = some v) (hs : RJ M E (.star v w))
      (hm : Match M (p.subst σ) w θ) (h' : RJ M E (.cond (σ ++ θ) cs σ')) :
      RJ M E (.cond σ (.rw t p :: cs) σ')

/-- A Maude transition `t ⟶ u` (what `rewrite`, `search` and the model checker explore). -/
def Step (M : Module) (E : Engine) (t u : Term) : Prop := RJ M E (.step t u)

end Maude
