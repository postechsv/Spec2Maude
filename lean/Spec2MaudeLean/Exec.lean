import Spec2MaudeLean.Goal
import Spec2MaudeLean.Maude.Invariant

/-!
# The driver is a strong bisimulation (step 14 of `PLAN.md`)

`exec_bisim`: for the driver `crl [step] : exec(C) => exec(C2) if Step(C) => C2`, `Correct`
makes "`v` is represented by `t`" a strong bisimulation between the IL transitions
`Step: v ~> v'` and the Maude transitions between `exec` states: one step is matched by
exactly one step, in both directions.

This driver fits the output *without* the optimization hints (`k_heatcool` family), where
`Step(C)` rewrites directly to the next configuration.

The main work is about a plain constructor `g` (`PlainCtor`): modulo the axioms, equational
steps and `reduce`, a term headed by `g` stays headed by `g`, and its arguments change
independently.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Small facts -/

theorem SameKind.trans' {M : Module} (h : SameKind M a b) (h' : SameKind M b c) : SameKind M a c := by
  induction h with
  | refl => exact h'
  | up h _ ih => exact .up h (ih h')
  | down h _ ih => exact .down h (ih h')

theorem EqStar.axL {M : Module} {E : Engine} (h : AxEq M t t') (h' : EqStar M E t' u) : EqStar M E t u := by
  cases h' with
  | ax h₂ => exact .ax (h.trans h₂)
  | step h₂ h₃ => exact .step (.ax h h₂) h₃

theorem Canonical.ax {M : Module} {E : Engine} (h : AxEq M t u) (hc : Canonical M E t) : Canonical M E u :=
  fun _ hs => hc _ (.ax h hs)

theorem EqStar.of_canonical {M : Module} {E : Engine} (hc : Canonical M E t) (h : EqStar M E t u) :
    AxEq M t u := by
  cases h with
  | ax h => exact h
  | step h _ => exact (hc _ h).elim

/-- `reduce` gives equal results on terms equal modulo axioms. -/
theorem red_ax {M : Module} {E : Engine} (hE : E.Sound M) (h : AxEq M t t') (hr : E.red t' = some u) :
    ∃ v, E.red t = some v ∧ AxEq M v u := by
  obtain ⟨v, hv, ha⟩ := hE.red_complete (.axL h (hE.red_sound hr)) (hE.red_canonical hr)
  exact ⟨v, hv, ha.symm⟩

theorem red_canonical_self {M : Module} {E : Engine} (hE : E.Sound M) (hc : Canonical M E t) :
    ∃ v, E.red t = some v ∧ AxEq M t v :=
  hE.red_complete (.ax .refl) hc

theorem star_ax {M : Module} {E : Engine} (h : AxEq M t t') (hs : RJ M E (.star t' w)) :
    ∃ w', RJ M E (.star t w') ∧ AxEq M w' w := by
  cases hs with
  | refl => exact ⟨t, .refl, h⟩
  | trans h₁ h₂ => cases h₁ with
    | step h₁ hr => exact ⟨w, .trans (.step (.ax h h₁) hr) h₂, .refl⟩

/-! ## Plain constructors -/

/-- `t` is the operator (or constant of sort `R`) `g` applied to `as`. -/
def Hd (g R : Name) (t : Term) (as : List Term) : Prop :=
  t = .app g as ∨ (t = .const g R ∧ as = [])

theorem Hd.top (h : Hd g R t as) : topOp t = some g := by
  rcases h with rfl | ⟨rfl, -⟩ <;> rfl

theorem Hd.app (h : Hd g R (.app f bs) as) : f = g ∧ bs = as := by
  rcases h with h | ⟨h, -⟩ <;> simp_all

theorem Hd.subst (h : Hd g R t as) (σ : Subst) : ∃ bs, Hd g R (t.subst σ) bs := by
  rcases h with rfl | ⟨rfl, -⟩
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, .inr ⟨rfl, rfl⟩⟩

/-- `g` is a constructor without axioms, built-in behaviour or equations, and no operator
with an identity element takes arguments of its kind. All fields are decidable tests on the
module. -/
structure PlainCtor (M : Module) (g R : Name) : Prop where
  range : ∀ d ∈ M.ops, d.name = g → d.range = R
  poly : R ≠ "Universal"
  assoc : ∀ d ∈ M.ops, d.name = g → Attr.assoc ∉ d.attrs
  comm : ∀ d ∈ M.ops, d.name = g → Attr.comm ∉ d.attrs
  special : ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d
  idOp : ∀ d ∈ M.ops, ∀ e, Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs →
    d.name ≠ g ∧ ¬ SameKind M R (baseSort (d.domain.headD ""))
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name ≠ g ∧ ∀ n, iterName d.name n ≠ g
  no_eq : ∀ e ∈ M.eqs, topOp e.lhs ≠ some g
  nk : NoKindSub M
  rk : isKind R = false
  mbs : ∀ q ∈ M.mbs, q.AppOf (· ≠ g)

theorem forall₂_refl (M : Module) (as : List Term) : List.Forall₂ (AxEq M) as as := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons .refl ih

theorem forall₂_cong (M : Module) (xs ys : List Term) (h : AxEq M a b) :
    List.Forall₂ (AxEq M) (xs ++ a :: ys) (xs ++ b :: ys) := by
  induction xs with
  | nil => exact .cons h (forall₂_refl M ys)
  | cons x xs ih => exact .cons .refl ih

theorem forall₂_trans {M : Module} : ∀ {as bs cs : List Term},
    List.Forall₂ (AxEq M) as bs → List.Forall₂ (AxEq M) bs cs → List.Forall₂ (AxEq M) as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h t, .cons h' t' => .cons (h.trans h') (forall₂_trans t t')

/-- `t` headed by `g` goes to `u` headed by `g` with equal arguments. -/
def Keeps (M : Module) (g R : Name) (t u : Term) : Prop :=
  ∀ as, Hd g R t as → ∃ bs, Hd g R u bs ∧ List.Forall₂ (AxEq M) as bs

mutual
theorem PlainCtor.axEq {M : Module} (hg : PlainCtor M g R) :
    AxEq M t u → Keeps M g R t u ∧ Keeps M g R u t
  | .refl => ⟨fun as h => ⟨as, h, forall₂_refl M as⟩, fun as h => ⟨as, h, forall₂_refl M as⟩⟩
  | .symm h => (hg.axEq h).symm
  | .trans h₁ h₂ => by
    have i₁ := hg.axEq h₁
    have i₂ := hg.axEq h₂
    refine ⟨fun as h => ?_, fun as h => ?_⟩
    · obtain ⟨bs, hb, e⟩ := i₁.1 as h
      obtain ⟨cs, hc, e'⟩ := i₂.1 bs hb
      exact ⟨cs, hc, forall₂_trans e e'⟩
    · obtain ⟨bs, hb, e⟩ := i₂.2 as h
      obtain ⟨cs, hc, e'⟩ := i₁.2 bs hb
      exact ⟨cs, hc, forall₂_trans e e'⟩
  | .cong h => by
    refine ⟨fun as h' => ?_, fun as h' => ?_⟩ <;> obtain ⟨rfl, rfl⟩ := h'.app
    · exact ⟨_, .inl rfl, forall₂_cong M _ _ h⟩
    · exact ⟨_, .inl rfl, forall₂_cong M _ _ h.symm⟩
  | .assoc hd hn ha _ _ _ => by
    refine ⟨fun as h => ?_, fun as h => ?_⟩ <;> exact (hg.assoc _ hd (hn.trans h.app.1) ha).elim
  | .comm hd hn ha _ _ => by
    refine ⟨fun as h => ?_, fun as h => ?_⟩ <;> exact (hg.comm _ hd (hn.trans h.app.1) ha).elim
  | .leftId (e := e) hd hn he hk => by
    have hi := hg.idOp _ hd e (by tauto)
    exact ⟨fun as h => (hi.1 (hn.trans h.app.1)).elim, fun as h => (hi.2 (hg.inKind hk _ h)).elim⟩
  | .rightId (e := e) hd hn he hk => by
    have hi := hg.idOp _ hd e (by tauto)
    exact ⟨fun as h => (hi.1 (hn.trans h.app.1)).elim, fun as h => (hi.2 (hg.inKind hk _ h)).elim⟩
  | .iter1 hd hn ha _ => by
    have hi := hg.iter _ hd ha
    exact ⟨fun as h => (hi.2 1 (hn ▸ h.app.1)).elim, fun as h => (hi.1 (hn.trans h.app.1)).elim⟩
  | .iterSucc (n := n) hd hn ha _ => by
    have hi := hg.iter _ hd ha
    exact ⟨fun as h => (hi.2 (n + 2) (hn ▸ h.app.1)).elim, fun as h => (hi.1 (hn.trans h.app.1)).elim⟩
theorem PlainCtor.hasSort {M : Module} (hg : PlainCtor M g R) :
    HasSort M t s → ∀ as, Hd g R t as → SameKind M R s
  | .const, as, h => by
    rcases h with h | ⟨h, -⟩
    · cases h
    · cases h; exact .refl
  | .app hd hn _ _ _, as, h => by rw [hg.range _ hd (hn.trans h.app.1)]; exact .refl
  | .poly hd hn _ _ _ hr, as, h => (hg.poly ((hg.range _ hd (hn.trans h.app.1)).symm.trans hr)).elim
  | .sub h' hs, as, h => (hg.hasSort h' as h).trans' (.up hs .refl)
  | .mb hq _, as, h => by
    obtain ⟨f, bs, ht, hf⟩ := hg.mbs _ hq
    rw [ht] at h; exact (hf (Hd.app h).1).elim
  | .ax h' h'', as, h => by
    obtain ⟨bs, hb, -⟩ := (hg.axEq h').1 as h
    exact hg.hasSort h'' bs hb
theorem PlainCtor.inKind {M : Module} (hg : PlainCtor M g R) :
    InKind M t s → ∀ as, Hd g R t as → SameKind M R (baseSort s)
  | .mk h hs, as, h' => by
    have := (hg.hasSort h as h').base hg.nk
    rw [baseSort_sort hg.rk] at this; exact this.trans' hs
end

theorem topOp_subst_hd {p : Term} {σ : Subst} (hr : topOp p ≠ none) (h : Hd g R (p.subst σ) as) :
    topOp p = some g := by
  cases p with
  | var => simp [topOp] at hr
  | const c s => rcases h with h | ⟨h, -⟩ <;> simp_all [Term.subst, topOp]
  | app f bs => simp only [Term.subst] at h; simp [topOp, h.app.1]

/-- An equational step below `g`: exactly one argument steps (up to the axioms). -/
theorem PlainCtor.eqStep {M : Module} {E : Engine} (hE : E.Sound M) (hg : PlainCtor M g R)
    (hr : ∀ e ∈ M.eqs, topOp e.lhs ≠ none) :
    EqStep M E t u → ∀ as, Hd g R t as →
      ∃ bs xs a b ys, Hd g R u bs ∧ List.Forall₂ (AxEq M) as (xs ++ a :: ys) ∧ EqStep M E a b ∧ bs = xs ++ b :: ys
  | .top (.ordinary he _ hm _), as, h => by
    obtain ⟨bs, hb, -⟩ := (hg.axEq hm.2).2 as h
    exact (hg.no_eq _ he (topOp_subst_hd (hr _ he) hb)).elim
  | .top (.owise he _ htop _ _ _ _ _), as, h => (hg.no_eq _ he (h.app.1 ▸ htop)).elim
  | .builtin hb, as, h => by
    obtain ⟨f, cs, d, rfl, hd, hn, hs, -⟩ := hE.builtin_special hb
    exact (hg.special d hd (hn.trans h.app.1) hs).elim
  | .cong (xs := xs) (ys := ys) (a := a) (b := b) h', as, h => by
    obtain ⟨rfl, rfl⟩ := h.app
    exact ⟨_, xs, a, b, ys, .inl rfl, forall₂_refl M _, h', rfl⟩
  | .ax h₁ h₂, as, h => by
    obtain ⟨cs, hc, e⟩ := (hg.axEq h₁).1 as h
    obtain ⟨bs, xs, a, b, ys, hb, e', hs, rfl⟩ := hg.eqStep hE hr h₂ cs hc
    exact ⟨_, xs, a, b, ys, hb, forall₂_trans e e', hs, rfl⟩

theorem PlainCtor.eqStar_hd {M : Module} {E : Engine} (hE : E.Sound M) (hg : PlainCtor M g R)
    (hr : ∀ e ∈ M.eqs, topOp e.lhs ≠ none) (h : EqStar M E t u) :
    ∀ as, Hd g R t as → ∃ bs, Hd g R u bs := by
  induction h with
  | ax h => intro as ha; obtain ⟨bs, hb, -⟩ := (hg.axEq h).1 as ha; exact ⟨bs, hb⟩
  | step h _ ih => intro as ha; obtain ⟨bs, _, _, _, _, hb, -⟩ := hg.eqStep hE hr h as ha; exact ih bs hb

/-- `g` applied to a canonical argument is canonical. -/
theorem PlainCtor.canonical₁ {M : Module} {E : Engine} (hE : E.Sound M) (hg : PlainCtor M g R)
    (hr : ∀ e ∈ M.eqs, topOp e.lhs ≠ none) (hc : Canonical M E a) : Canonical M E (.app g [a]) := by
  intro u h
  obtain ⟨_, xs, a', b, ys, -, e, hs, -⟩ := hg.eqStep hE hr h [a] (.inl rfl)
  have hl : xs = [] ∧ ys = [] := by
    have := e.length_eq; simp at this; constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
  obtain ⟨rfl, rfl⟩ := hl
  cases e with
  | cons h₁ _ => exact hc _ (.ax h₁ hs)

theorem PlainCtor.axEq₁ {M : Module} (hg : PlainCtor M g R) (h : AxEq M (.app g [a]) (.app g [b])) :
    AxEq M a b := by
  obtain ⟨bs, hb, e⟩ := (hg.axEq h).1 [a] (.inl rfl)
  obtain ⟨-, rfl⟩ := hb.app
  cases e with
  | cons h₁ _ => exact h₁

/-! ## Rule applications to a plain constructor with a frozen argument -/

theorem cond_nil_inv {M : Module} {E : Engine} (h : RJ M E (.cond σ [] σ')) : σ' = σ := by
  cases h; rfl

/-- One rewrite condition `l => p`. -/
theorem cond_rw_inv {M : Module} {E : Engine} (h : RJ M E (.cond σ [.rw l p] σ')) :
    ∃ v w θ, E.red (l.subst σ) = some v ∧ RJ M E (.star v w) ∧ Match M (p.subst σ) w θ ∧ σ' = σ ++ θ := by
  cases h with
  | cond_eq hc => simp [Cond.isRw] at hc
  | cond_rw ht hs hm h' => exact ⟨_, _, _, ht, hs, hm, cond_nil_inv h'⟩

/-- A rule applied to `g(a)` (argument frozen) is applied at the top. -/
theorem PlainCtor.rjOne {M : Module} {E : Engine} (hg : PlainCtor M g R) (hf : Frozen M g 0)
    {j : RJudg} (h : RJ M E j) : ∀ t u a, j = .one t u → Hd g R t [a] →
      ∃ r ∈ M.rls, ∃ σ σ' as, (SubstOk M σ ∧ Binds σ r.lhs) ∧ Hd g R (r.lhs.subst σ) as ∧
        List.Forall₂ (AxEq M) as [a] ∧ RJ M E (.cond σ r.cond σ') ∧ u = r.rhs.subst σ' := by
  induction h with
  | top hr hm hc _ =>
    intro t u a hj h; cases hj
    obtain ⟨bs, hb, e⟩ := (hg.axEq hm.2.symm).1 _ h
    refine ⟨_, hr, _, _, bs, hm.1, hb, ?_, hc, rfl⟩
    cases e with
    | cons h₁ h₂ => cases h₂; exact .cons h₁.symm .nil
  | @cong f a' b' xs ys hf' _ _ =>
    intro t u a hj h; cases hj
    obtain ⟨rfl, e⟩ := h.app
    have : xs = [] := by
      have := congrArg List.length e; simp at this; apply List.eq_nil_of_length_eq_zero; omega
    subst this; exact (hf' hf).elim
  | ax h _ ih =>
    intro t u a hj h'; cases hj
    obtain ⟨bs, hb, e⟩ := (hg.axEq h).1 _ h'
    cases e with
    | cons h₁ h₂ =>
      cases h₂
      obtain ⟨r, hr, σ, σ', as, hs, hl, e', hc, hu⟩ := ih _ _ _ rfl hb
      refine ⟨r, hr, σ, σ', as, hs, hl, forall₂_trans e' (.cons h₁.symm .nil), hc, hu⟩
  | _ => intro t u a hj; cases hj

end Maude

namespace Goal

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude

/-! ## Transition systems and bisimulations -/

/-- `R` is a strong bisimulation between the transition relations `s₁` and `s₂`: one step is
matched by one step, in both directions. -/
def Bisimulation {α β : Type*} (R : α → β → Prop) (s₁ : α → α → Prop) (s₂ : β → β → Prop) : Prop :=
  ∀ a b, R a b → (∀ a', s₁ a a' → ∃ b', s₂ b b' ∧ R a' b') ∧ (∀ b', s₂ b b' → ∃ a', s₁ a a' ∧ R a' b')

/-- `crl exec(C) => exec(C2) if Step(C) => C2`. -/
def IsStepRule (exec stepOp rs : Name) (r : Stmt) : Prop :=
  ∃ C C2, C ≠ C2 ∧ r.lhs = .app exec [.var C rs] ∧ r.rhs = .app exec [.var C2 rs] ∧
    r.cond = [.rw (.app stepOp [.var C rs]) (.var C2 rs)]

/-- The driver. All fields are syntactic tests on the module:
the only rule from `exec` to `exec` is `crl exec(C) => exec(C2) if Step(C) => C2`; other rules
for `exec` (e.g. `[finished]`) lead to another plain constructor. -/
structure DriverShape (M : Module) (exec R stepOp rs : Name) : Prop where
  plain : PlainCtor M exec R
  frozen : Frozen M exec 0
  rs_sort : isKind rs = false ∧ rs ≠ "Universal"
  step_rule : ∃ r ∈ M.rls, IsStepRule exec stepOp rs r
  others : ∀ r ∈ M.rls, topOp r.lhs = some exec →
    IsStepRule exec stepOp rs r ∨ ∃ g R' as, g ≠ exec ∧ PlainCtor M g R' ∧ Hd g R' r.rhs as
  /-- Every left-hand side has an operator on top. -/
  rules_rooted : ∀ r ∈ M.rls, topOp r.lhs ≠ none
  eqs_rooted : ∀ e ∈ M.eqs, topOp e.lhs ≠ none

/-- IL transitions between configurations: `step: v ~> v'` holds, and `v'` is a value. -/
def ILStep {S : IL.Script} (O : ILOracle S) (st : Store) (step : Id) (v v' : Exp) : Prop :=
  RelHolds O.fresh O.bi st step [] (.tup [v, v']) ∧ IsVal v'

/-- Maude transitions between `exec` states (what `search` and the model checker explore). -/
def ExecStep (M : Module) (E : Engine) (exec : Name) (s s' : Term) : Prop :=
  Maude.Step M E s s' ∧ topOp s' = some exec

/-- The IL configuration `v`, valid (`P v`), is represented by the state `exec(t)`. -/
def ExecRep (M : Module) (c : Cert) (P : Exp → Prop) (τ : Typ) (exec : Name) (v : Exp) (s : Term) :
    Prop :=
  P v ∧ ∃ t u, c.enc τ v t ∧ s = .app exec [u] ∧ AxEq M u t

section
variable {S : IL.Script} {M : Module} {E : Engine} {O : ILOracle S} {c : Cert} {V : Scope} {st : Store}
  {step : Id} {τ : Typ} {exec R stepOp rs : Name} {r : RelDef}

theorem relTypes (hτ : relComps r.t = [τ, τ]) : (relComps r.t).take 1 = [τ] ∧ outTyp r 1 = τ := by
  simp [outTyp, hτ]

theorem encAll_one {v : Exp} {t : Term} (h : c.enc τ v t) : EncAll c [τ] [v] [t] := by
  refine ⟨rfl, rfl, ?_⟩
  intro i h₁ h₂ h₃
  have : i = 0 := by simp at h₁; omega
  subst this; exact h

/-- **The driver is a strong bisimulation.** If the relation `step` is translated correctly
(`RelCorrect`), the IL transitions `step: v ~> v'` and the Maude transitions between the
states `exec(t)` are strongly bisimilar, through the encoding of valid configurations.
`hV` is type preservation: a step from a valid configuration leads to a valid one. -/
theorem exec_bisim_of_rel (hE : E.Sound M) (hen : EncOk st M E c) (hτ : relComps r.t = [τ, τ])
    (hrel : RelCorrect st M E O.fresh O.bi c V step r (.func stepOp 1 rs))
    (hd : DriverShape M exec R stepOp rs)
    (hV : ∀ v v', V step [v] → ILStep O st step v v' → V step [v']) :
    Bisimulation (ExecRep M c (V step [·]) τ exec) (ILStep O st step) (ExecStep M E exec) := by
  obtain ⟨hres, hjunk, hsort⟩ := hrel
  obtain ⟨h₁, h₂⟩ := relTypes hτ
  rw [h₁, h₂] at hres hjunk
  rw [h₂] at hsort
  rintro v s ⟨hv, t, a, hvt, rfl, hat⟩
  constructor
  · -- an IL step gives a Maude step
    intro v' hs
    obtain ⟨t₀, w, tv, hred, hstar, henc, hw⟩ :=
      (hres [v] [t] [v'] (encAll_one hvt) rfl hv (by simp [hτ]) (by simpa using hs.2)).mpr hs.1
    obtain ⟨rl, hrl, C, C2, hne, hl, hrhs, hcond⟩ := hd.step_rule
    -- the condition on `Step(a)`
    have hax : AxEq M (.app stepOp [a]) (.app stepOp [t]) := .cong (xs := []) (ys := []) hat
    obtain ⟨t₁, hred₁, hax₁⟩ := red_ax hE hax hred
    obtain ⟨w₁, hstar₁, hw₁⟩ := star_ax hax₁ hstar
    have hw' : AxEq M w₁ tv := hw₁.trans hw
    have hcw : Canonical M E w₁ := (hen.canon henc).ax hw'.symm
    have hfit : ∀ {x}, HasSort M x rs → Fits M x rs := fun h => .sort hd.rs_sort.1 hd.rs_sort.2 h
    have hone : RJ M E (.one (.app exec [a]) (.app exec [w₁])) := by
      have := RJ.top (E := E) (t := .app exec [a]) (σ := [((C, rs), a)]) (σ' := [((C, rs), a), ((C2, rs), w₁)]) hrl
        (by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro x s t' h; simp at h; obtain ⟨⟨-, rfl⟩, rfl⟩ := h
            exact hfit (.ax hat (hsort _ _ hvt))
          · intro x; simp [hl, Term.vars, Term.varsL]
          · simp [hl, Term.subst, Term.substs, Subst.lookup]; exact .refl)
        (by
          rw [hcond]
          refine RJ.cond_rw (θ := [((C2, rs), w₁)]) (v := t₁) (w := w₁) ?_ hstar₁ ?_ .cond_nil
          · simpa [Term.subst, Term.substs, Subst.lookup] using hred₁
          · have hs' : (Term.var C2 rs).subst [((C, rs), a)] = .var C2 rs := by
              simp [Term.subst, Subst.lookup, Ne.symm hne]
            rw [hs']
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro x s t' h; simp at h; obtain ⟨⟨-, rfl⟩, rfl⟩ := h
              exact hfit (.ax hw' (hsort _ _ henc))
            · intro x; simp [Term.vars]
            · simp [Term.subst, Subst.lookup]; exact .refl)
      simpa [hrhs, Term.subst, Term.substs, Subst.lookup, Ne.symm hne] using this
    obtain ⟨u, hu, hue⟩ := red_canonical_self hE (hd.plain.canonical₁ hE hd.eqs_rooted hcw)
    obtain ⟨bs, hb, e⟩ := (hd.plain.axEq hue).1 _ (.inl rfl)
    cases e with
    | @cons _ b _ _ hwb e' =>
      cases e'
      rcases hb with rfl | ⟨-, hb⟩
      · exact ⟨_, ⟨.step hone hu, rfl⟩, hV _ _ hv hs, tv, b, henc, rfl, hwb.symm.trans hw'⟩
      · simp at hb
  · -- a Maude step comes from an IL step
    rintro s' ⟨hs, htop⟩
    cases hs with
    | step hone hu =>
      obtain ⟨rl, hrl, σ, σ', as, ⟨hso, hbind⟩, hlhs, has, hcond, rfl⟩ :=
        hd.plain.rjOne hd.frozen hone _ _ a rfl (.inl rfl)
      have hhead := topOp_subst_hd (hd.rules_rooted _ hrl) hlhs
      rcases hd.others _ hrl hhead with ⟨C, C2, hne, hl, hrhs, hc⟩ | ⟨g, R', bs, hge, hg, hrhs⟩
      · -- the step rule
        rw [hc] at hcond
        obtain ⟨t₀, w, θ, hred, hstar, ⟨⟨hθ, hθb⟩, hax⟩, rfl⟩ := cond_rw_inv hcond
        -- `σ` binds `C`, not `C2`; `θ` binds `C2`
        have hC2 : (C2, rs) ∉ σ.map Prod.fst := by
          intro h; have := (hbind _).mp h; simp [hl, Term.vars, Term.varsL] at this; exact hne this.symm
        have hlook : ∀ (σ : Maude.Subst) (x s : Name), (x, s) ∉ σ.map Prod.fst → σ.lookup x s = none := by
          intro σ x s h
          induction σ with
          | nil => rfl
          | cons p σ ih =>
            obtain ⟨⟨y, q⟩, t⟩ := p
            simp only [List.map_cons, List.mem_cons, Prod.mk.injEq, not_or] at h
            rw [Subst.lookup, if_neg h.1, ih h.2]
        have hsome : ∀ (σ : Maude.Subst) (x s : Name), (x, s) ∈ σ.map Prod.fst →
            ∃ t, σ.lookup x s = some t ∧ ((x, s), t) ∈ σ := by
          intro σ x s h
          induction σ with
          | nil => simp at h
          | cons p σ ih =>
            obtain ⟨⟨y, q⟩, t⟩ := p
            rw [Subst.lookup]
            split
            · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact ⟨t, rfl, .head _⟩
            · rename_i he
              simp only [List.map_cons, List.mem_cons, Prod.mk.injEq] at h
              obtain ⟨t', h₁, h₂⟩ := ih (h.resolve_left he)
              exact ⟨t', h₁, .tail _ h₂⟩
        have happ : ∀ (σ θ : Maude.Subst) (x s : Name), σ.lookup x s = none →
            Subst.lookup (σ ++ θ) x s = θ.lookup x s := by
          intro σ θ x s h
          induction σ with
          | nil => rfl
          | cons p σ ih =>
            obtain ⟨⟨y, q⟩, t⟩ := p
            rw [Subst.lookup] at h
            split at h
            · cases h
            · rename_i he; rw [List.cons_append, Subst.lookup, if_neg he, ih h]
        have hn2 := hlook σ C2 rs hC2
        have hpv : (Term.var C2 rs).subst σ = .var C2 rs := by simp [Term.subst, hn2]
        rw [hpv] at hθb hax
        obtain ⟨w₂, hw₂, hmem⟩ := hsome θ C2 rs ((hθb _).mpr (by simp [Term.vars]))
        have hax' : AxEq M w₂ w := by simpa [Term.subst, hw₂] using hax
        have hws : HasSort M w₂ rs := by
          cases hθ _ _ _ hmem with
          | sort _ _ h => exact h
          | kind hk => simp [hd.rs_sort.1] at hk
          | universal => exact (hd.rs_sort.2 rfl).elim
        obtain ⟨a', ha', -⟩ := hsome σ C rs ((hbind _).mpr (by simp [hl, Term.vars, Term.varsL]))
        -- `C` is bound to `a`, up to the axioms
        have haa : AxEq M a' a := by
          rw [hl] at hlhs
          simp only [Term.subst, Term.substs, ha', Option.getD_some] at hlhs
          obtain ⟨-, rfl⟩ := hlhs.app
          cases has with
          | cons h _ => exact h
        have hred' : E.red (.app stepOp [a']) = some t₀ := by
          simpa [Term.subst, Term.substs, ha'] using hred
        have hax0 : AxEq M (.app stepOp [t]) (.app stepOp [a']) :=
          .cong (xs := []) (ys := []) (hat.symm.trans haa.symm)
        obtain ⟨t₁, hred₁, hax₁⟩ := red_ax hE hax0 hred'
        obtain ⟨w₁, hstar₁, hw₁⟩ := star_ax hax₁ hstar
        obtain ⟨v', tv, henc, hwt⟩ := hjunk [v] [t] t₁ w₁ (encAll_one hvt) rfl hv hred₁ hstar₁
          (.ax (hw₁.trans hax'.symm) hws)
        have hval : IsVal v' := hen.val henc
        have hil : ILStep O st step v v' :=
          ⟨(hres [v] [t] [v'] (encAll_one hvt) rfl hv (by simp [hτ]) (by simpa using hval)).mp
            ⟨t₁, w₁, tv, hred₁, hstar₁, henc, hwt⟩, hval⟩
        refine ⟨v', hil, hV _ _ hv hil, ?_⟩
        have hw2t : AxEq M w₂ tv := hax'.trans (hw₁.symm.trans hwt)
        have hrs : rl.rhs.subst (σ ++ θ) = .app exec [w₂] := by
          simp [hrhs, Term.subst, Term.substs, happ σ θ C2 rs hn2, hw₂]
        rw [hrs] at hu
        have hca := hd.plain.canonical₁ hE hd.eqs_rooted ((hen.canon henc).ax hw2t.symm)
        have hfin := EqStar.of_canonical hca (hE.red_sound hu)
        obtain ⟨bs, hb, e⟩ := (hd.plain.axEq hfin).1 _ (.inl rfl)
        cases e with
        | cons h e' =>
          cases e'
          rcases hb with rfl | ⟨-, hb⟩
          · exact ⟨tv, _, henc, rfl, h.symm.trans hw2t⟩
          · simp at hb
      · -- another rule leaves the `exec` states
        obtain ⟨cs, hcs⟩ := hrhs.subst σ'
        obtain ⟨ds, hds⟩ := hg.eqStar_hd hE hd.eqs_rooted (hE.red_sound hu) cs hcs
        rw [hds.top] at htop
        exact (hge (Option.some.inj htop)).elim

/-- **The model-checking consequence of `Correct`**, for every script and module. -/
theorem exec_bisim (hc : Correct S M E O c V) (hE : E.Sound M)
    (hτ : ∀ F, FromIL.script S = .ok F → ∃ r, lookupRel (FromIL.storeOf F) step = some r ∧
      relComps r.t = [τ, τ])
    (hm : c.relMode step = some (.func stepOp 1 rs)) (hd : DriverShape M exec R stepOp rs)
    (hV : ∀ F, FromIL.script S = .ok F → ∀ v v', V step [v] →
      ILStep O (FromIL.storeOf F) step v v' → V step [v']) :
    ∃ F, FromIL.script S = .ok F ∧
      Bisimulation (ExecRep M c (V step [·]) τ exec) (ILStep O (FromIL.storeOf F) step) (ExecStep M E exec) := by
  obtain ⟨F, hF, hen, -, hrel⟩ := hc.formal
  obtain ⟨r, hr, hτ'⟩ := hτ F hF
  obtain ⟨r', hr', -, hcor⟩ := hrel step _ hm
  obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
  exact ⟨F, hF, exec_bisim_of_rel hE hen hτ' hcor hd (hV F hF)⟩

end

end Goal
