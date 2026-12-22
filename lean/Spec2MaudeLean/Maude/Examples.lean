import Spec2MaudeLean.Maude.Assumptions

/-!
# Small derivations in the Maude semantics

1. Lists with `assoc id: nil`: regrouping and identity, and **two different matches** of
   one pattern (`L1 X L2` against `a b c`), i.e. matching modulo axioms is nondeterministic.
2. A module without axioms
   ```
   op z : -> N . op s : N -> N . op f : N -> N . op c : N -> S .
   eq f(z) = s(z) .
   eq f(X) = X [owise] .
   rl c(X) => c(f(X)) .
   ```
   - the ordinary equation: `f(z) → s(z)`;
   - the `owise` equation: `f(s(z)) → s(z)`, using `Engine.Sound` to know `reduce(s(z))`
     and proving that `f(z)` does not match;
   - a transition: `c(z) ⟶ c(s(z))` (rule, then `reduce`).
-/

namespace Maude.Examples

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Maude

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## 1. Lists modulo `assoc` and `id:` -/

def a : Term := .const "a" "Elt"
def b : Term := .const "b" "Elt"
def c : Term := .const "c" "Elt"
def nil : Term := .const "nil" "List"
def cat (ts : List Term) : Term := .app "__" ts

def ListMod : Module where
  kind := .fmod
  name := "LIST"
  imports := []
  sorts := ["Elt", "List"]
  subsorts := [("Elt", "List")]
  ops := [⟨"a", [], "Elt", [.ctor]⟩, ⟨"b", [], "Elt", [.ctor]⟩, ⟨"c", [], "Elt", [.ctor]⟩,
    ⟨"nil", [], "List", [.ctor]⟩, ⟨"__", ["List", "List"], "List", [.ctor, .assoc, .id nil]⟩]
  mbs := []
  eqs := []
  rls := []

def catDecl : OpDecl := ⟨"__", ["List", "List"], "List", [.ctor, .assoc, .id nil]⟩
theorem catDecl_mem : catDecl ∈ ListMod.ops := by simp [ListMod, catDecl]

theorem elt_list (h : HasSort ListMod t "Elt") : HasSort ListMod t "List" := .sub h (by simp [ListMod])

theorem fits_list (h : HasSort ListMod t "List") : Fits ListMod t "List" :=
  .sort (by simp [isKind]) (by decide) h

theorem inKind_list (h : HasSort ListMod t "List") : InKind ListMod t "List" :=
  .mk h (by simp [baseSort, isKind]; exact .refl)

theorem hasSort_cat2 (h₁ : HasSort ListMod x "List") (h₂ : HasSort ListMod y "List") :
    HasSort ListMod (cat [x, y]) "List" :=
  .app catDecl_mem rfl rfl
    (fun i t r ht hr => by
      match i with
      | 0 => simp [catDecl] at ht hr; subst ht hr; exact fits_list h₁
      | 1 => simp [catDecl] at ht hr; subst ht hr; exact fits_list h₂
      | _ + 2 => simp at ht)
    (by decide)

/-- `assoc` on concrete lists whose elements all have sort `List`. -/
theorem cat_assoc (xs ys zs : List Term) (hk : ∀ t ∈ xs ++ ys ++ zs, HasSort ListMod t "List")
    (hy : 2 ≤ ys.length) (hxz : xs ++ zs ≠ []) :
    AxEq ListMod (cat (xs ++ cat ys :: zs)) (cat (xs ++ ys ++ zs)) :=
  .assoc catDecl_mem rfl (by simp [catDecl]) (fun t ht => inKind_list (hk t ht)) hy hxz

/-- `a (b c) = a b c` -/
theorem assoc_abc : AxEq ListMod (cat [a, cat [b, c]]) (cat [a, b, c]) :=
  cat_assoc [a] [b, c] [] (by
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> exact elt_list .const) (by simp) (by simp)

def pat : Term := cat [.var "L1" "List", .var "X" "Elt", .var "L2" "List"]

/-- First match: `L1 := a, X := b, L2 := c`. -/
example : Match ListMod pat (cat [a, b, c]) [(("L1", "List"), a), (("X", "Elt"), b), (("L2", "List"), c)] := by
  refine ⟨⟨?_, by intro x; simp [pat, cat, Term.vars, Term.varsL]⟩, ?_⟩
  · intro x s t h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩
    · exact fits_list (elt_list .const)
    · exact .sort (by simp [isKind]) (by decide) .const
    · exact fits_list (elt_list .const)
  · simp [pat, cat, Term.subst, Term.substs, Subst.lookup]
    exact .refl

/-- Second match: `L1 := nil, X := a, L2 := b c`. -/
example : Match ListMod pat (cat [a, b, c])
    [(("L1", "List"), nil), (("X", "Elt"), a), (("L2", "List"), cat [b, c])] := by
  have hbc : HasSort ListMod (cat [b, c]) "List" := hasSort_cat2 (elt_list .const) (elt_list .const)
  refine ⟨⟨?_, by intro x; simp [pat, cat, Term.vars, Term.varsL]⟩, ?_⟩
  · intro x s t h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩
    · exact fits_list .const
    · exact .sort (by simp [isKind]) (by decide) .const
    · exact fits_list hbc
  · simp [pat, cat, Term.subst, Term.substs, Subst.lookup]
    -- nil a (b c) = nil a b c = nil (a b c) = a b c
    have hk : ∀ t ∈ [nil, a, b, c], HasSort ListMod t "List" := by
      intro t ht; simp at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact .const
      all_goals exact elt_list .const
    have h₁ := cat_assoc [nil, a] [b, c] [] (by intro t ht; exact hk t (by simpa using ht)) (by simp) (by simp)
    have h₂ := cat_assoc [nil] [a, b, c] [] (by intro t ht; exact hk t (by simpa using ht)) (by simp) (by simp)
    have habc : HasSort ListMod (cat [a, b, c]) "List" := .ax assoc_abc.symm (hasSort_cat2 (elt_list .const) hbc)
    have h₃ : AxEq ListMod (cat [nil, cat [a, b, c]]) (cat [a, b, c]) :=
      .leftId catDecl_mem rfl (.inl (by simp [catDecl])) (inKind_list habc)
    simp [cat] at h₁ h₂
    exact h₁.trans (h₂.symm.trans h₃)

/-! ## 2. Equations with `owise`, and a transition -/

def z : Term := .const "z" "N"
def s (t : Term) : Term := .app "s" [t]
def f (t : Term) : Term := .app "f" [t]
def cc (t : Term) : Term := .app "c" [t]
def X : Term := .var "X" "N"

def eqZ : Stmt := ⟨f z, s z, [], []⟩
def eqOwise : Stmt := ⟨f X, X, [], [.owise]⟩
def rlC : Stmt := ⟨cc X, cc (f X), [], []⟩

def NMod : Module where
  kind := .mod
  name := "N"
  imports := []
  sorts := ["N", "S"]
  subsorts := []
  ops := [⟨"z", [], "N", [.ctor]⟩, ⟨"s", ["N"], "N", [.ctor]⟩, ⟨"f", ["N"], "N", []⟩,
    ⟨"c", ["N"], "S", [.ctor]⟩]
  mbs := []
  eqs := [eqZ, eqOwise]
  rls := [rlC]

theorem noAxiom (hd : d ∈ NMod.ops) (ha : x ∈ d.attrs) (hx : x ≠ .ctor) : False := by
  simp [NMod] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp at ha <;> exact hx ha

/-- Without operator axioms, equality modulo `A` is syntactic equality. -/
theorem axEq_eq : AxEq NMod t u → t = u
  | .refl => rfl
  | .symm h => (axEq_eq h).symm
  | .trans h₁ h₂ => (axEq_eq h₁).trans (axEq_eq h₂)
  | .cong h => by rw [axEq_eq h]
  | .assoc hd _ ha .. => (noAxiom hd ha (by simp)).elim
  | .comm hd _ ha .. => (noAxiom hd ha (by simp)).elim
  | .leftId hd _ (.inl ha) _ | .leftId hd _ (.inr ha) _ => (noAxiom hd ha (by simp)).elim
  | .rightId hd _ (.inl ha) _ | .rightId hd _ (.inr ha) _ => (noAxiom hd ha (by simp)).elim
  | .iter1 hd _ ha _ => (noAxiom hd ha (by simp)).elim
  | .iterSucc hd _ ha _ => (noAxiom hd ha (by simp)).elim

theorem n_fits (t : Term) (h : HasSort NMod t "N") : Fits NMod t "N" := .sort (by simp [isKind]) (by decide) h

theorem hasSort_z : HasSort NMod z "N" := .const

theorem hasSort_s (h : HasSort NMod t "N") : HasSort NMod (s t) "N" :=
  .app (d := ⟨"s", ["N"], "N", [.ctor]⟩) (by simp [NMod]) rfl rfl
    (fun i a r ha hr => by
      match i with
      | 0 => simp [s] at ha hr; subst ha hr; exact n_fits _ h
      | _ + 1 => simp [s] at ha)
    (by decide)

/-- `f(z) → s(z)` by the ordinary equation. -/
theorem eqStep_fz (E : Engine) : EqStep NMod E (f z) (s z) :=
  .top (.ordinary (st := eqZ) (σ := []) (by simp [NMod]) (by simp [IsOwise, eqZ])
    ⟨⟨by simp [SubstOk], by intro x; simp [eqZ, f, z, Term.vars, Term.varsL]⟩, by simp [eqZ, f, z, Term.subst, Term.substs]; exact .refl⟩ .nil)

/-- `t` contains an application of `f`; every equational step needs one. -/
inductive HasF : Term → Prop
  | here {ts : List Term} : HasF (.app "f" ts)
  | under {t : Term} {g : Name} {ts : List Term} (ht : t ∈ ts) (h : HasF t) : HasF (.app g ts)

theorem match_eq (h : Match NMod p t σ) : p.subst σ = t := axEq_eq h.2

theorem eqStep_hasF {E : Engine} (hE : Engine.Sound NMod E) (h : EqStep NMod E t u) : HasF t := by
  induction h with
  | top h =>
    cases h with
    | ordinary he _ hm _ =>
      simp [NMod] at he
      rcases he with rfl | rfl <;> rw [← match_eq hm] <;> exact .here
    | owise he _ _ _ _ _ hm _ =>
      have h := match_eq hm
      simp [NMod] at he
      rcases he with rfl | rfl <;> simp [eqZ, eqOwise, f, Term.subst, Term.substs] at h <;>
        obtain ⟨rfl, -⟩ := h <;> exact .here
  | builtin h =>
    obtain ⟨g, as, d, -, hd, -, hs, -⟩ := hE.builtin_special h
    simp [NMod] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> obtain ⟨_, h⟩ := hs <;> simp at h
  | cong _ ih => exact .under (by simp) ih
  | ax h _ ih => rw [axEq_eq h]; exact ih

theorem canonical_of_noF {E : Engine} (hE : Engine.Sound NMod E) (h : ¬ HasF t) : Canonical NMod E t :=
  fun _ hs => h (eqStep_hasF hE hs)

theorem hasF_app (h : HasF (.app g ts)) : g = "f" ∨ ∃ t ∈ ts, HasF t := by
  cases h with
  | here => exact .inl rfl
  | under ht h => exact .inr ⟨_, ht, h⟩

theorem noF_sz : ¬ HasF (s z) := by
  intro h
  rcases hasF_app h with h | ⟨t, ht, h⟩
  · simp at h
  · simp at ht; subst ht; cases h

theorem noF_csz : ¬ HasF (cc (s z)) := by
  intro h
  rcases hasF_app h with h | ⟨t, ht, h⟩
  · simp at h
  · simp at ht; subst ht; exact noF_sz h

/-- `reduce(s(z)) = s(z)`, from the engine assumptions. -/
theorem red_sz {E : Engine} (hE : Engine.Sound NMod E) : E.red (s z) = some (s z) := by
  obtain ⟨v, hv, hax⟩ := hE.red_complete (.ax .refl) (canonical_of_noF hE noF_sz)
  rw [← axEq_eq hax] at hv
  exact hv

def σX (t : Term) : Subst := [(("X", "N"), t)]

theorem substOk_X (h : HasSort NMod t "N") : SubstOk NMod (σX t) := by
  intro x r u hm
  simp [σX] at hm
  obtain ⟨⟨-, rfl⟩, rfl⟩ := hm
  exact n_fits _ h

/-- `f(s(z)) → s(z)` by the `owise` equation: `f(z)` does not match `f(s(z))`. -/
example {E : Engine} (hE : Engine.Sound NMod E) : EqStep NMod E (f (s z)) (s z) := by
  have hn : ¬ OrdinaryApplies NMod E "f" (.app "f" [s z]) := by
    rintro ⟨st, hst, hno, -, σ, σ', hm, -⟩
    simp [NMod] at hst
    rcases hst with rfl | rfl
    · have := match_eq hm
      simp [eqZ, f, z, s, Term.subst, Term.substs] at this
    · exact hno (by simp [IsOwise, eqOwise])
  have hr : ∀ (i : Nat) a a', [s z][i]? = some a → [s z][i]? = some a' → E.red a = some a' := by
    intro i a a' h₁ h₂
    match i with
    | 0 => simp at h₁ h₂; subst h₁ h₂; exact red_sz hE
    | _ + 1 => simp at h₁
  have hm : Match NMod eqOwise.lhs (.app "f" [s z]) (σX (s z)) :=
    ⟨⟨substOk_X (hasSort_s hasSort_z), by intro x; simp [eqOwise, σX, f, X, Term.vars, Term.varsL]⟩, by simp [eqOwise, σX, f, X, Term.subst, Term.substs, Subst.lookup]; exact .refl⟩
  have h : EqTop NMod E (f (s z)) (eqOwise.rhs.subst (σX (s z))) :=
    .owise (by simp [NMod]) (by simp [IsOwise, eqOwise]) (by simp [eqOwise, f, topOp]) rfl hr hn hm .nil
  simpa [eqOwise, σX, X, Term.subst, Subst.lookup] using EqStep.top h

/-- The transition `c(z) ⟶ c(s(z))`: the rule gives `c(f(z))`, which reduces to `c(s(z))`. -/
example {E : Engine} (hE : Engine.Sound NMod E) : Step NMod E (cc z) (cc (s z)) := by
  have h₁ : RJ NMod E (.one (cc z) (rlC.rhs.subst (σX z))) :=
    .top (by simp [NMod]) ⟨⟨substOk_X hasSort_z, by intro x; simp [rlC, σX, cc, X, Term.vars, Term.varsL]⟩, by simp [rlC, σX, cc, X, Term.subst, Term.substs, Subst.lookup]; exact .refl⟩
      .cond_nil
  have hrhs : rlC.rhs.subst (σX z) = cc (f z) := by
    simp [rlC, σX, cc, f, X, Term.subst, Term.substs, Subst.lookup]
  rw [hrhs] at h₁
  have hstar : EqStar NMod E (cc (f z)) (cc (s z)) :=
    .step (EqStep.cong (f := "c") (xs := []) (ys := []) (eqStep_fz E)) (.ax .refl)
  obtain ⟨v, hv, hax⟩ := hE.red_complete hstar (canonical_of_noF hE noF_csz)
  rw [← axEq_eq hax] at hv
  exact .step h₁ hv

end Maude.Examples
