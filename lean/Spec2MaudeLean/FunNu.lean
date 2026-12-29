import Spec2MaudeLean.FunCs

/-!
# Numbers in bodies (step H7 of `PLAN.md`)

`NuT k e P`: `P` is the translation of the number `e : k` (`nat` or `int`): literals, readings, calls of closed definitions,
the conversions `_:_<:>_`, `_-_` and `_^_`. `nu_eval`: both have the same value, or `e` has none and `P` is stuck (`NSt`).
A native operator does not compute on a stuck argument (`Hooks.num_only`), and `int → nat` is stuck on a negative number.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

def convN : Name := "_:_<:>_"
def tyT : NumTyp → Term
  | .nat => .const "nat" "SpectecType"
  | .int => .const "int" "SpectecType"
  | .rat => .const "rat" "SpectecType"
  | .real => .const "real" "SpectecType"

/-! ## What is needed of the module -/

def isDivT : Term → Bool | .app "_/_" _ => true | _ => false
def geZ (X s : Name) : Cond := .eq (.app "_>=_" [.var X s, .const "0" "Zero"]) trueT

/-- `eq X : nat <:> int = X`. -/
def n2iB (q : Stmt) : Bool := match q.lhs with
  | .app f [.var X s, a, b] => f == convN && s == "Nat" && tEq a (tyT .nat) && tEq b (tyT .int) && tEq q.rhs (.var X s) && q.cond.isEmpty && !q.attrs.any Check.isOwiseB
  | _ => false
def condGe (X s : Name) : List Cond → Bool
  | [.eq l r] => tEq l (.app "_>=_" [.var X s, .const "0" "Zero"]) && tEq r trueT
  | _ => false
/-- `ceq X : int <:> nat = X if X >= 0`. -/
def i2nB (q : Stmt) : Bool := match q.lhs with
  | .app f [.var X s, a, b] => f == convN && s == "Int" && tEq a (tyT .int) && tEq b (tyT .nat) && tEq q.rhs (.var X s) && condGe X s q.cond && !q.attrs.any Check.isOwiseB
  | _ => false
def convEqB (q : Stmt) : Bool := match q.lhs with
  | .app _ [.var _ s, .const c₁ _, .const c₂ _] => !isKind s && s != "Universal" && ((c₁ != "int" || c₂ != "nat") || i2nB q)
  | _ => false
def arOps : List Name := ["_-_", "_^_", "_<_", "_<=_", "_rem_", "_>_", "_>=_"]
/-- Operators that occur in no value and in no stuck number. -/
def gone : List Name := ["_/_", "_xor_", "_and_"]

/-- `-_` stays when its argument is no literal and no fraction. -/
def negB (M : Module) : Bool :=
  freeOpNB M "-_" (fun _ => false) && !(Check.rlHeads M).contains "-_" &&
    (M.ops.all fun d => d.name != "-_" || isKind d.range || d.domain.all fun s => !isKind s && s != "Universal") &&
    M.eqs.all fun q => decide (topOp q.lhs ≠ some "-_") || match q.lhs with | .app _ [p] => isDivT p | _ => false

def nuTests (M : Module) (R : Rep) : List (String × Bool) :=
  [("ar", arOps.all fun f => freeOpNB M f (fun _ => false) && Check.posOkB M f && !R.encName f && !(Check.rlHeads M).contains f &&
      (M.ops.all fun d => d.name != f || isKind d.range || d.domain.all fun s => !isKind s && s != "Universal") &&
      M.eqs.all fun q => decide (topOp q.lhs ≠ some f) || match q.lhs with | .app _ [p, q] => isDivT p || isDivT q | _ => false),
   ("conv", freeOpB M convN (fun _ => false) && Check.posOkB M convN && !R.encName convN && !(Check.rlHeads M).contains convN &&
      (M.ops.all fun d => d.name != convN || isKind d.range) && M.eqs.all fun q => decide (topOp q.lhs ≠ some convN) || convEqB q),
   ("eqs", M.eqs.any n2iB && M.eqs.any i2nB), ("div", gone.all fun g => Check.posOkB M g && !R.encName g), ("names", ["int", "nat"].all (Check.posOkB M) && ["int", "nat"].all fun c => !(Check.rlHeads M).contains c && !(Check.eqHeads M).contains c),
   ("Int", Maude.subB M 8 "Nat" "Int" && !isKind "Int" && !isKind "Nat"), ("neg", negB M)]
def nuB (M : Module) (R : Rep) : Bool := (nuTests M R).all (·.2)

/-- A number without a value. -/
structure NSt (M : Module) (E : Engine) (R : Rep) (u : Term) : Prop where
  can : Canonical M E u
  ns : ∀ s, isKind s = false → ¬ HasSort M u s
  nr : ∀ g, RlHead M g → cnt (ind g) u = 0
  mark : ∃ g, PosOk M g ∧ R.encName g = false ∧ 0 < cnt (ind g) u
  nd : ∀ g ∈ gone, cnt (ind g) u = 0

theorem NSt.w {M : Module} {E : Engine} {R : Rep} {P : Term} (h : EqStar M E P u) (h' : NSt M E R u) : StkW M E R P := ⟨u, h, h'.can, h'.nr, h'.mark⟩

def intT : Typ := .op (.num .int)

section
variable {M : Module} {E : Engine} {R : Rep} {F : Name → Prop}

structure NuM (M : Module) (E : Engine) (R : Rep) (F : Name → Prop) : Prop where
  hN : Na M E R F
  hMo : ModOk M R
  hrl : ∀ g, RlHead M g → R.encName g = false
  hcan : ∀ {τ v t}, Enc R .own τ v t → Canonical M E t
  hb : nuB M R = true

namespace NuM
variable (h : NuM M E R F)
include h

theorem ar {f : Name} (hf : f ∈ arOps) : FreeOpN M f (fun _ => True) ∧ PosOk M f ∧ R.encName f = false ∧ ¬ RlHead M f ∧
    (∀ d ∈ M.ops, d.name = f → isKind d.range = false → ∀ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal") ∧
    ∀ q ∈ M.eqs, topOp q.lhs = some f → ∃ p₁ p₂, q.lhs = .app f [p₁, p₂] ∧ (isDivT p₁ = true ∨ isDivT p₂ = true) := by
  have hb := h.hb
  simp only [nuB, nuTests, List.all_cons, Bool.and_eq_true] at hb
  have h1 := List.all_eq_true.mp hb.1 f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩ := h1
  refine ⟨freeOpNB_sound a (fun _ _ _ _ => trivial) (fun _ _ h => by cases h), Check.posOkB_sound b, c, fun h => d (Check.rlHead_mem h), fun d hd hn hk s hs => ?_, fun q hq ht => ?_⟩
  · have := List.all_eq_true.mp e d hd
    simp only [hn, hk, bne_self_eq_false, Bool.false_or] at this
    simpa using List.all_eq_true.mp this s hs
  · have := List.all_eq_true.mp g q hq
    simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
    split at this
    · rename_i f' p₁ p₂ hl
      rw [hl] at ht; simp only [topOp, Option.some.injEq] at ht; subst ht
      exact ⟨p₁, p₂, hl, by simpa using this⟩
    · cases this

theorem conv : FreeOp M convN (fun _ => True) ∧ PosOk M convN ∧ R.encName convN = false ∧ ¬ RlHead M convN ∧ (∀ d ∈ M.ops, d.name = convN → isKind d.range = true) ∧
    ∀ q ∈ M.eqs, topOp q.lhs = some convN → convEqB q = true := by
  have hb := h.hb
  simp only [nuB, nuTests, List.all_cons, Bool.and_eq_true] at hb
  have h1 := hb.2.1
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩ := h1
  refine ⟨freeOpB_sound a (fun _ _ _ _ => trivial) (fun _ _ h => by cases h), Check.posOkB_sound b, c, fun h => d (Check.rlHead_mem h), fun d hd hn => ?_, fun q hq ht => ?_⟩
  · have := List.all_eq_true.mp e d hd; simpa [hn] using this
  · have := List.all_eq_true.mp g q hq; simpa [ht] using this

theorem rest : (∃ q ∈ M.eqs, n2iB q = true) ∧ (∃ q ∈ M.eqs, i2nB q = true) ∧ (∀ g ∈ gone, PosOk M g ∧ R.encName g = false) ∧ (∀ c ∈ ["int", "nat"], PosOk M c ∧ ¬ RlHead M c ∧ ¬ EqHead M c) ∧
    SubsortStar M "Nat" "Int" ∧ isKind "Int" = false ∧ isKind "Nat" = false := by
  have hb := h.hb
  simp only [nuB, nuTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.contains_eq_mem, decide_eq_false_iff_not] at hb
  obtain ⟨-, -, ⟨a, b⟩, c, ⟨⟨e1, e2⟩, ⟨e3, e3'⟩, e4, e4'⟩, ⟨⟨f, g⟩, i⟩, -⟩ := hb
  refine ⟨a, b, fun g hg => by
    have := List.all_eq_true.mp c g hg
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨Check.posOkB_sound this.1, this.2⟩, ?_, Maude.subB_sound f, g, i⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨Check.posOkB_sound e1, fun h => e3 (Check.rlHead_mem h), fun h => e3' (Check.eqHead_mem h)⟩, Check.posOkB_sound e2, fun h => e4 (Check.rlHead_mem h), fun h => e4' (Check.eqHead_mem h)⟩

theorem intC (i : ℤ) : Canonical M E (intLit i) := h.hcan (Enc.int (R := R) i)
theorem intZ {g : Name} (hg : R.encName g = false) (i : ℤ) : cnt (ind g) (intLit i) = 0 := enc_cnt h.hMo (Enc.int (R := R) i) hg

/-- What an argument of an operator is. -/
structure Ar (M : Module) (E : Engine) (R : Rep) (u : Term) : Prop where
  can : Canonical M E u
  nr : ∀ g, RlHead M g → cnt (ind g) u = 0
  nd : ∀ g ∈ gone, cnt (ind g) u = 0

theorem arI (i : ℤ) : Ar M E R (intLit i) := ⟨h.intC i, fun g hg => h.intZ (h.hrl g hg) i, fun g hg => h.intZ (h.rest.2.2.1 g hg).2 i⟩
omit h in
theorem _root_.RuleTr.NSt.ar {u : Term} (h : NSt M E R u) : Ar M E R u := ⟨h.can, h.nr, h.nd⟩

/-- An operator with a stuck argument is stuck. -/
theorem stuck {f : Name} (hf : f ∈ arOps) {a b : Term} (ha : Ar M E R a) (hb : Ar M E R b) (hs : NSt M E R a ∨ NSt M E R b) : NSt M E R (.app f [a, b]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.ar hf
  have hdiv := (h.rest.2.2.1 "_/_" (by simp [gone])).1
  have hfd : ∀ g ∈ gone, f ≠ g := by intro g hg; simp [arOps] at hf; simp [gone] at hg; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> decide
  have hno : ∀ {u a' : Term}, NSt M E R u → AxEq M u a' → ¬ IsLit M a' := fun hu hx hi => by
    rcases hi with ⟨i, hi⟩ | ⟨c, s, hs, hi⟩
    swap
    · exact hu.ns s hs (.ax (hx.trans hi) .const)
    obtain ⟨g, k1, k2, k3⟩ := hu.mark
    have := (axEq_pos k1 (hx.trans hi)).mp k3
    rw [h.intZ k2] at this; omega
  refine ⟨g1.canonical h.hN.hE h.hN.hf.eqRooted (fun q hq ht => by obtain ⟨p₁, p₂, k, -⟩ := g6 q hq ht; exact ⟨_, k⟩) trivial (by simpa using ⟨ha.can, hb.can⟩) ?_ ?_, fun s hs' hh => ?_, fun g hg => ?_, ⟨f, g2, g3, pos_app_self _ _⟩, ?_⟩
  · intro q hq ps σ σ' hql _ _ hfm _
    obtain ⟨p₁, p₂, k, hd⟩ := g6 q hq (by rw [hql]; rfl)
    rw [k] at hql; simp only [Term.app.injEq, true_and] at hql; subst hql
    simp only [Term.substs] at hfm
    have key : ∀ {p u : Term}, isDivT p = true → AxEq M (p.subst σ) u → cnt (ind "_/_") u = 0 → False := fun {p u} hp hx h0 => by
      unfold isDivT at hp; split at hp
      · have := (axEq_pos hdiv hx).mp (by simp only [Term.subst]; exact pos_app_self _ _)
        omega
      · cases hp
    cases hfm with
    | cons x1 x2 => cases x2 with
      | cons x2 _ => rcases hd with hd | hd; exacts [key hd x1 (ha.nd _ (by simp [gone])), key hd x2 (hb.nd _ (by simp [gone]))]
  · intro bs u hbs hbi
    cases hbs with
    | cons x1 x2 => cases x2 with
      | cons x2 x3 =>
        cases x3
        obtain ⟨hi, hj⟩ := h.hN.hk.num_only (by simp [arOps] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [numOps]) hbi
        rcases hs with hs | hs
        exacts [hno hs x1 hi, hno hs x2 hj]
  · let P : List Term → Prop := fun as => ∃ a ∈ as, ∀ s, isKind s = false → ¬ HasSort M a s
    have hP : FreeOpN M f P := ⟨fun as bs hb ⟨a, hm, hn⟩ => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have hi' : i < bs.length := hb.length_eq ▸ hi
        exact ⟨_, List.getElem_mem hi', fun s hs hh => hn s hs (.ax ((List.forall₂_iff_get.mp hb).2 i hi hi') hh)⟩,
      g1.assoc, g1.comm, g1.poly, fun d hd e he => ⟨(g1.idOp d hd e he).1, fun d' hd' hn as _ hf => (g1.idOp d hd e he).2 d' hd' hn as trivial hf⟩, g1.iter, g1.mbs, g1.nk⟩
    refine hP.noSort (fun as ⟨a, hm, hn⟩ d hd hdn hdk hfit => ?_) hh hs' _ rfl (hs.elim (fun hs => ⟨a, by simp, hs.ns⟩) fun hs => ⟨b, by simp, hs.ns⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < d.domain.length := hfit.1 ▸ hi
    obtain ⟨k1, k2⟩ := g5 d hd hdn hdk _ (List.getElem_mem hi')
    have hf := hfit.2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')
    generalize d.domain[i] = s' at k1 k2 hf
    cases hf with
    | sort _ _ hh => exact hn _ k1 hh
    | kind k => rw [k1] at k; cases k
    | universal => exact k2 rfl
  · have : f ≠ g := fun he => g4 (he ▸ hg)
    simp [cnt, cntL, ind, this, ha.nr g hg, hb.nr g hg]
  · intro g hg; simp [cnt, cntL, ind, hfd g hg, ha.nd g hg, hb.nd g hg]

theorem neg : FreeOpN M "-_" (fun _ => True) ∧ ¬ RlHead M "-_" ∧
    (∀ d ∈ M.ops, d.name = "-_" → isKind d.range = false → ∀ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal") ∧
    ∀ q ∈ M.eqs, topOp q.lhs = some "-_" → ∃ p, q.lhs = .app "-_" [p] ∧ isDivT p = true := by
  have hb := h.hb
  simp only [nuB, nuTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  have h1 := hb.2.2.2.2.2.2
  simp only [negB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  obtain ⟨⟨⟨a, d⟩, e⟩, g⟩ := h1
  refine ⟨freeOpNB_sound a (fun _ _ _ _ => trivial) (fun _ _ h => by cases h), fun h => d (Check.rlHead_mem h), fun d hd hn hk s hs => ?_, fun q hq ht => ?_⟩
  · have := List.all_eq_true.mp e d hd
    simp only [hn, hk, bne_self_eq_false, Bool.false_or] at this
    simpa using List.all_eq_true.mp this s hs
  · have := List.all_eq_true.mp g q hq
    simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
    split at this
    · rename_i f' p hl
      rw [hl] at ht; simp only [topOp, Option.some.injEq] at ht; subst ht
      exact ⟨p, hl, this⟩
    · cases this

/-- A stuck number is no literal. -/
theorem noLit {u a : Term} (hu : NSt M E R u) (hx : AxEq M u a) : ¬ IsLit M a := fun hi => by
  rcases hi with ⟨i, hi⟩ | ⟨c, s, hs, hi⟩
  · obtain ⟨g, k1, k2, k3⟩ := hu.mark
    have := (axEq_pos k1 (hx.trans hi)).mp k3
    rw [h.intZ k2] at this; omega
  · exact hu.ns s hs (.ax (hx.trans hi) .const)

/-- The negative of a stuck number is stuck. -/
theorem neg_stuck {u : Term} (hu : NSt M E R u) : NSt M E R (.app "-_" [u]) := by
  obtain ⟨g1, g4, g5, g6⟩ := h.neg
  have hdiv := (h.rest.2.2.1 "_/_" (by simp [gone])).1
  refine ⟨g1.canonical h.hN.hE h.hN.hf.eqRooted (fun q hq ht => by obtain ⟨p, k, -⟩ := g6 q hq ht; exact ⟨_, k⟩) trivial (by simpa using hu.can) ?_ ?_, fun s hs' hh => ?_, fun g hg => ?_, ?_, ?_⟩
  · intro q hq ps σ σ' hql _ _ hfm _
    obtain ⟨p, k, hd⟩ := g6 q hq (by rw [hql]; rfl)
    rw [k] at hql; simp only [Term.app.injEq, true_and] at hql; subst hql
    simp only [Term.substs] at hfm
    cases hfm with
    | cons x1 _ =>
      unfold isDivT at hd; split at hd
      · have := (axEq_pos hdiv x1).mp (by simp only [Term.subst]; exact pos_app_self _ _)
        rw [hu.nd _ (by simp [gone])] at this; omega
      · cases hd
  · intro bs v hbs hbi
    cases hbs with
    | cons x1 x2 => cases x2; exact h.noLit hu x1 (h.hN.hk.neg_only hbi)
  · let P : List Term → Prop := fun as => ∃ a ∈ as, ∀ s, isKind s = false → ¬ HasSort M a s
    have hP : FreeOpN M "-_" P := ⟨fun as bs hb ⟨a, hm, hn⟩ => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have hi' : i < bs.length := hb.length_eq ▸ hi
        exact ⟨_, List.getElem_mem hi', fun s hs hh => hn s hs (.ax ((List.forall₂_iff_get.mp hb).2 i hi hi') hh)⟩,
      g1.assoc, g1.comm, g1.poly, fun d hd e he => ⟨(g1.idOp d hd e he).1, fun d' hd' hn as _ hf => (g1.idOp d hd e he).2 d' hd' hn as trivial hf⟩, g1.iter, g1.mbs, g1.nk⟩
    refine hP.noSort (fun as ⟨a, hm, hn⟩ d hd hdn hdk hfit => ?_) hh hs' _ rfl ⟨u, by simp, hu.ns⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < d.domain.length := hfit.1 ▸ hi
    obtain ⟨k1, k2⟩ := g5 d hd hdn hdk _ (List.getElem_mem hi')
    have hf := hfit.2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')
    generalize d.domain[i] = s' at k1 k2 hf
    cases hf with
    | sort _ _ hh => exact hn _ k1 hh
    | kind k => rw [k1] at k; cases k
    | universal => exact k2 rfl
  · have : "-_" ≠ g := fun he => g4 (he ▸ hg)
    simp [cnt, cntL, ind, this, hu.nr g hg]
  · obtain ⟨g, k1, k2, k3⟩ := hu.mark
    exact ⟨g, k1, k2, by simp [cnt, cntL]; omega⟩
  · intro g hg
    have : "-_" ≠ g := by simp [gone] at hg; rcases hg with rfl | rfl | rfl <;> decide
    simp [cnt, cntL, ind, this, hu.nd g hg]

theorem neg_lit (z : ℤ) : EqStar M E (.app "-_" [intLit z]) (intLit (-z)) := by
  by_cases hz : z ≤ 0
  · exact star_bi (h.hN.hk.int_neg z hz)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n + 1 := ⟨(z - 1).toNat, by omega⟩
    exact .ax .refl

theorem tyA (k : NumTyp) (hk : k = .nat ∨ k = .int) : Ar M E R (tyT k) := by
  obtain ⟨-, -, -, h5, -⟩ := h.rest
  refine ⟨fun u hu => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨g, hg, hc⟩ := eqStep_head h.hN.hE h.hN.hf.eqPos h.hN.hf.eqRooted hu
    have : ∀ c ∈ ["int", "nat"], c ≠ g := fun c hc he => (h5 c hc).2.2 (he ▸ hg)
    simp at this; rcases hk with rfl | rfl <;> simp [tyT, cnt, ind, this] at hc
  · have : ∀ c ∈ ["int", "nat"], c ≠ g := fun c hc he => (h5 c hc).2.1 (he ▸ hg)
    simp at this; rcases hk with rfl | rfl <;> simp [tyT, cnt, ind, this]
  · intro g hg; simp [gone] at hg; rcases hg with rfl | rfl | rfl <;> rcases hk with rfl | rfl <;> simp [tyT, cnt, ind]

theorem intLit_nn {z : ℤ} (hz : 0 ≤ z) : intLit z = natLit z.toNat := by cases z with
  | ofNat n => rfl
  | negSucc n => exact absurd hz (by simp)

theorem conv_n2i {z : ℤ} (hz : 0 ≤ z) : EqStar M E (.app convN [intLit z, tyT .nat, tyT .int]) (intLit z) := by
  obtain ⟨⟨q, hq, hb⟩, -, -, -, -, -, hk⟩ := h.rest
  unfold n2iB at hb; split at hb
  · rename_i f X s a b hl
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true'] at hb
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    obtain rfl := (tEq_iff _ _).mp h1; obtain rfl := (tEq_iff _ _).mp h2
    have h3 := (tEq_iff _ _).mp h3
    have := EqTop.ordinary (E := E) (t := .app convN [intLit z, tyT .nat, tyT .int]) (σ := [((X, "Nat"), intLit z)]) (σ' := [((X, "Nat"), intLit z)]) hq
      (fun ho => by have : q.attrs.any Check.isOwiseB = true := List.any_eq_true.mpr ⟨_, ho, rfl⟩
                    rw [this] at h5; cases h5)
      ⟨⟨substOk_cons (by rw [h.intLit_nn hz]; exact h.hN.natS _) hk (by decide) substOk_nil, fun x => by rw [hl]; simp [Term.vars, Term.varsL, tyT]⟩, by
        rw [hl]; simp [Term.subst, Term.substs, Subst.lookup, tyT]; exact .refl⟩ (by rw [h4]; exact .nil)
    rw [h3] at this; simp [Term.subst, Subst.lookup] at this
    exact .step (.top this) (.ax .refl)
  · cases hb

/-- The condition of `int → nat`. -/
theorem cond_ge {X s : Name} {σ σ' : Maude.Subst} {z : ℤ} (hx : EqStar M E (Term.subst σ (.var X s)) (intLit z)) :
    CondE M E σ [geZ X s] σ' ↔ σ' = σ ∧ 0 ≤ z := by
  have h1 : EqStar M E (Term.subst σ (.app "_>=_" [.var X s, .const "0" "Zero"])) (boolC (decide (z ≥ 0))) := by
    simp only [Term.subst, Term.substs]
    refine (star2 hx (.ax .refl)).trans' ?_
    have := star_bi (M := M) (h.hN.hk.int_ge z 0)
    simpa [boolC, intLit, natLit] using this
  rw [geZ, h.hN.cond_iff h1 (h.hN.boolCan _) (r := trueT) (b := trueT) (.ax .refl) (h.hN.boolCan true), h.hN.boolI]
  simp

theorem i2nB_eq {q : Stmt} (hb : i2nB q = true) : ∃ X, q.lhs = .app convN [.var X "Int", tyT .int, tyT .nat] ∧ q.rhs = .var X "Int" ∧ q.cond = [geZ X "Int"] ∧ ¬ IsOwise q := by
  unfold i2nB at hb; split at hb
  · rename_i f X s a b hl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    obtain rfl := (tEq_iff _ _).mp h1; obtain rfl := (tEq_iff _ _).mp h2
    refine ⟨X, hl, (tEq_iff _ _).mp h3, ?_, fun ho => by
      have : q.attrs.any Check.isOwiseB = true := List.any_eq_true.mpr ⟨_, ho, rfl⟩
      rw [this] at h5; cases h5⟩
    unfold condGe at h4; split at h4
    · rename_i l r hc
      rw [Bool.and_eq_true] at h4
      rw [hc, (tEq_iff _ _).mp h4.1, (tEq_iff _ _).mp h4.2]; rfl
    · cases h4
  · cases hb

theorem conv_i2n {z : ℤ} (hz : 0 ≤ z) : EqStar M E (.app convN [intLit z, tyT .int, tyT .nat]) (intLit z) := by
  obtain ⟨-, ⟨q, hq, hb⟩, -, -, hs, hk, -⟩ := h.rest
  obtain ⟨X, hl, hr, hc, ho⟩ := h.i2nB_eq hb
  have hx : Term.subst [((X, "Int"), intLit z)] (.var X "Int") = intLit z := by simp [Term.subst, Subst.lookup]
  have := EqTop.ordinary (E := E) (t := .app convN [intLit z, tyT .int, tyT .nat]) (σ := [((X, "Int"), intLit z)]) (σ' := [((X, "Int"), intLit z)]) hq ho
    ⟨⟨substOk_cons (by rw [h.intLit_nn hz]; exact (h.hN.natS _).up hs) hk (by decide) substOk_nil, fun x => by rw [hl]; simp [Term.vars, Term.varsL, tyT]⟩, by
      rw [hl]; simp [Term.subst, Term.substs, Subst.lookup, tyT]; exact .refl⟩ (by rw [hc]; exact (h.cond_ge (z := z) (by rw [hx]; exact .ax .refl)).mpr ⟨rfl, hz⟩)
  rw [hr, hx] at this
  exact .step (.top this) (.ax .refl)

theorem const_eq {c c' s s' : Name} (hp : PosOk M c') (hx : AxEq M (.const c s) (.const c' s')) : c = c' := by
  have := (axEq_pos hp hx).mpr (by simp [cnt, ind])
  by_contra hn; simp [cnt, ind, hn] at this

/-- A conversion that no equation allows is stuck. -/
theorem conv_nst {a : Term} (ha : Ar M E R a) {k k' : NumTyp} (hk : k = .nat ∨ k = .int) (hk' : k' = .nat ∨ k' = .int)
    (hno : ∀ q ∈ M.eqs, ∀ (X s c₁ c₂ s₁ s₂ : Name) (σ σ' : Maude.Subst), q.lhs = .app convN [.var X s, .const c₁ s₁, .const c₂ s₂] → isKind s = false → s ≠ "Universal" → ((c₁ ≠ "int" ∨ c₂ ≠ "nat") ∨ i2nB q = true) →
      SubstOk M σ → Binds σ q.lhs → AxEq M (Term.subst σ (.var X s)) a → AxEq M (.const c₁ s₁) (tyT k) → AxEq M (.const c₂ s₂) (tyT k') → CondE M E σ q.cond σ' → False) :
    NSt M E R (.app convN [a, tyT k, tyT k']) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.conv
  have a1 := h.tyA k hk; have a2 := h.tyA k' hk'
  have hl : ∀ q ∈ M.eqs, topOp q.lhs = some convN → ∃ X s c₁ s₁ c₂ s₂, q.lhs = .app convN [.var X s, .const c₁ s₁, .const c₂ s₂] ∧ isKind s = false ∧ s ≠ "Universal" ∧ ((c₁ ≠ "int" ∨ c₂ ≠ "nat") ∨ i2nB q = true) := by
    intro q hq ht
    have hb := g6 q hq ht
    unfold convEqB at hb; split at hb
    · rename_i f X s c₁ s₁ c₂ s₂ he
      rw [he] at ht; simp only [topOp, Option.some.injEq] at ht; subst ht
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, Bool.or_eq_true] at hb
      exact ⟨X, s, c₁, s₁, c₂, s₂, he, hb.1.1, hb.1.2, hb.2⟩
    · cases hb
  refine ⟨g1.toFreeOpN.canonical h.hN.hE h.hN.hf.eqRooted (fun q hq ht => by obtain ⟨X, s, c₁, s₁, c₂, s₂, he, -⟩ := hl q hq ht; exact ⟨_, he⟩) trivial
    (by simpa using ⟨ha.can, a1.can, a2.can⟩) ?_ fun bs u _ hb => ?_, fun s hs hh => ?_, fun g hg => ?_, ⟨convN, g2, g3, pos_app_self _ _⟩, ?_⟩
  · intro q hq ps σ σ' hql hs hb hfm hc
    obtain ⟨X, s, c₁, s₁, c₂, s₂, he, k1, k2, k3⟩ := hl q hq (by rw [hql]; rfl)
    have hql' := hql
    rw [he] at hql; simp only [Term.app.injEq, true_and] at hql; subst hql
    simp only [Term.substs] at hfm
    cases hfm with
    | cons x1 x2 => cases x2 with
      | cons x2 x3 => cases x3 with
        | cons x3 _ => exact hno q hq X s c₁ c₂ s₁ s₂ σ σ' he k1 k2 k3 hs hb x1 (by simpa [Term.subst] using x2) (by simpa [Term.subst] using x3) hc
  · obtain ⟨f, cs, d, h1, hd, hn, hs, -⟩ := h.hN.hE.builtin_special hb
    cases h1; exact g1.special d hd hn hs
  · exact g1.toFreeOpN.noSort (fun _ _ d hd hn hk => by rw [g5 d hd hn] at hk; cases hk) hh hs _ rfl trivial
  · have : convN ≠ g := fun he => g4 (he ▸ hg)
    simp [cnt, cntL, ind, this, ha.nr g hg, a1.nr g hg, a2.nr g hg]
  · intro g hg
    have : convN ≠ g := by simp [gone] at hg; rcases hg with rfl | rfl | rfl <;> decide
    simp [cnt, cntL, ind, this, ha.nd g hg, a1.nd g hg, a2.nd g hg]

theorem conv_neg {z : ℤ} (hz : z < 0) : NSt M E R (.app convN [intLit z, tyT .int, tyT .nat]) := by
  refine h.conv_nst (h.arI z) (.inr rfl) (.inl rfl) fun q hq X s c₁ c₂ s₁ s₂ σ σ' he _ _ hd _ _ x1 x2 x3 hc => ?_
  have h5 := h.rest.2.2.2.1
  have e1 : c₁ = "int" := h.const_eq (h5 "int" (by simp)).1 x2
  have e2 : c₂ = "nat" := h.const_eq (h5 "nat" (by simp)).1 x3
  obtain ⟨Y, hl, -, hcq, -⟩ := h.i2nB_eq (hd.resolve_left (by simp [e1, e2]))
  rw [he] at hl; simp only [Term.app.injEq, List.cons.injEq, Term.var.injEq, true_and] at hl
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hl
  rw [hcq] at hc
  have := ((h.cond_ge (.ax x1)).mp hc).2; omega

theorem conv_stuck {a : Term} (ha : NSt M E R a) {k k' : NumTyp} (hk : k = .nat ∨ k = .int) (hk' : k' = .nat ∨ k' = .int) : NSt M E R (.app convN [a, tyT k, tyT k']) := by
  refine h.conv_nst ha.ar hk hk' fun q hq X s c₁ c₂ s₁ s₂ σ σ' he k1 k2 _ hs hb x1 _ _ _ => ?_
  obtain ⟨t, h1⟩ := sig_mem.mp ((hb (X, s)).mpr (by rw [he]; simp [Term.vars, Term.varsL]))
  have h2 : Term.subst σ (.var X s) = t := by simp [Term.subst, h1]
  rw [h2] at x1
  cases hs _ _ _ (Sk.other.lookup_mem2 h1) with
  | sort _ _ hh => exact ha.ns s k1 (.ax x1.symm hh)
  | kind k => rw [k1] at k; cases k
  | universal => exact k2 rfl

end NuM

/-! ## Evaluation -/

def numE : NumTyp → ℤ → Exp
  | .nat, z => .num (.nat z.toNat)
  | _, z => .num (.int z)

/-- `i.0` for a variable `i` whose values are numbers `m(n)`. -/
def ixE (y : Id) (m : Mixop) : Exp := .sel (.acc (.var y) (.proj .root m)) 0

/-- A natural number that always has a value. Only here the operators `_+_` and `_*_` occur: they are commutative. -/
inductive ToT (R : Rep) (O : List VE) : Exp → Term → Prop
  | lit (n : ℕ) : ToT R O (.num (.nat n)) (natLit n)
  | acc (h : AccT R O τ e P) (hn : AlNat R τ) : ToT R O e P
  | ix {v : VE} (h : v ∈ O) (hm : IxV R v.τ m) : ToT R O (ixE v.y m) (.var v.X v.s)
  | pow (h₁ : ToT R O e₁ P₁) (h₂ : ToT R O e₂ P₂) : ToT R O (.bin (.num .pow) e₁ e₂) (.app "_^_" [P₁, P₂])
  | add (h₁ : ToT R O e₁ P₁) (h₂ : ToT R O e₂ P₂) (ho : Q = [P₁, P₂] ∨ Q = [P₂, P₁]) : ToT R O (.bin (.num .add) e₁ e₂) (.app "_+_" Q)
  | mul (h₁ : ToT R O e₁ P₁) (h₂ : ToT R O e₂ P₂) (ho : Q = [P₁, P₂] ∨ Q = [P₂, P₁]) : ToT R O (.bin (.num .mul) e₁ e₂) (.app "_*_" Q)

/-- An argument of a call: a reading, or the number of a variable. -/
def ArT (R : Rep) (O : List VE) (τ : Typ) (e : Exp) (P : Term) : Prop :=
  AccT R O τ e P ∨ ((∀ n, Enc R .own τ (.num (.nat n)) (natLit n)) ∧ ToT R O e P)

inductive NuT (R : Rep) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) : NumTyp → Exp → Term → Prop
  | lit (n : ℕ) : NuT R O C .nat (.num (.nat n)) (natLit n)
  | liti (n : ℕ) : NuT R O C .int (.cvt (.num (.nat n)) .nat .int) (natLit n)
  | tot (h : ToT R O e P) : NuT R O C .nat e P
  | acc (h : AccT R O τ e P) (hn : AlNat R τ) : NuT R O C .nat e P
  | acci (h : AccT R O intT e P) : NuT R O C .int e P
  | call {es : List Exp} {τs : List Typ} {Ps : List Term} (hc : C x g τs τ) (hg : g ∉ gone) (hn : AlNat R τ) (hl : es.length = τs.length) (hl' : Ps.length = τs.length)
      (h : ∀ i (h₁ : i < τs.length) (h₂ : i < es.length) (h₃ : i < Ps.length), ArT R O τs[i] es[i] Ps[i]) :
      NuT R O C .nat (.call x (es.map .exp)) (.app g Ps)
  | calli {es : List Exp} {τs : List Typ} {Ps : List Term} (hc : C x g τs intT) (hg : g ∉ gone) (hl : es.length = τs.length) (hl' : Ps.length = τs.length)
      (h : ∀ i (h₁ : i < τs.length) (h₂ : i < es.length) (h₃ : i < Ps.length), ArT R O τs[i] es[i] Ps[i]) :
      NuT R O C .int (.call x (es.map .exp)) (.app g Ps)
  | n2i (h : NuT R O C .nat e P) : NuT R O C .int (.cvt e .nat .int) (.app convN [P, tyT .nat, tyT .int])
  | i2n (h : NuT R O C .int e P) : NuT R O C .nat (.cvt e .int .nat) (.app convN [P, tyT .int, tyT .nat])
  | sub (h₁ : NuT R O C .int e₁ P₁) (h₂ : NuT R O C .int e₂ P₂) : NuT R O C .int (.bin (.num .sub) e₁ e₂) (.app "_-_" [P₁, P₂])
  | neg (h : NuT R O C .int e P) : NuT R O C .int (.un (.num .minus) e) (.app "-_" [P])
  | addT (h₁ : AccT R O intT e₁ P₁) (h₂ : ToT R O e₂ P₂) (ho : Q = [P₁, .app convN [P₂, tyT .nat, tyT .int]] ∨ Q = [.app convN [P₂, tyT .nat, tyT .int], P₁]) :
      NuT R O C .int (.bin (.num .add) e₁ (.cvt e₂ .nat .int)) (.app "_+_" Q)
  | pow (h₁ : NuT R O C .nat e₁ P₁) (h₂ : NuT R O C .nat e₂ P₂) : NuT R O C .nat (.bin (.num .pow) e₁ e₂) (.app "_^_" [P₁, P₂])
  | remP {m : ℕ} (h₁ : NuT R O C .nat e₁ P₁) (h₂ : NuT R O C .nat e₂ P₂) :
      NuT R O C .nat (.bin (.num .mod) e₁ (.bin (.num .pow) (.num (.nat (m + 1))) e₂)) (.app "_rem_" [P₁, .app "_^_" [natLit (m + 1), P₂]])
  | remI {m : ℕ} (h₁ : NuT R O C .int e₁ P₁) (h₂ : NuT R O C .nat e₂ P₂) :
      NuT R O C .int (.bin (.num .mod) e₁ (.cvt (.bin (.num .pow) (.num (.nat (m + 1))) e₂) .nat .int)) (.app "_rem_" [P₁, .app convN [.app "_^_" [natLit (m + 1), P₂], tyT .nat, tyT .int]])

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {K : List Name} {T : SrtT} {A : List Id} {O : List VE} {σ : Maude.Subst}
  {C : Id → Name → List Typ → Typ → Prop}

theorem EV.cvt {e : Exp} {a b : Num} {nt₁ nt₂ : NumTyp} (h₁ : EV fr bi S L η e (.num a)) (hc : numcvt nt₂ a = some b) : EV fr bi S L η (.cvt e nt₁ nt₂) (.num b) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | cvt h hb => have h3 := h₁.1 ρ hρ _ h; cases h3; rw [hc] at hb; cases hb; rfl
  · cases hi with
    | cvt hi =>
      obtain ⟨r, ⟨-, h1⟩, h2⟩ := h₁.2 _ hi
      obtain rfl := strip_num_inv h2
      exact ⟨.num b, ⟨.num _, reduce_trans (reduce_lift (fun e => .cvt e _ _) (fun h => .stepExp_CVT_ctx h) h1) (reduce_one (.stepExp_CVT_NUM_good hc))⟩, rfl⟩

theorem EV.un {e : Exp} {op : NumUnop} {a b : Num} (h₁ : EV fr bi S L η e (.num a)) (hc : numun op a = some b) : EV fr bi S L η (.un (.num op) e) (.num b) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | un h hb => have h3 := h₁.1 ρ hρ _ h; cases h3; rw [hc] at hb; cases hb; rfl
  · cases hi with
    | un hi =>
      obtain ⟨r, ⟨-, h1⟩, h2⟩ := h₁.2 _ hi
      obtain rfl := strip_num_inv h2
      exact ⟨.num b, ⟨.num _, reduce_trans (reduce_lift (fun e => .un _ e) (fun h => .stepExp_UN_ctx h) h1) (reduce_one (.stepExp_UN_NUM hc))⟩, rfl⟩

theorem NoV.un {e : Exp} {op : NumUnop} (h : NoV fr bi S L η e) : NoV fr bi S L η (.un (.num op) e) := fun ρ hρ w hD => by
  cases hD with
  | other h => simp [known] at h
  | un hD _ => exact h ρ hρ _ hD
theorem NoV.cvt {e : Exp} {nt₁ nt₂ : NumTyp} (h : NoV fr bi S L η e) : NoV fr bi S L η (.cvt e nt₁ nt₂) := fun ρ hρ w hD => by
  cases hD with
  | other h => simp [known] at h
  | cvt hD _ => exact h ρ hρ _ hD
theorem NoV.bin₁ {e₁ e₂ : Exp} {op : NumBinop} (h : NoV fr bi S L η e₁) : NoV fr bi S L η (.bin (.num op) e₁ e₂) := fun ρ hρ w hD => by
  cases hD with
  | other h => simp [known] at h
  | binNum hD _ _ => exact h ρ hρ _ hD
theorem NoV.bin₂ {e₁ e₂ : Exp} {op : NumBinop} (h : NoV fr bi S L η e₂) : NoV fr bi S L η (.bin (.num op) e₁ e₂) := fun ρ hρ w hD => by
  cases hD with
  | other h => simp [known] at h
  | binNum _ hD _ => exact h ρ hρ _ hD

/-- The parts of `e` that may have no value although their own parts have one. -/
def hz : Exp → List Exp
  | .cvt e .int .nat => .cvt e .int .nat :: hz e
  | .cvt e _ _ => hz e
  | .un (.num _) e => hz e
  | .bin _ a b | .cmp _ a b => hz a ++ hz b
  | .call x as => [.call x as]
  | _ => []

theorem hz_nov {h : Exp} (hn : NoV fr bi S L η h) : ∀ {e : Exp}, h ∈ hz e → NoV fr bi S L η e := by
  intro e
  have cv : ∀ {e nt₁ nt₂}, (h ∈ hz e → NoV fr bi S L η e) → h ∈ hz e → NoV fr bi S L η (.cvt e nt₁ nt₂) := fun ih hm => (ih hm).cvt
  fun_induction hz e with
  | case1 e ih =>
    intro hm; rcases List.mem_cons.mp hm with rfl | hm
    exacts [hn, (ih hm).cvt]
  | case2 e _ _ _ ih => exact fun hm => (ih hm).cvt
  | case3 op e ih => exact fun hm => (ih hm).un
  | case4 op a b ih₁ ih₂ =>
    intro hm ρ hρ w hD
    have : (∃ w, Den fr bi S L ρ a w) ∧ ∃ w, Den fr bi S L ρ b w := by
      cases hD with
      | other h => simp [known] at h
      | binNum h1 h2 _ => exact ⟨⟨_, h1⟩, _, h2⟩
      | binBool h1 h2 => exact ⟨⟨_, h1⟩, _, h2⟩
    rcases List.mem_append.mp hm with hm | hm
    exacts [ih₁ hm ρ hρ _ this.1.choose_spec, ih₂ hm ρ hρ _ this.2.choose_spec]
  | case5 op a b ih₁ ih₂ =>
    intro hm ρ hρ w hD
    have : (∃ w, Den fr bi S L ρ a w) ∧ ∃ w, Den fr bi S L ρ b w := by
      cases hD with
      | other h => simp [known] at h
      | cmpNum h1 h2 _ => exact ⟨⟨_, h1⟩, _, h2⟩
      | eq h1 h2 _ => exact ⟨⟨_, h1⟩, _, h2⟩
      | ne h1 h2 _ => exact ⟨⟨_, h1⟩, _, h2⟩
    rcases List.mem_append.mp hm with hm | hm
    exacts [ih₁ hm ρ hρ _ this.1.choose_spec, ih₂ hm ρ hρ _ this.2.choose_spec]
  | case6 x as => intro hm; rw [List.mem_singleton.mp hm] at hn; exact hn
  | case7 => intro hm; cases hm

theorem ixn_eval (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) {v : VE} (h : v ∈ O) (hm : IxV R v.τ m) :
    ∃ n : ℕ, EqStar M E (Term.subst σ (.var v.X v.s)) (natLit n) ∧ EV fr bi S L η (ixE v.y m) (.num (.nat n)) := by
  obtain ⟨-, t, h1, h2⟩ := hO _ h
  obtain ⟨n, t₀, h3, rfl⟩ := hm _ _ h1
  exact ⟨n, .ax h2, .proj0 hη h3⟩

theorem to_eval (hk : Hooks M E) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (h : ToT R O e P) :
    ∃ n : ℕ, EqStar M E (P.subst σ) (natLit n) ∧ EV fr bi S L η e (.num (.nat n)) := by
  induction h with
  | lit n => exact ⟨n, by rw [subst_natLit]; exact .ax .refl, .num _⟩
  | acc h hn =>
    obtain ⟨v, t, h1, h2, h3⟩ := acc_eval (Fresh := fr) (Bi := bi) (S := S) hM.bd hη hO h
    obtain ⟨n, rfl, rfl⟩ := hn _ _ h1
    exact ⟨n, h2, by simpa [strip] using h3⟩
  | ix h hm => exact ixn_eval hη hO h hm
  | pow _ _ ih₁ ih₂ =>
    obtain ⟨a, h1, h2⟩ := ih₁; obtain ⟨b, h3, h4⟩ := ih₂
    refine ⟨a ^ b, ?_, .binNum h2 h4 rfl⟩
    simp only [Term.subst, Term.substs]
    exact (star2 h1 h3).trans' (by have := star_bi (M := M) (hk.int_pow a b); rwa [← Nat.cast_pow] at this)
  | add _ _ ho ih₁ ih₂ =>
    obtain ⟨a, h1, h2⟩ := ih₁; obtain ⟨b, h3, h4⟩ := ih₂
    refine ⟨a + b, ?_, .binNum h2 h4 rfl⟩
    rcases ho with rfl | rfl <;> simp only [Term.subst, Term.substs]
    · exact (star2 h1 h3).trans' (by have := star_bi (M := M) (hk.int_add a b); rwa [← Nat.cast_add] at this)
    · exact (star2 h3 h1).trans' (by have := star_bi (M := M) (hk.int_add b a); rwa [← Nat.cast_add, Nat.add_comm] at this)
  | mul _ _ ho ih₁ ih₂ =>
    obtain ⟨a, h1, h2⟩ := ih₁; obtain ⟨b, h3, h4⟩ := ih₂
    refine ⟨a * b, ?_, .binNum h2 h4 rfl⟩
    rcases ho with rfl | rfl <;> simp only [Term.subst, Term.substs]
    · exact (star2 h1 h3).trans' (by have := star_bi (M := M) (hk.int_mul a b); rwa [← Nat.cast_mul] at this)
    · exact (star2 h3 h1).trans' (by have := star_bi (M := M) (hk.int_mul b a); rwa [← Nat.cast_mul, Nat.mul_comm] at this)

theorem ar_eval (hk : Hooks M E) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (h : ArT R O τ e P) :
    ∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV fr bi S L η e (strip v) := by
  rcases h with h | ⟨h1, h⟩
  · exact acc_eval hM.bd hη hO h
  · obtain ⟨n, h2, h3⟩ := to_eval (fr := fr) (bi := bi) (S := S) hk hM hη hO h
    exact ⟨_, _, h1 n, h2, by simpa [strip] using h3⟩

/-- **Numbers.** If `e` has no value, one of the parts `hz e` has none. -/
theorem nu_eval' (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (h : NuT R O C k e P) :
    (∃ z, (k = .nat → 0 ≤ z) ∧ EqStar M E (P.subst σ) (intLit z) ∧ EV fr bi S L η e (numE k z)) ∨
      ((∃ h ∈ hz e, NoV fr bi S L η h) ∧ ∃ u, EqStar M E (P.subst σ) u ∧ NSt M E R u) := by
  have hal : ∀ {τ : Typ} {e : Exp} {P : Term}, AlNat R τ → (∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV fr bi S L η e (strip v)) →
      ∃ z, (NumTyp.nat = .nat → 0 ≤ z) ∧ EqStar M E (P.subst σ) (intLit z) ∧ EV fr bi S L η e (numE .nat z) := by
    rintro τ e P hn ⟨v, t, h1, h2, h3⟩
    obtain ⟨n, rfl, rfl⟩ := hn _ _ h1
    exact ⟨n, fun _ => by omega, h2, by simpa [numE, strip] using h3⟩
  have hty : ∀ k, Term.subst σ (tyT k) = tyT k := fun k => by cases k <;> rfl
  induction h with
  | lit n => exact .inl ⟨n, fun _ => by omega, by rw [subst_natLit]; exact .ax .refl, by simpa [numE] using EV.num _⟩
  | liti n => exact .inl ⟨n, fun h => (by cases h), by rw [subst_natLit]; exact .ax .refl, (EV.num _).cvt (by simp [numcvt, numcvtInt])⟩
  | tot h =>
    obtain ⟨n, h1, h2⟩ := to_eval (fr := fr) (bi := bi) (S := S) hU.hN.hk hM hη hO h
    exact .inl ⟨n, fun _ => by omega, h1, by simpa [numE] using h2⟩
  | acc h hn => exact .inl (hal hn (acc_eval hM.bd hη hO h))
  | acci h =>
    obtain ⟨v, t, h1, h2, h3⟩ := acc_eval (Fresh := fr) (Bi := bi) (S := S) hM.bd hη hO h
    cases h1; exact .inl ⟨_, fun h => (by cases h), h2, by simpa [numE, strip] using h3⟩
  | call hc hg hn hl hl' h =>
    rcases call_eval' (fr := fr) (bi := bi) (S := S) (hC hc) hl hl' (fun i hi => by
      obtain ⟨v, t, h1, h2, h3⟩ := ar_eval (fr := fr) (bi := bi) (S := S) hU.hN.hk hM hη hO (h i hi (by omega) (by omega))
      exact ⟨(v, t), fun _ _ _ => ⟨h1, h2, h3⟩⟩) with h1 | ⟨h1, ts, h2, ⟨u, h8, -, -, g', p1, p2, p3⟩, h4, h5, h6, h7⟩
    · exact .inl (hal hn h1)
    · exact .inr ⟨⟨_, by simp [hz], h1⟩, _, h2, h4, h5, h6, ⟨g', p1, p2, (axEq_pos p1 (h8.of_canonical h4)).mpr p3⟩, fun g' hg' => h7 g' (fun he => hg (he ▸ hg')) (hU.rest.2.2.1 g' hg').2⟩
  | calli hc hg hl hl' h =>
    rcases call_eval' (fr := fr) (bi := bi) (S := S) (hC hc) hl hl' (fun i hi => by
      obtain ⟨v, t, h1, h2, h3⟩ := ar_eval (fr := fr) (bi := bi) (S := S) hU.hN.hk hM hη hO (h i hi (by omega) (by omega))
      exact ⟨(v, t), fun _ _ _ => ⟨h1, h2, h3⟩⟩) with ⟨v, t, h1, h2, h3⟩ | ⟨h1, ts, h2, ⟨u, h8, -, -, g', p1, p2, p3⟩, h4, h5, h6, h7⟩
    · cases h1; exact .inl ⟨_, fun h => (by cases h), h2, by simpa [numE, strip] using h3⟩
    · exact .inr ⟨⟨_, by simp [hz], h1⟩, _, h2, h4, h5, h6, ⟨g', p1, p2, (axEq_pos p1 (h8.of_canonical h4)).mpr p3⟩, fun g' hg' => h7 g' (fun he => hg (he ▸ hg')) (hU.rest.2.2.1 g' hg').2⟩
  | n2i h ih =>
    simp only [Term.subst, Term.substs, hty]
    rcases ih with ⟨z, h1, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩
    · refine .inl ⟨z, fun h => (by cases h), (EqStar.cong (xs := []) (ys := [tyT .nat, tyT .int]) h2).trans' (hU.conv_n2i (h1 rfl)), h3.cvt ?_⟩
      simp [numcvt, numcvtInt, h1 rfl]
    · exact .inr ⟨⟨x, by simpa [hz] using hx, h1⟩, _, EqStar.cong (xs := []) (ys := [tyT .nat, tyT .int]) h2, hU.conv_stuck h3 (.inl rfl) (.inr rfl)⟩
  | i2n h ih =>
    simp only [Term.subst, Term.substs, hty]
    rcases ih with ⟨z, -, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩
    · have hs := EqStar.cong (f := convN) (xs := []) (ys := [tyT .int, tyT .nat]) h2
      by_cases hz : 0 ≤ z
      · exact .inl ⟨z, fun _ => hz, hs.trans' (hU.conv_i2n hz), h3.cvt (by simp [numcvt, numcvtNat, hz])⟩
      · refine .inr ⟨⟨_, .head _, fun ρ hρ w hD => ?_⟩, _, hs, hU.conv_neg (by omega)⟩
        cases hD with
        | other h => simp [known] at h
        | cvt hD hb => have h4 := h3.1 ρ hρ _ hD; cases h4; simp [numcvt, numcvtNat, hz] at hb
    · exact .inr ⟨⟨x, .tail _ hx, h1⟩, _, EqStar.cong (xs := []) (ys := [tyT .int, tyT .nat]) h2, hU.conv_stuck h3 (.inr rfl) (.inl rfl)⟩
  | neg _ ih =>
    simp only [Term.subst, Term.substs]
    rcases ih with ⟨z, -, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩
    · exact .inl ⟨-z, fun h => (by cases h), (EqStar.cong (xs := []) (ys := []) h2).trans' (hU.neg_lit z), h3.un rfl⟩
    · exact .inr ⟨⟨x, by simpa [hz] using hx, h1⟩, _, EqStar.cong (xs := []) (ys := []) h2, hU.neg_stuck h3⟩
  | addT h₁ h₂ ho =>
    obtain ⟨v, t, h1, h2, h3⟩ := acc_eval (Fresh := fr) (Bi := bi) (S := S) hM.bd hη hO h₁
    obtain ⟨n, h4, h5⟩ := to_eval (fr := fr) (bi := bi) (S := S) hU.hN.hk hM hη hO h₂
    cases h1; rename_i z
    have h6 := (EqStar.cong (f := convN) (xs := []) (ys := [tyT .nat, tyT .int]) h4).trans' (hU.conv_n2i (z := n) (by omega))
    refine .inl ⟨z + n, fun h => (by cases h), ?_, .binNum (by simpa [strip] using h3) (h5.cvt (b := .int n) (by simp [numcvt, numcvtInt])) rfl⟩
    rcases ho with rfl | rfl <;> simp only [Term.subst, Term.substs, hty]
    · exact (star2 h2 h6).trans' (star_bi (hU.hN.hk.int_add z n))
    · exact (star2 h6 h2).trans' (by have := star_bi (M := M) (hU.hN.hk.int_add n z); rwa [Int.add_comm] at this)
  | sub _ _ ih₁ ih₂ =>
    simp only [Term.subst, Term.substs]
    rcases ih₁ with ⟨z, -, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩ <;> rcases ih₂ with ⟨z', -, h2', h3'⟩ | ⟨⟨x', hx', h1'⟩, u', h2', h3'⟩
    · exact .inl ⟨z - z', fun h => (by cases h), (star2 h2 h2').trans' (star_bi (hU.hN.hk.int_sub z z')), .binNum h3 h3' rfl⟩
    · exact .inr ⟨⟨x', List.mem_append_right _ hx', h1'⟩, _, star2 h2 h2', hU.stuck (by simp [arOps]) (hU.arI z) h3'.ar (.inr h3')⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 h2', hU.stuck (by simp [arOps]) h3.ar (hU.arI z') (.inl h3)⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 h2', hU.stuck (by simp [arOps]) h3.ar h3'.ar (.inl h3)⟩
  | pow _ _ ih₁ ih₂ =>
    simp only [Term.subst, Term.substs]
    rcases ih₁ with ⟨z, h1, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩ <;> rcases ih₂ with ⟨z', h1', h2', h3'⟩ | ⟨⟨x', hx', h1'⟩, u', h2', h3'⟩
    · refine .inl ⟨z ^ z'.toNat, fun _ => pow_nonneg (h1 rfl) _, (star2 h2 h2').trans' ?_, ?_⟩
      · rw [hU.intLit_nn (h1' rfl)]; exact star_bi (hU.hN.hk.int_pow z _)
      · refine .binNum h3 h3' ?_
        simp only [numbin, Option.some.injEq, Num.nat.injEq]
        zify; rw [Int.toNat_of_nonneg (h1 rfl), Int.toNat_of_nonneg (pow_nonneg (h1 rfl) _)]
    · exact .inr ⟨⟨x', List.mem_append_right _ hx', h1'⟩, _, star2 h2 h2', hU.stuck (by simp [arOps]) (hU.arI z) h3'.ar (.inr h3')⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 h2', hU.stuck (by simp [arOps]) h3.ar (hU.arI z') (.inl h3)⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 h2', hU.stuck (by simp [arOps]) h3.ar h3'.ar (.inl h3)⟩

  | @remP e₁ P₁ e₂ P₂ m _ _ ih₁ ih₂ =>
    simp only [Term.subst, Term.substs, subst_natLit]
    have hr : (("_rem_" : Name) ∈ arOps) := by simp [arOps]
    have hp : (("_^_" : Name) ∈ arOps) := by simp [arOps]
    have p2 : ∀ {u}, EqStar M E (P₂.subst σ) u → EqStar M E (.app "_^_" [natLit (m + 1), P₂.subst σ]) (.app "_^_" [natLit (m + 1), u]) := fun h => star2 (.ax .refl) h
    rcases ih₂ with ⟨z', h1', h2', h3'⟩ | ⟨⟨x', hx', h1'⟩, u', h2', h3'⟩
    · have hv := (p2 h2').trans' (by rw [hU.intLit_nn (h1' rfl)]; exact star_bi (hU.hN.hk.int_pow (m + 1 : ℕ) _))
      have hpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) ^ z'.toNat := pow_pos (by omega) _
      rcases ih₁ with ⟨z, h1, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩
      · refine .inl ⟨z.tmod (((m + 1 : ℕ) : ℤ) ^ z'.toNat), fun _ => Int.tmod_nonneg _ (h1 rfl), (star2 h2 hv).trans' (star_bi (hU.hN.hk.int_rem _ _ (by omega))), ?_⟩
        refine .binNum h3 (.binNum (c := .nat ((m + 1) ^ z'.toNat)) (.num _) h3' rfl) ?_
        have h0 := h1 rfl
        have : (m + 1) ^ z'.toNat ≠ 0 := by positivity
        simp only [numbin, if_pos this, Option.some.injEq, Num.nat.injEq]
        rw [Int.tmod_eq_emod_of_nonneg h0]
        zify; rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt (by simpa using hpos)))]
      · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 hv, hU.stuck hr h3.ar (hU.arI _) (.inl h3)⟩
    · have hs := hU.stuck hp (a := natLit (m + 1)) (hU.arI (m + 1 : ℕ)) h3'.ar (.inr h3')
      rcases ih₁ with ⟨z, h1, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩
      · exact .inr ⟨⟨x', List.mem_append_right _ (List.mem_append_right _ hx'), h1'⟩, _, star2 h2 (p2 h2'), hU.stuck hr (hU.arI z) hs.ar (.inr hs)⟩
      · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 (p2 h2'), hU.stuck hr h3.ar hs.ar (.inl h3)⟩
  | @remI e₁ P₁ e₂ P₂ m _ _ ih₁ ih₂ =>
    simp only [Term.subst, Term.substs, subst_natLit, hty]
    have hr : (("_rem_" : Name) ∈ arOps) := by simp [arOps]
    have hp : (("_^_" : Name) ∈ arOps) := by simp [arOps]
    have p2 : ∀ {u}, EqStar M E (P₂.subst σ) u → EqStar M E (.app "_^_" [natLit (m + 1), P₂.subst σ]) (.app "_^_" [natLit (m + 1), u]) := fun h => star2 (.ax .refl) h
    have cg : ∀ {a u}, EqStar M E a u → EqStar M E (.app convN [a, tyT .nat, tyT .int]) (.app convN [u, tyT .nat, tyT .int]) := fun h => EqStar.cong (xs := []) (ys := [tyT .nat, tyT .int]) h
    rcases ih₂ with ⟨z', h1', h2', h3'⟩ | ⟨⟨x', hx', h1'⟩, u', h2', h3'⟩
    · have hpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) ^ z'.toNat := pow_pos (by omega) _
      have hv := (cg ((p2 h2').trans' (by rw [hU.intLit_nn (h1' rfl)]; exact star_bi (hU.hN.hk.int_pow (m + 1 : ℕ) _)))).trans' (hU.conv_n2i hpos.le)
      rcases ih₁ with ⟨z, h1, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩
      · refine .inl ⟨z.tmod (((m + 1 : ℕ) : ℤ) ^ z'.toNat), fun h => (by cases h), (star2 h2 hv).trans' (star_bi (hU.hN.hk.int_rem _ _ (by omega))), ?_⟩
        refine .binNum h3 ((EV.binNum (c := .nat ((m + 1) ^ z'.toNat)) (.num _) h3' rfl).cvt (b := .int (((m + 1 : ℕ) : ℤ) ^ z'.toNat)) (by simp [numcvt, numcvtInt])) ?_
        simp only [numbin, if_pos (ne_of_gt hpos)]
      · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 hv, hU.stuck hr h3.ar (hU.arI _) (.inl h3)⟩
    · have hs := hU.conv_stuck (hU.stuck hp (a := natLit (m + 1)) (hU.arI (m + 1 : ℕ)) h3'.ar (.inr h3')) (k := .nat) (k' := .int) (.inl rfl) (.inr rfl)
      rcases ih₁ with ⟨z, h1, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩
      · exact .inr ⟨⟨x', List.mem_append_right _ (by simp only [hz]; exact List.mem_append_right _ hx'), h1'⟩, _, star2 h2 (cg (p2 h2')), hU.stuck hr (hU.arI z) hs.ar (.inr hs)⟩
      · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 (cg (p2 h2')), hU.stuck hr h3.ar hs.ar (.inl h3)⟩

theorem nu_eval (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (h : NuT R O C k e P) :
    (∃ z, (k = .nat → 0 ≤ z) ∧ EqStar M E (P.subst σ) (intLit z) ∧ EV fr bi S L η e (numE k z)) ∨
      (NoV fr bi S L η e ∧ ∃ u, EqStar M E (P.subst σ) u ∧ NSt M E R u) :=
  (nu_eval' hU hM hη hO hC h).imp id fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨hz_nov h2 h1, h3⟩

/-- A body, or a number. -/
inductive BoN (S : Store) (M : Module) (R : Rep) (K : List Name) (A : List Id) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) : Typ → Exp → Term → Prop
  | bo (h : BoT S M R K A O C τ e P) : BoN S M R K A O C τ e P
  | nu (hb : nuB M R = true) (hτ : ∀ n, Enc R .own τ (.num (.nat n)) (natLit n)) (h : NuT R O C .nat e P) : BoN S M R K A O C τ e P

theorem bn_eval (hU : nuB M R = true → NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hro : ∀ y ∈ L, RecOk fr bi S (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (hK : ∀ {P}, StkK M E R P → StkW M E R P) (h : BoN S M R K A O C τ e P) :
    (∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV fr bi S L η e (strip v)) ∨ (NoV fr bi S L η e ∧ StkW M E R (P.subst σ)) := by
  cases h with
  | bo h => exact bo_eval hM hη hro hO hC hK h
  | nu hb hτ h =>
    rcases nu_eval (hU hb) hM hη hO hC h with ⟨z, h1, h2, h3⟩ | ⟨h1, u, h2, h3⟩
    · exact .inl ⟨_, _, hτ z.toNat, by rw [← (hU hb).intLit_nn (h1 rfl)]; exact h2, by simpa [numE, strip] using h3⟩
    · exact .inr ⟨h1, h3.w h2⟩

end

end

end RuleTr
