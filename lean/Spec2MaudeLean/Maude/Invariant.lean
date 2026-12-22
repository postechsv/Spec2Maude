import Spec2MaudeLean.Maude.Assumptions

/-!
# Invariants of equality modulo axioms

Tools to show that two terms are *not* equal modulo the axioms `A` and that a term is
canonical, for a concrete module:

* `cnt μ t` adds a weight `μ f` for every operator `f` in `t`. If the weights vanish on the
  operators whose axioms delete or merge occurrences (`MeasureOk`), it is invariant under
  `AxEq` (`axEq_cnt`). With `μ (s_^k) = k` this separates Maude's natural numbers
  (`natLit_inj`).
* `0 < cnt (ind g) t` (the operator `g` occurs) is invariant if no axiom can delete `g`
  (`PosOk`, `axEq_pos`). Every equational step and every rule application needs an
  occurrence of the top operator of some left-hand side (`eqStep_head`, `rjOne_head`), so a
  term without those operators is canonical and has no rule steps (`natLit_canonical`).

The side conditions are decided by `Bool` functions (`posOkB`, `measureOkB`), which `check`
runs on the real module.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

/-! ## Names -/

theorem natToString_inj {n m : Nat} (h : toString n = toString m) : n = m := by
  have h' : (toString n).toList = (toString m).toList := by rw [h]
  simp [toString, Nat.repr] at h'
  rw [← Nat.ofDigitChars_ten_toDigits (n := n), ← Nat.ofDigitChars_ten_toDigits (n := m), h']

theorem iterName_inj {f : Name} {n m : Nat} (h : iterName f n = iterName f m) : n = m := by
  apply natToString_inj
  simpa [iterName, String.append_assoc] using h

theorem iterName_ne (f : Name) (n : Nat) : iterName f n ≠ f := by
  intro h
  have := congrArg String.length h
  have h1 : "^".length = 1 := rfl
  simp [iterName, String.length_append] at this
  omega

/-- `g` looks like `f^...`. -/
def iterPrefixed (f g : Name) : Bool := (f ++ "^").toList.isPrefixOf g.toList

theorem iterPrefixed_iterName (f : Name) (n : Nat) : iterPrefixed f (iterName f n) = true := by
  simp [iterPrefixed, iterName, List.isPrefixOf_iff_prefix]

theorem ne_iterName {f g : Name} (h : iterPrefixed f g = false) (n : Nat) : iterName f n ≠ g := by
  rintro rfl
  simp [iterPrefixed_iterName] at h

/-! ## Symbol measures -/

mutual
def cnt (μ : Name → Nat) : Term → Nat
  | .var .. => 0
  | .const c _ => μ c
  | .app f as => μ f + cntL μ as
def cntL (μ : Name → Nat) : List Term → Nat
  | [] => 0
  | t :: ts => cnt μ t + cntL μ ts
end

theorem cntL_append (μ : Name → Nat) (xs ys : List Term) :
    cntL μ (xs ++ ys) = cntL μ xs + cntL μ ys := by
  induction xs with
  | nil => simp [cntL]
  | cons x xs ih => simp [cntL, ih]; omega

/-- The axioms that delete or merge operator occurrences have weight zero. -/
structure MeasureOk (M : Module) (μ : Name → Nat) : Prop where
  assoc : ∀ d ∈ M.ops, Attr.assoc ∈ d.attrs → μ d.name = 0
  idOp : ∀ d ∈ M.ops, ∀ e, Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs →
    μ d.name = 0 ∧ cnt μ e = 0
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs →
    μ (iterName d.name 1) = μ d.name ∧ ∀ n, μ (iterName d.name (n + 2)) = μ d.name + μ (iterName d.name (n + 1))

theorem axEq_cnt {M : Module} {μ : Name → Nat} (h : MeasureOk M μ) {t u : Term} :
    AxEq M t u → cnt μ t = cnt μ u
  | .refl => rfl
  | .symm h' => (axEq_cnt h h').symm
  | .trans h₁ h₂ => (axEq_cnt h h₁).trans (axEq_cnt h h₂)
  | .cong h' => by simp [cnt, cntL_append, cntL, axEq_cnt h h']
  | .assoc hd hn ha .. => by
    subst hn; simp [cnt, cntL_append, cntL, h.assoc _ hd ha] <;> omega
  | .comm .. => by simp [cnt, cntL]; omega
  | .leftId hd hn he _ => by
    obtain ⟨h₁, h₂⟩ := h.idOp _ hd _ (he.elim .inl (.inr ∘ .inl))
    subst hn; simp [cnt, cntL, h₁, h₂]
  | .rightId hd hn he _ => by
    obtain ⟨h₁, h₂⟩ := h.idOp _ hd _ (he.elim .inl (.inr ∘ .inr))
    subst hn; simp [cnt, cntL, h₁, h₂]
  | .iter1 hd hn ha _ => by subst hn; simp [cnt, cntL, (h.iter _ hd ha).1]
  | .iterSucc hd hn ha _ => by subst hn; simp [cnt, cntL, (h.iter _ hd ha).2]; omega

/-! ## Occurrence of one operator -/

def ind (g : Name) (x : Name) : Nat := if x = g then 1 else 0

theorem pos_app_self (f : Name) (as : List Term) : 0 < cnt (ind f) (.app f as) := by
  rw [cnt]; simp [ind]; omega

/-- No axiom can delete an occurrence of `g`. -/
structure PosOk (M : Module) (g : Name) : Prop where
  idOp : ∀ d ∈ M.ops, ∀ e, Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs →
    d.name ≠ g ∧ cnt (ind g) e = 0
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name ≠ g ∧ ∀ n, iterName d.name n ≠ g

theorem axEq_pos {M : Module} {g : Name} (h : PosOk M g) {t u : Term} :
    AxEq M t u → (0 < cnt (ind g) t ↔ 0 < cnt (ind g) u)
  | .refl => .rfl
  | .symm h' => (axEq_pos h h').symm
  | .trans h₁ h₂ => (axEq_pos h h₁).trans (axEq_pos h h₂)
  | .cong (a := a) (b := b) h' => by
    have := axEq_pos h h'
    simp only [cnt, cntL_append, cntL]
    rcases Nat.eq_zero_or_pos (cnt (ind g) a) with ha | ha <;>
      rcases Nat.eq_zero_or_pos (cnt (ind g) b) with hb | hb
    · constructor <;> intro <;> omega
    · exact absurd (this.mpr hb) (by omega)
    · exact absurd (this.mp ha) (by omega)
    · constructor <;> intro <;> omega
  | .assoc (d := d) hd hn ha .. => by
    subst hn
    by_cases hg : d.name = g <;> simp [cnt, cntL_append, cntL, ind, hg] <;> omega
  | .comm .. => by simp [cnt, cntL]; omega
  | .leftId hd hn he _ => by
    obtain ⟨h₁, h₂⟩ := h.idOp _ hd _ (he.elim .inl (.inr ∘ .inl))
    subst hn; simp [cnt, cntL, ind, h₁, h₂]
  | .rightId hd hn he _ => by
    obtain ⟨h₁, h₂⟩ := h.idOp _ hd _ (he.elim .inl (.inr ∘ .inr))
    subst hn; simp [cnt, cntL, ind, h₁, h₂]
  | .iter1 hd hn ha _ => by
    obtain ⟨h₁, h₂⟩ := h.iter _ hd ha
    subst hn; simp [cnt, cntL, ind, h₁, h₂]
  | .iterSucc hd hn ha _ => by
    obtain ⟨h₁, h₂⟩ := h.iter _ hd ha
    subst hn; simp [cnt, cntL, ind, h₁, h₂]

theorem cnt_le_cong (μ : Name → Nat) (f : Name) (xs ys : List Term) (a : Term) :
    cnt μ a ≤ cnt μ (.app f (xs ++ a :: ys)) := by
  simp [cnt, cntL_append, cntL]; omega

theorem cnt_subst_head (μ : Name → Nat) (σ : Subst) {p : Term} {g : Name} (h : topOp p = some g) :
    μ g ≤ cnt μ (p.subst σ) := by
  cases p with
  | var => simp [topOp] at h
  | const c s => simp [topOp] at h; subst h; simp [Term.subst, cnt]
  | app f as => simp [topOp] at h; subst h; simp [Term.subst, cnt]

/-! ## Every step needs the head of a left-hand side -/

/-- Operators at the top of some equation's left-hand side, or built-in non-constructors. -/
def EqHead (M : Module) (g : Name) : Prop :=
  (∃ st ∈ M.eqs, topOp st.lhs = some g) ∨ (∃ d ∈ M.ops, d.name = g ∧ IsSpecial d ∧ Attr.ctor ∉ d.attrs)

def RlHead (M : Module) (g : Name) : Prop := ∃ r ∈ M.rls, topOp r.lhs = some g

theorem eqStep_head {M : Module} {E : Engine} (hE : E.Sound M) (hp : ∀ g, EqHead M g → PosOk M g)
    (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none) {t u : Term} :
    EqStep M E t u → ∃ g, EqHead M g ∧ 0 < cnt (ind g) t
  | .top (.ordinary (st := st) (σ := σ) he _ hm _) => by
    obtain ⟨g, hg⟩ : ∃ g, topOp st.lhs = some g := Option.ne_none_iff_exists'.mp (hr st he)
    have hH : EqHead M g := .inl ⟨st, he, hg⟩
    refine ⟨g, hH, (axEq_pos (hp g hH) hm.2).mp ?_⟩
    have := cnt_subst_head (ind g) σ hg
    simp [ind] at this; omega
  | .top (.owise (f := f) he _ htop _ _ _ _ _) => by
    have hH : EqHead M f := .inl ⟨_, he, htop⟩
    exact ⟨f, hH, pos_app_self _ _⟩
  | .builtin h => by
    obtain ⟨f, as, d, rfl, hd, hn, hs, hc⟩ := hE.builtin_special h
    exact ⟨f, .inr ⟨d, hd, hn, hs, hc⟩, pos_app_self _ _⟩
  | .cong h' => by
    obtain ⟨g, hg, hc⟩ := eqStep_head hE hp hr h'
    exact ⟨g, hg, Nat.lt_of_lt_of_le hc (cnt_le_cong _ _ _ _ _)⟩
  | .ax h₁ h₂ => by
    obtain ⟨g, hg, hc⟩ := eqStep_head hE hp hr h₂
    exact ⟨g, hg, (axEq_pos (hp g hg) h₁).mpr hc⟩

/-! ## Rule steps need the head of a rule's left-hand side -/

/-- What `rjOne_head` says about each judgment of `RJ`. -/
def OneHead (M : Module) : RJudg → Prop
  | .one t _ => ∃ g, RlHead M g ∧ 0 < cnt (ind g) t
  | _ => True

theorem rj_head {M : Module} {E : Engine} (hp : ∀ g, RlHead M g → PosOk M g)
    (hr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) {j : RJudg} (h : RJ M E j) : OneHead M j := by
  induction h with
  | top hr' hm _ _ =>
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp (hr _ hr')
    have hH : RlHead M g := ⟨_, hr', hg⟩
    exact ⟨g, hH, (axEq_pos (hp g hH) hm.2).mp
      (Nat.lt_of_lt_of_le (by simp [ind]) (cnt_subst_head (ind g) _ hg))⟩
  | cong _ _ ih =>
    obtain ⟨g, hg, hc⟩ := ih
    exact ⟨g, hg, Nat.lt_of_lt_of_le hc (cnt_le_cong _ _ _ _ _)⟩
  | ax h₁ _ ih =>
    obtain ⟨g, hg, hc⟩ := ih
    exact ⟨g, hg, (axEq_pos (hp g hg) h₁).mpr hc⟩
  | _ => trivial

theorem rjOne_head {M : Module} {E : Engine} (hp : ∀ g, RlHead M g → PosOk M g)
    (hr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) {t u : Term} (h : RJ M E (.one t u)) :
    ∃ g, RlHead M g ∧ 0 < cnt (ind g) t :=
  rj_head hp hr h

/-! ## Terms whose operators all satisfy a test -/

mutual
def allNames (p : Name → Bool) : Term → Bool
  | .var .. => true
  | .const c _ => p c
  | .app f as => p f && allNamesL p as
def allNamesL (p : Name → Bool) : List Term → Bool
  | [] => true
  | t :: ts => allNames p t && allNamesL p ts
end

mutual
theorem cnt_zero {μ : Name → Nat} {p : Name → Bool} (hp : ∀ x, p x = true → μ x = 0) :
    ∀ t, allNames p t = true → cnt μ t = 0
  | .var .., _ => by simp [cnt]
  | .const c _, h => by simp [allNames] at h; simp [cnt, hp c h]
  | .app f as, h => by
    simp [allNames] at h; simp [cnt, hp f h.1, cntL_zero hp as h.2]
theorem cntL_zero {μ : Name → Nat} {p : Name → Bool} (hp : ∀ x, p x = true → μ x = 0) :
    ∀ ts, allNamesL p ts = true → cntL μ ts = 0
  | [], _ => by simp [cntL]
  | t :: ts, h => by
    simp [allNamesL] at h; simp [cntL, cnt_zero hp t h.1, cntL_zero hp ts h.2]
end

/-! ## Natural number literals -/

/-- Not `0`, `s_` or `s_^k`. -/
def notNatName (g : Name) : Bool := g != "0" && g != "s_" && !iterPrefixed "s_" g

theorem cnt_natLit_ind {g : Name} (h : notNatName g = true) (n : Nat) : cnt (ind g) (natLit n) = 0 := by
  simp [notNatName] at h
  obtain ⟨⟨h0, hs⟩, hi⟩ := h
  have hi' := ne_iterName (f := "s_") (g := g) (by simpa using hi)
  rcases n with _ | _ | n <;> simp [natLit, cnt, cntL, ind, Ne.symm h0, Ne.symm hs, hi']

theorem natLit_occ {g : Name} {n : Nat} (h : 0 < cnt (ind g) (natLit n)) : notNatName g = false := by
  cases hn : notNatName g
  · rfl
  · rw [cnt_natLit_ind hn] at h; exact absurd h (Nat.lt_irrefl 0)

open Classical in
/-- `s_^k` weighs `k`; other operators weigh nothing. -/
noncomputable def sWeight (g : Name) : Nat :=
  if g = "s_" then 1 else if h : ∃ k, iterName "s_" k = g then Classical.choose h else 0

theorem sWeight_iter (k : Nat) : sWeight (iterName "s_" k) = k := by
  have h : ∃ k', iterName "s_" k' = iterName "s_" k := ⟨k, rfl⟩
  rw [sWeight, if_neg (iterName_ne _ _), dif_pos h]
  exact iterName_inj (Classical.choose_spec h)

theorem sWeight_s : sWeight "s_" = 1 := by simp [sWeight]

theorem sWeight_zero {g : Name} (hs : g ≠ "s_") (hi : iterPrefixed "s_" g = false) :
    sWeight g = 0 := by
  rw [sWeight, if_neg hs, dif_neg]
  rintro ⟨k, hk⟩
  exact ne_iterName hi k hk

theorem cnt_natLit (n : Nat) : cnt sWeight (natLit n) = n := by
  have h0 : sWeight "0" = 0 := sWeight_zero (by decide) (by decide)
  rcases n with _ | _ | n <;> simp [natLit, cnt, cntL, h0, sWeight_s, sWeight_iter]

theorem natLit_inj {M : Module} (h : MeasureOk M sWeight) {n m : Nat}
    (hax : AxEq M (natLit n) (natLit m)) : n = m := by
  simpa [cnt_natLit] using axEq_cnt h hax

/-- Literals are canonical if no equation and no built-in can start at `0`, `s_`, `s_^k`. -/
theorem natLit_canonical {M : Module} {E : Engine} (hE : E.Sound M)
    (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none)
    (hh : ∀ g, EqHead M g → notNatName g = true) (n : Nat) : Canonical M E (natLit n) := by
  intro u h
  obtain ⟨g, hg, hc⟩ := eqStep_head hE hp hr h
  exact absurd (hh g hg) (by simp [natLit_occ hc])

/-- No rule applies to a term equal to a literal. -/
theorem natLit_noRule {M : Module} {E : Engine} (hp : ∀ g, RlHead M g → PosOk M g)
    (hr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) (hh : ∀ g, RlHead M g → notNatName g = true)
    {t u : Term} {n : Nat} (hax : AxEq M t (natLit n)) : ¬ RJ M E (.one t u) := by
  intro h
  obtain ⟨g, hg, hc⟩ := rjOne_head hp hr h
  have := natLit_occ ((axEq_pos (hp g hg) hax).mp hc)
  simp [hh g hg] at this

/-- From a term equal to a literal, zero or more transitions stay where they are. -/
theorem natLit_star {M : Module} {E : Engine} (hp : ∀ g, RlHead M g → PosOk M g)
    (hr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) (hh : ∀ g, RlHead M g → notNatName g = true)
    {t w : Term} {n : Nat} (hax : AxEq M t (natLit n)) (h : RJ M E (.star t w)) : w = t := by
  cases h with
  | refl => rfl
  | trans h _ => cases h with
    | step h₁ _ => exact (natLit_noRule hp hr hh hax h₁).elim

/-! ## Integer literals

`-_` is a constructor on nonzero naturals and a built-in function elsewhere, so its occurrence
alone does not decide whether a term is canonical. `NegOk` says that every `-_` in a term is
the sign of a literal. -/

mutual
def NegOk (M : Module) : Term → Prop
  | .var .. => True
  | .const .. => True
  | .app f as => (f = "-_" → ∃ a n, as = [a] ∧ AxEq M a (natLit (n + 1))) ∧ NegOkL M as
def NegOkL (M : Module) : List Term → Prop
  | [] => True
  | t :: ts => NegOk M t ∧ NegOkL M ts
end

theorem negOkL_append {M : Module} {xs ys : List Term} :
    NegOkL M (xs ++ ys) ↔ NegOkL M xs ∧ NegOkL M ys := by
  induction xs with
  | nil => simp [NegOkL]
  | cons x xs ih => simp [NegOkL, ih, and_assoc]

theorem negOkL_iff {M : Module} {ts : List Term} : NegOkL M ts ↔ ∀ t ∈ ts, NegOk M t := by
  induction ts with
  | nil => simp [NegOkL]
  | cons t ts ih => simp [NegOkL, ih]

/-- No axiom is about `-_`; identities are constants. -/
structure NegMod (M : Module) : Prop where
  ax : ∀ d ∈ M.ops, d.name = "-_" → Attr.assoc ∉ d.attrs ∧ Attr.comm ∉ d.attrs ∧ Attr.iter ∉ d.attrs ∧
    ∀ e, Attr.id e ∉ d.attrs ∧ Attr.leftId e ∉ d.attrs ∧ Attr.rightId e ∉ d.attrs
  idConst : ∀ d ∈ M.ops, ∀ e, Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs →
    ∃ c s, e = .const c s
  iterS : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name = "s_"
  /-- An equation for `-_` needs another defined operator below it (`- (I / N) = ...`). -/
  eqBelow : ∀ st ∈ M.eqs, topOp st.lhs = some "-_" → Attr.owise ∉ st.attrs ∧
    ∃ g as, st.lhs = .app "-_" [.app g as] ∧ (∃ d ∈ M.ops, d.name = g ∧ IsSpecial d ∧ Attr.ctor ∉ d.attrs) ∧ g ≠ "-_"

theorem natLit_negOk {M : Module} (n : Nat) : NegOk M (natLit n) := by
  rcases n with _ | _ | n
  · simp [natLit, NegOk]
  · simp [natLit, NegOk, NegOkL]
  · have : iterName "s_" (n + 2) ≠ "-_" := ne_iterName (by decide) _
    simp [natLit, NegOk, NegOkL, this]

theorem axEq_negOk {M : Module} (hM : NegMod M) {t u : Term} : AxEq M t u → (NegOk M t ↔ NegOk M u)
  | .refl => .rfl
  | .symm h => (axEq_negOk hM h).symm
  | .trans h₁ h₂ => (axEq_negOk hM h₁).trans (axEq_negOk hM h₂)
  | .cong (a := a) (b := b) (f := f) (xs := xs) (ys := ys) h => by
    have ih := axEq_negOk hM h
    simp only [NegOk, negOkL_append, NegOkL, ih]
    refine and_congr_left fun _ => imp_congr_right fun _ => ?_
    have key : ∀ {a b : Term}, AxEq M a b → (∃ c n, xs ++ a :: ys = [c] ∧ AxEq M c (natLit (n + 1))) →
        ∃ c n, xs ++ b :: ys = [c] ∧ AxEq M c (natLit (n + 1)) := by
      rintro a b hab ⟨c, n, he, hc⟩
      have hl := congrArg List.length he
      simp at hl
      obtain rfl := List.eq_nil_of_length_eq_zero (l := xs) (by omega)
      obtain rfl := List.eq_nil_of_length_eq_zero (l := ys) (by omega)
      simp at he; subst he
      exact ⟨b, n, rfl, hab.symm.trans hc⟩
    exact ⟨key h, key h.symm⟩
  | .assoc (f := f) (xs := xs) (ys := ys) (zs := zs) hd hn ha _ _ _ => by
    have hf : f ≠ "-_" := fun h => (hM.ax _ hd (hn.trans h)).1 ha
    simp [NegOk, negOkL_append, NegOkL, hf, and_assoc]
  | .comm (f := f) hd hn ha _ _ => by
    have hf : f ≠ "-_" := fun h => (hM.ax _ hd (hn.trans h)).2.1 ha
    simp [NegOk, NegOkL, hf, and_comm]
  | .leftId (f := f) (e := e) hd hn he _ => by
    have hf : f ≠ "-_" := fun h => by
      obtain ⟨h1, h2, _⟩ := (hM.ax _ hd (hn.trans h)).2.2.2 e
      exact he.elim h1 h2
    obtain ⟨c, s, rfl⟩ := hM.idConst _ hd _ (he.elim .inl (.inr ∘ .inl))
    simp [NegOk, NegOkL, hf]
  | .rightId (f := f) (e := e) hd hn he _ => by
    have hf : f ≠ "-_" := fun h => by
      obtain ⟨h1, _, h2⟩ := (hM.ax _ hd (hn.trans h)).2.2.2 e
      exact he.elim h1 h2
    obtain ⟨c, s, rfl⟩ := hM.idConst _ hd _ (he.elim .inl (.inr ∘ .inr))
    simp [NegOk, NegOkL, hf]
  | .iter1 hd hn ha _ => by
    have := hM.iterS _ hd ha
    subst hn; rw [this]
    simp [NegOk, NegOkL, ne_iterName (f := "s_") (g := "-_") (by decide)]
  | .iterSucc hd hn ha _ => by
    have := hM.iterS _ hd ha
    subst hn; rw [this]
    simp [NegOk, NegOkL, ne_iterName (f := "s_") (g := "-_") (by decide)]

/-- A step of a term whose `-_` are all signs needs the head of another left-hand side. -/
theorem eqStep_head' {M : Module} {E : Engine} (hE : E.Sound M) (hM : NegMod M)
    (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none) {t u : Term} :
    EqStep M E t u → NegOk M t → ∃ g, EqHead M g ∧ g ≠ "-_" ∧ 0 < cnt (ind g) t
  | .top (.ordinary (st := st) (σ := σ) he _ hm _), _ => by
    obtain ⟨g, hg⟩ : ∃ g, topOp st.lhs = some g := Option.ne_none_iff_exists'.mp (hr st he)
    by_cases hneg : g = "-_"
    · subst hneg
      obtain ⟨_, g', as, hl, hd, hne⟩ := hM.eqBelow _ he hg
      have hH : EqHead M g' := .inr hd
      refine ⟨g', hH, hne, (axEq_pos (hp g' hH) hm.2).mp ?_⟩
      rw [hl]
      simp [Term.subst, Term.substs, cnt, cntL, ind]; omega
    · have hH : EqHead M g := .inl ⟨st, he, hg⟩
      refine ⟨g, hH, hneg, (axEq_pos (hp g hH) hm.2).mp ?_⟩
      have := cnt_subst_head (ind g) σ hg
      simp [ind] at this; omega
  | .top (.owise (f := f) he ho htop _ _ _ _ _), _ =>
    ⟨f, .inl ⟨_, he, htop⟩, fun h => (hM.eqBelow _ he (h ▸ htop)).1 ho, pos_app_self _ _⟩
  | .builtin h, hn => by
    obtain ⟨f, as, d, rfl, hd, hn', hs, hc⟩ := hE.builtin_special h
    refine ⟨f, .inr ⟨d, hd, hn', hs, hc⟩, ?_, pos_app_self _ _⟩
    rintro rfl
    simp only [NegOk, forall_const] at hn
    obtain ⟨⟨a, n, rfl, ha⟩, _⟩ := hn
    exact hE.neg_literal n ha h
  | .cong h', hn => by
    simp only [NegOk, negOkL_append, NegOkL] at hn
    obtain ⟨g, hg, hne, hc⟩ := eqStep_head' hE hM hp hr h' hn.2.2.1
    exact ⟨g, hg, hne, Nat.lt_of_lt_of_le hc (cnt_le_cong _ _ _ _ _)⟩
  | .ax h₁ h₂, hn => by
    obtain ⟨g, hg, hne, hc⟩ := eqStep_head' hE hM hp hr h₂ ((axEq_negOk hM h₁).mp hn)
    exact ⟨g, hg, hne, (axEq_pos (hp g hg) h₁).mpr hc⟩

end Maude
