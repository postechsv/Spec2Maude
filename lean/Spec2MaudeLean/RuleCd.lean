import Spec2MaudeLean.RuleIe

/-!
# The conditions of a rule (step 13 of `PLAN.md`)

`St O η σ`: Maude's `σ` holds the typed values `η` for the occurrences `O` of the pattern.
`eta_ma`, `eta_il`: such `η` (and `σ`) exist, from a match and from the IL rule.
`BT p e`: the Maude condition `p` and the IL premise `e` have the same truth value.
`pure_sound`, `pure_complete`: rules whose conditions bind no variables.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## The state -/

def Occ.mv : Occ → List (Name × Name)
  | .var v => [(v.X, v.s)]
  | .aux a => [(a.X, a.s)]
  | _ => []

def Occ.iv : Occ → List Id
  | .var v => [v.y]
  | _ => []

structure St (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (R : Rep) (O : List Occ) (η : Id → Exp) (σ : Maude.Subst) : Prop where
  var : ∀ v, .var v ∈ O → WT fr bi S v.τ (η v.y) ∧ Held M R v (η v.y) (Term.subst σ (.var v.X v.s))

theorem mem_flat {O : List Occ} (hn : (O.flatMap Occ.iv).Nodup) (h : .var v ∈ O) (h' : .var v' ∈ O) (e : v.y = v'.y) : v = v' := by
  induction O with
  | nil => cases h
  | cons o O ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    have key : ∀ {v v' : VE}, .var v = o → .var v' ∈ O → v.y = v'.y → False := by
      rintro v v' rfl hm e
      exact h3 v.y (by simp [Occ.iv]) v'.y (List.mem_flatMap.mpr ⟨_, hm, by simp [Occ.iv]⟩) e
    rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
    · rw [← h] at h'; cases h'; rfl
    · exact (key h h' e).elim
    · exact (key h' h e.symm).elim
    · exact ih h2 h h'

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {R : Rep} {F : Name → Prop}

/-- A match gives values. -/
theorem eta_ma {O : List Occ} {σ : Maude.Subst} (η₀ : Id → Exp) (hn : (O.flatMap Occ.iv).Nodup) (hO : ∀ o ∈ O, OccM fr bi S M R σ o) :
    ∃ η, St fr bi S M R O η σ ∧ ∀ y, y ∉ O.flatMap Occ.iv → η y = η₀ y := by
  classical
  have h0 : ∀ y, ∃ a, (∀ v, .var v ∈ O → v.y = y → WT fr bi S v.τ a ∧ Held M R v a (Term.subst σ (.var v.X v.s))) ∧
      (y ∉ O.flatMap Occ.iv → a = η₀ y) := by
    intro y
    by_cases h : ∃ v, .var v ∈ O ∧ v.y = y
    · obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨u, h1, h2⟩ := hO _ hv
      refine ⟨u, fun v' hv' e => ?_, fun h => (h (List.mem_flatMap.mpr ⟨_, hv, by simp [Occ.iv]⟩)).elim⟩
      obtain rfl := mem_flat hn hv' hv e
      exact ⟨h1, h2⟩
    · exact ⟨η₀ y, fun v hv e => (h ⟨v, hv, e⟩).elim, fun _ => rfl⟩
  choose η h1 h2 using h0
  exact ⟨η, ⟨fun v hv => h1 _ v hv rfl⟩, h2⟩

/-- The values of the IL variables. -/
theorem eta_il {O : List Occ} {L : List Id} {ρ : Id → Exp → Prop} (hf : ∀ y w w', ρ y w → ρ y w' → w = w')
    (hs : ∀ y w, ρ y w → ∃ a, IsVal a ∧ w = strip a) (hn : (O.flatMap Occ.iv).Nodup) (hO : ∀ o ∈ O, OccI fr bi S R L ρ o) :
    ∃ η : Id → Exp, (∀ v, .var v ∈ O → WT fr bi S v.τ (η v.y) ∧ (∃ t, Enc R .own v.τ (η v.y) t) ∧ ρ v.y (strip (η v.y))) ∧
      (∀ y w, ρ y w → w = strip (η y)) ∧ ∀ y, IsVal (η y) := by
  classical
  have h0 : ∀ y, ∃ a, (∀ v, .var v ∈ O → v.y = y → WT fr bi S v.τ a ∧ (∃ t, Enc R .own v.τ a t) ∧ ρ y (strip a)) ∧
      (∀ w, ρ y w → w = strip a) ∧ IsVal a := by
    intro y
    by_cases h : ∃ v, .var v ∈ O ∧ v.y = y
    · obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨u, t, h1, h2, h3⟩ := hO _ hv
      refine ⟨u, fun v' hv' e => ?_, fun w hw => hf _ _ _ hw h3, enc_val h2⟩
      obtain rfl := mem_flat hn hv' hv e
      exact ⟨h1, ⟨t, h2⟩, h3⟩
    · have hv : ∀ v, .var v ∈ O → v.y = y → False := fun v hv e => h ⟨v, hv, e⟩
      by_cases h' : ∃ w, ρ y w
      · obtain ⟨w, hw⟩ := h'
        obtain ⟨a, ha, rfl⟩ := hs _ _ hw
        exact ⟨a, fun v h e => (hv v h e).elim, fun w' hw' => hf _ _ _ hw' hw, ha⟩
      · exact ⟨.bool true, fun v h e => (hv v h e).elim, fun w hw => (h' ⟨w, hw⟩).elim, .bool _⟩
  choose η h1 h2 h3 using h0
  exact ⟨η, fun v hv => h1 _ v hv rfl, h2, h3⟩

theorem subst_cons_ne {X s Y r : Name} {t : Term} {σ : Maude.Subst} (h : (X, s) ≠ (Y, r)) :
    Term.subst (((Y, r), t) :: σ) (.var X s) = Term.subst σ (.var X s) := by
  have : ¬ (X = Y ∧ s = r) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
  simp [Term.subst, Maude.Subst.lookup, this]

theorem subst_cons_eq {X s : Name} {t : Term} {σ : Maude.Subst} : Term.subst (((X, s), t) :: σ) (.var X s) = t := by
  simp [Term.subst, Maude.Subst.lookup]

/-- A substitution for the pattern, from terms for its variables. -/
theorem sigma_ex {G : Occ → Term → Prop} : ∀ {O : List Occ}, (O.flatMap Occ.mv).Nodup →
    (∀ o ∈ O, ∀ p ∈ o.mv, ∃ t, G o t ∧ Fits M t p.2) →
    ∃ σ, SubstOk M σ ∧ σ.map Prod.fst = O.flatMap Occ.mv ∧ ∀ o ∈ O, ∀ p ∈ o.mv, G o (Term.subst σ (.var p.1 p.2))
  | [], _, _ => ⟨[], by simp [SubstOk], rfl, by simp⟩
  | o :: O, hn, h => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨-, h2, h3⟩ := hn
    obtain ⟨σ, h4, h5, h6⟩ := sigma_ex h2 fun o ho => h o (List.mem_cons_of_mem _ ho)
    have hone : o.mv = [] ∨ ∃ p, o.mv = [p] := by cases o <;> simp [Occ.mv]
    rcases hone with ho | ⟨⟨X, s⟩, ho⟩
    · refine ⟨σ, h4, by simp [ho, h5], fun o' ho' p hp => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · rw [ho] at hp; cases hp
      · exact h6 o' ho' p hp
    · obtain ⟨t, h7, h8⟩ := h o List.mem_cons_self (X, s) (by simp [ho])
      refine ⟨((X, s), t) :: σ, ?_, by simp [ho, h5], fun o' ho' p hp => ?_⟩
      · intro x r u hm
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; exact h8
        · exact h4 _ _ _ hm
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · rw [ho] at hp; obtain rfl := List.mem_singleton.mp hp
          rw [subst_cons_eq]; exact h7
        · rw [subst_cons_ne]
          · exact h6 o' ho' p hp
          · exact fun e => h3 (X, s) (by simp [ho]) p (List.mem_flatMap.mpr ⟨_, ho', hp⟩) e.symm

/-! ## Values in the conditions -/

/-- `τ` is an alias of `nat`. -/
def AlNat (R : Rep) (τ : Typ) : Prop := ∀ v t, Enc R .own τ v t → ∃ n, v = .num (.nat n) ∧ t = natLit n

variable (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) {T : SrtT} (hT : srtB M R T = true) (O : List Occ) (L : List Id)

/-- `p` and `e` have the same number as value. -/
def NT (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (E : Engine) (R : Rep) (O : List Occ) (L : List Id) (p : Term) (e : Exp) : Prop :=
  ∀ η σ, St fr bi S M R O η σ → (∀ y ∈ L, IsVal (η y)) → ∃ n, EqStar M E (p.subst σ) (natLit n) ∧ EV fr bi S L η e (.num (.nat n))

/-- ... the same truth value. -/
def BT (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (E : Engine) (R : Rep) (O : List Occ) (L : List Id) (p : Term) (e : Exp) : Prop :=
  ∀ η σ, St fr bi S M R O η σ → (∀ y ∈ L, IsVal (η y)) → ∃ b, EqStar M E (p.subst σ) (boolC b) ∧ EV fr bi S L η e (.bool b)

theorem NT.lit (n : ℕ) : NT fr bi S M E R O L (natLit n) (.num (.nat n)) := by
  intro η σ _ _; exact ⟨n, by rw [subst_natLit]; exact .ax .refl, .num _⟩

theorem NT.raw {v : VE} {m : Mixop} (hv : .var v ∈ O) (hk : v.k = .raw m) :
    NT fr bi S M E R O L (.var v.X v.s) (.sel (.acc (.var v.y) (.proj .root m)) 0) := by
  intro η σ h hη
  obtain ⟨n, t₀, h1, -, h2⟩ := held_raw hk (h.var v hv).2
  exact ⟨n, .ax h2, .proj0 hη h1⟩

include hT in
theorem size_star {v : VE} {t : Typ} {η : Id → Exp} {σ : Maude.Subst} (hN : Na M E R F) (hs : St fr bi S M R O η σ) (hv : .var v ∈ O) (hk : v.k = .own)
    (ht : v.τ = .iter t .star) : ∃ us, η v.y = .list us ∧ EqStar M E (.app "size" [Term.subst σ (.var v.X v.s)]) (natLit us.length) := by
  obtain ⟨u, h1, h2⟩ := held_own hk (hs.var v hv).2
  rw [ht] at h1
  obtain ⟨us, ts, h3, rfl, h4, h5⟩ := enc_list_inv h1
  refine ⟨us, h3, ?_⟩
  rw [h4]
  refine hN.size (by rw [← seqT_seqOf]; exact h2) fun u hu => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact (enc_sort hT (h5 i (by omega) hi)).2

include hF hN hT in
theorem NT.len {v : VE} {t t' : Typ} {z : Id} (hv : .var v ∈ O) (hk : v.k = .own) (ht : v.τ = .iter t .star) (hz : z ∉ L) :
    NT fr bi S M E R O L (.app "size" [.var v.X v.s]) (.len (.iter (.var z) .star [.mk z t' (.var v.y)])) := by
  intro η σ h hη
  obtain ⟨us, h1, h2⟩ := size_star hT O hN h hv hk ht
  refine ⟨us.length, h2, ?_⟩
  have := EV.len (Bi := bi) (S := S) (ws := us.map strip) (by
    have := EV.it (Bi := bi) (S := S) (t := t') hF hη h1 (by rw [← h1]; exact wt_val (h.var v hv).1) hz
    simpa [strip, stripL_eq] using this)
  simpa using this

include hN in
theorem canonNat {t : Term} {n : ℕ} (h : EqStar M E t (natLit n)) : ∃ v, E.red t = some v ∧ AxEq M (natLit n) v :=
  hN.hE.red_complete h (hN.natC n)

include hN in
theorem BT.eqN {p q : Term} {e₁ e₂ : Exp} (h₁ : NT fr bi S M E R O L p e₁) (h₂ : NT fr bi S M E R O L q e₂) :
    BT fr bi S M E R O L (.app "_==_" [p, q]) (.cmp (.poly .eq) e₁ e₂) := by
  intro η σ h hη
  obtain ⟨n, h3, h4⟩ := h₁ η σ h hη; obtain ⟨k, h5, h6⟩ := h₂ η σ h hη
  obtain ⟨v, h7, h8⟩ := canonNat hN h3; obtain ⟨w, h9, h10⟩ := canonNat hN h5
  simp only [Term.subst, Term.substs]
  by_cases e : n = k
  · subst e
    exact ⟨true, star_bi (hN.hk.eq_true h7 h9 (h8.symm.trans h10)), .eq h4 h6 (by simp)⟩
  · exact ⟨false, star_bi (hN.hk.eq_false h7 h9 fun hx => e (hN.natI (h8.trans (hx.trans h10.symm)))), .eq h4 h6 (by simp [e])⟩

include hN in
theorem BT.neN {p q : Term} {e₁ e₂ : Exp} (h₁ : NT fr bi S M E R O L p e₁) (h₂ : NT fr bi S M E R O L q e₂) :
    BT fr bi S M E R O L (.app "_=/=_" [p, q]) (.cmp (.poly .ne) e₁ e₂) := by
  intro η σ h hη
  obtain ⟨n, h3, h4⟩ := h₁ η σ h hη; obtain ⟨k, h5, h6⟩ := h₂ η σ h hη
  obtain ⟨v, h7, h8⟩ := canonNat hN h3; obtain ⟨w, h9, h10⟩ := canonNat hN h5
  simp only [Term.subst, Term.substs]
  by_cases e : n = k
  · subst e
    exact ⟨false, star_bi (hN.hk.ne_false h7 h9 (h8.symm.trans h10)), .ne h4 h6 (by simp)⟩
  · exact ⟨true, star_bi (hN.hk.ne_true h7 h9 fun hx => e (hN.natI (h8.trans (hx.trans h10.symm)))), .ne h4 h6 (by simp [e])⟩

include hN in
theorem BT.lt {p q : Term} {e₁ e₂ : Exp} (h₁ : NT fr bi S M E R O L p e₁) (h₂ : NT fr bi S M E R O L q e₂) :
    BT fr bi S M E R O L (.app "_<_" [p, q]) (.cmp (.num .lt) e₁ e₂) := by
  intro η σ h hη
  obtain ⟨n, h3, h4⟩ := h₁ η σ h hη; obtain ⟨k, h5, h6⟩ := h₂ η σ h hη
  simp only [Term.subst, Term.substs]
  refine ⟨decide (n < k), (star2 h3 h5).trans' ?_, .cmpNum h4 h6 rfl⟩
  have := star_bi (M := M) (hN.hk.nat_lt n k)
  simpa [boolC] using this

include hN in
theorem BT.ge {p q : Term} {e₁ e₂ : Exp} (h₁ : NT fr bi S M E R O L p e₁) (h₂ : NT fr bi S M E R O L q e₂) :
    BT fr bi S M E R O L (.app "_>=_" [p, q]) (.cmp (.num .ge) e₁ e₂) := by
  intro η σ h hη
  obtain ⟨n, h3, h4⟩ := h₁ η σ h hη; obtain ⟨k, h5, h6⟩ := h₂ η σ h hη
  simp only [Term.subst, Term.substs]
  refine ⟨decide (n ≥ k), (star2 h3 h5).trans' ?_, .cmpNum h4 h6 rfl⟩
  have := star_bi (M := M) (hN.hk.nat_ge n k)
  simpa [boolC] using this

include hN in
theorem BT.or {p q : Term} {e₁ e₂ : Exp} (h₁ : BT fr bi S M E R O L p e₁) (h₂ : BT fr bi S M E R O L q e₂) :
    BT fr bi S M E R O L (.app "_or_" [p, q]) (.bin (.bool .or) e₁ e₂) := by
  intro η σ h hη
  obtain ⟨n, h3, h4⟩ := h₁ η σ h hη; obtain ⟨k, h5, h6⟩ := h₂ η σ h hη
  simp only [Term.subst, Term.substs]
  exact ⟨n || k, (star2 h3 h5).trans' (hN.or n k), .binBool h4 h6⟩

/-- Encodings are canonical and injective. -/
structure EncP (M : Module) (E : Engine) (R : Rep) : Prop where
  canon : ∀ {τ v t}, Enc R .own τ v t → Canonical M E t
  inj : ∀ {τ v v' t t'}, Enc R .own τ v t → Enc R .own τ v' t' → AxEq M t t' → SameVal v v'

include hF hN in
theorem BT.neNil {v : VE} {t t' : Typ} {z : Id} (hen : EncP M E R) (hv : .var v ∈ O) (hk : v.k = .own) (ht : v.τ = .iter t .star) (hz : z ∉ L) :
    BT fr bi S M E R O L (.app "_=/=_" [.var v.X v.s, R.nilT]) (.cmp (.poly .ne) (.iter (.var z) .star [.mk z t' (.var v.y)]) (.list [])) := by
  intro η σ h hη
  obtain ⟨u, h1, h2⟩ := held_own hk (h.var v hv).2
  rw [ht] at h1
  obtain ⟨us, ts, h3, rfl, h4, h5⟩ := enc_list_inv h1
  have h0 : Enc R .own (.iter t .star) (.list []) R.nilT := .list (ts := []) rfl (by simp)
  obtain ⟨v₁, h7, h8⟩ := hN.hE.red_complete (.ax h2) (hen.canon h1)
  obtain ⟨w, h9, h10⟩ := hN.hE.red_complete (.ax .refl) (hen.canon h0)
  have hE := EV.it (Bi := bi) (S := S) (t := t') hF hη h3 (by rw [← h3]; exact wt_val (h.var v hv).1) hz
  simp only [Term.subst, Term.substs, subst_nilT hN.constE] at h7 ⊢
  by_cases e : us = []
  · subst e
    obtain rfl := List.eq_nil_of_length_eq_zero h4.symm
    exact ⟨false, star_bi (hN.hk.ne_false h7 h9 (h8.symm.trans h10)), .ne hE .nil (by simp [strip, stripL])⟩
  · refine ⟨true, star_bi (hN.hk.ne_true h7 h9 fun hx => e ?_), .ne hE .nil (by simp [strip, stripL_eq, e])⟩
    have h6 := hen.inj h1 h0 (h8.trans (hx.trans h10.symm))
    rw [h3] at h6
    have := sameVal_strip h6
    simpa [strip, stripL_eq] using this

end

end RuleTr
