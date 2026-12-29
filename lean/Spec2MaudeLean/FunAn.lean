import Spec2MaudeLean.FunCo

/-!
# Nested conjunctions (step H7 of `PLAN.md`)

`_and_` is associative and commutative. A conjunction of stuck conditions, however nested, does not reduce and has no sort
(`at_can`, `at_ns`), so it is not `true`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Check (isOwiseB)
open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- A tree of applications of `g` with the leaves `L`. -/
inductive AT (g : Name) (L : Term → Prop) : Term → Prop
  | leaf (h : L t) : AT g L t
  | app (hne : ts ≠ []) (h : ∀ t ∈ ts, AT g L t) : AT g L (.app g ts)

/-- What the leaves satisfy. -/
structure AfOk (M : Module) (E : Engine) (g : Name) (L : Term → Prop) : Prop where
  ax : ∀ {t u}, AxEq M t u → L t → L u
  ng : ∀ {as}, ¬ L (.app g as)
  nx : ∀ {as}, ¬ L (.app "_xor_" as)
  ns : ∀ {t s}, L t → isKind s = false → ¬ HasSort M t s
  can : ∀ {t}, L t → Canonical M E t

/-- The declarations and the equations of `g`. -/
def pairD (M : Module) (g : Name) : Bool :=
  (M.ops.all fun d => d.name != g || (!d.domain.isEmpty && d.domain.all fun s => !isKind s && s != "Universal")) &&
  M.eqs.all fun q => decide (topOp q.lhs ≠ some g) || !(q.attrs.any isOwiseB)

section
variable {M : Module} {E : Engine} {g : Name} {L : Term → Prop}

mutual
theorem at_ax (h : PairOp M g) (hL : AfOk M E g L) : AxEq M t u → (AT g L t → AT g L u) ∧ (AT g L u → AT g L t)
  | .refl => ⟨id, id⟩
  | .symm h' => (at_ax h hL h').symm
  | .trans h₁ h₂ => ⟨fun hp => (at_ax h hL h₂).1 ((at_ax h hL h₁).1 hp), fun hp => (at_ax h hL h₁).2 ((at_ax h hL h₂).2 hp)⟩
  | .cong (f := f) (xs := xs) (ys := ys) h' => by
    have ih := at_ax h hL h'
    constructor
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.cong h') hl)
      | app _ hs =>
        refine .app (by simp) fun t ht => ?_
        simp only [List.mem_append, List.mem_cons] at ht hs
        rcases ht with ht | rfl | ht
        exacts [hs t (.inl ht), ih.1 (hs _ (.inr (.inl rfl))), hs t (.inr (.inr ht))]
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.symm (.cong h')) hl)
      | app _ hs =>
        refine .app (by simp) fun t ht => ?_
        simp only [List.mem_append, List.mem_cons] at ht hs
        rcases ht with ht | rfl | ht
        exacts [hs t (.inl ht), ih.2 (hs _ (.inr (.inl rfl))), hs t (.inr (.inr ht))]
  | .assoc (f := f) (xs := xs) (ys := ys) (zs := zs) hd hn ha hk hy hxz => by
    constructor
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.assoc hd hn ha hk hy hxz) hl)
      | app _ hs =>
        have h1 : ∀ t ∈ ys, AT g L t := by
          cases hs (.app g ys) (by simp) with
          | leaf hl => exact (hL.ng hl).elim
          | app _ h => exact h
        refine .app (by simp only [ne_eq, List.append_eq_nil_iff, not_and]; intro h; exact fun h' => hxz (by simp [h.1, h'])) fun t ht => ?_
        simp only [List.mem_append] at ht
        rcases ht with (ht | ht) | ht
        exacts [hs t (by simp [ht]), h1 t ht, hs t (by simp [ht])]
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.symm (.assoc hd hn ha hk hy hxz)) hl)
      | app _ hs =>
        refine .app (by simp) fun t ht => ?_
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with ht | rfl | ht
        · exact hs t (by simp [ht])
        · exact .app (by rintro rfl; simp at hy) fun t ht => hs t (by simp [ht])
        · exact hs t (by simp [ht])
  | .comm hd hn ha ha' hb => by
    constructor
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.comm hd hn ha ha' hb) hl)
      | app _ hs => exact .app (by simp) fun t ht => hs t (by simp at ht ⊢; exact ht.symm)
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.symm (.comm hd hn ha ha' hb)) hl)
      | app _ hs => exact .app (by simp) fun t ht => hs t (by simp at ht ⊢; exact ht.symm)
  | .leftId (e := e) hd hn he hk => by
    have hi := h.idOp _ hd e (by tauto)
    have hq := at_kind h hL hk
    constructor
    · intro hp
      generalize hw : Term.app _ [e, _] = w at hp
      cases hp with
      | leaf hl => subst hw; exact .leaf (hL.ax (.leftId hd hn he hk) hl)
      | app _ hs => simp only [Term.app.injEq] at hw; exact (hi.1 (hn.trans hw.1)).elim
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.symm (.leftId hd hn he hk)) hl)
      | app hne hs => obtain ⟨d', h1, h2, h3⟩ := hq ⟨_, rfl⟩ (.app hne hs); exact (hi.2 d' h1 h2 h3).elim
  | .rightId (e := e) hd hn he hk => by
    have hi := h.idOp _ hd e (by tauto)
    have hq := at_kind h hL hk
    constructor
    · intro hp
      generalize hw : Term.app _ [_, e] = w at hp
      cases hp with
      | leaf hl => subst hw; exact .leaf (hL.ax (.rightId hd hn he hk) hl)
      | app _ hs => simp only [Term.app.injEq] at hw; exact (hi.1 (hn.trans hw.1)).elim
    · intro hp
      cases hp with
      | leaf hl => exact .leaf (hL.ax (.symm (.rightId hd hn he hk)) hl)
      | app hne hs => obtain ⟨d', h1, h2, h3⟩ := hq ⟨_, rfl⟩ (.app hne hs); exact (hi.2 d' h1 h2 h3).elim
  | .iter1 (d := d) hd hn ha' hk => by
    have hi := h.iter _ hd ha'
    subst hn
    constructor
    · intro hp
      generalize hw : Term.app _ [_] = w at hp
      cases hp with
      | leaf hl => subst hw; exact .leaf (hL.ax (.iter1 hd rfl ha' hk) hl)
      | app _ hs => simp only [Term.app.injEq] at hw; exact (hi.2 _ hw.1).elim
    · intro hp
      generalize hw : Term.app _ [_] = w at hp
      cases hp with
      | leaf hl => subst hw; exact .leaf (hL.ax (.symm (.iter1 hd rfl ha' hk)) hl)
      | app _ hs => simp only [Term.app.injEq] at hw; exact (hi.1 hw.1).elim
  | .iterSucc (d := d) hd hn ha' hk => by
    have hi := h.iter _ hd ha'
    subst hn
    constructor
    · intro hp
      generalize hw : Term.app _ [_] = w at hp
      cases hp with
      | leaf hl => subst hw; exact .leaf (hL.ax (.iterSucc hd rfl ha' hk) hl)
      | app _ hs => simp only [Term.app.injEq] at hw; exact (hi.2 _ hw.1).elim
    · intro hp
      generalize hw : Term.app _ [_] = w at hp
      cases hp with
      | leaf hl => subst hw; exact .leaf (hL.ax (.symm (.iterSucc hd rfl ha' hk)) hl)
      | app _ hs => simp only [Term.app.injEq] at hw; exact (hi.1 hw.1).elim
theorem at_sort (h : PairOp M g) (hL : AfOk M E g L) : HasSort M t s → (∃ ts, t = .app g ts) → AT g L t → ∃ d ∈ M.ops, d.name = g ∧ SameKind M (baseSort d.range) (baseSort s)
  | .const, ⟨_, he⟩, _ => by cases he
  | .app hd hn _ _ _, ⟨_, he⟩, _ => by simp only [Term.app.injEq] at he; exact ⟨_, hd, hn.trans he.1, .refl⟩
  | .poly hd hn _ _ _ hr, ⟨_, he⟩, _ => by simp only [Term.app.injEq] at he; exact (h.poly _ hd (hn.trans he.1) hr).elim
  | .sub h' hs, hp, ht => by obtain ⟨d, h1, h2, h3⟩ := at_sort h hL h' hp ht; exact ⟨d, h1, h2, h3.trans' ((SameKind.up hs .refl).base h.nk)⟩
  | .mb hq _, ⟨_, he⟩, _ => by
    obtain ⟨f, bs, ht, hf⟩ := h.mbs _ hq
    rw [ht] at he; simp only [Term.subst, Term.app.injEq] at he; exact (hf he.1).elim
  | .ax h' h'', ⟨_, he⟩, ht => by
    have hu := (at_ax h hL h').1 ht
    refine at_sort h hL h'' ?_ hu
    subst he
    cases hu with
    | leaf hl => exact (hL.ng (hL.ax h'.symm hl)).elim
    | app => exact ⟨_, rfl⟩
theorem at_kind (h : PairOp M g) (hL : AfOk M E g L) : InKind M t s → (∃ ts, t = .app g ts) → AT g L t → ∃ d ∈ M.ops, d.name = g ∧ SameKind M (baseSort d.range) (baseSort s)
  | .mk h' hs, hp, ht => by obtain ⟨d, h1, h2, h3⟩ := at_sort h hL h' hp ht; exact ⟨d, h1, h2, h3.trans' hs⟩
end

mutual
/-- A conjunction of stuck conditions has no sort. -/
theorem at_ns (h : PairOp M g) (hL : AfOk M E g L) (hd : pairD M g = true) : HasSort M t s → AT g L t → isKind s = false → False
  | .const, ht, hk => by cases ht with | leaf hl => exact hL.ns hl hk .const
  | .app hd' hn hl hf hr, ht, hk => by
    have ih := fun i a s h1 h2 => at_fit h hL hd (hf i a s h1 h2)
    generalize hw : Term.app _ _ = w at ht
    cases ht with
    | leaf hl' => subst hw; exact hL.ns hl' hk (.app hd' hn hl hf hr)
    | app hne hs =>
      simp only [Term.app.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw
      simp only [pairD, Bool.and_eq_true, List.all_eq_true] at hd
      have h1 := hd.1 _ hd'
      simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h1
      have h0 := List.length_pos_iff.mpr hne
      have h2 := h1.2 _ (List.getElem_mem (by omega : 0 < _))
      exact ih 0 _ _ (List.getElem?_eq_getElem h0) (List.getElem?_eq_getElem (by omega)) (hs _ (List.getElem_mem h0)) h2.1 h2.2
  | .poly hd' hn hl hf hu hr, ht, hk => by
    generalize hw : Term.app _ _ = w at ht
    cases ht with
    | leaf hl' => subst hw; exact hL.ns hl' hk (.poly hd' hn hl hf hu hr)
    | app => simp only [Term.app.injEq] at hw; exact h.poly _ hd' (hn.trans hw.1) hr
  | .sub h' hs, ht, hk => at_ns h hL hd h' ht (h.nk _ hs).1
  | .mb hq hh, ht, hk => by
    obtain ⟨f, bs, he, hf⟩ := h.mbs _ hq
    generalize hw : Term.subst _ _ = w at ht
    cases ht with
    | leaf hl => subst hw; exact hL.ns hl hk (.mb hq hh)
    | app => rw [he] at hw; simp only [Term.subst, Term.app.injEq] at hw; exact hf hw.1
  | .ax h' h'', ht, hk => at_ns h hL hd h'' ((at_ax h hL h').1 ht) hk
theorem at_fit (h : PairOp M g) (hL : AfOk M E g L) (hd : pairD M g = true) : Fits M t s → AT g L t → isKind s = false → s ≠ "Universal" → False
  | .sort _ _ h', ht, hk, _ => at_ns h hL hd h' ht hk
  | .kind hk' _ _ _, _, hk, _ => by rw [hk'] at hk; cases hk
  | .universal, _, _, hu => hu rfl
end

/-- **It does not reduce.** -/
theorem at_can (hE : E.Sound M) (h : PairOp M g) (hL : AfOk M E g L) (hd : pairD M g = true) (hgx : g ≠ "_xor_") (hr : ∀ q ∈ M.eqs, topOp q.lhs ≠ none)
    (he : ∀ q ∈ M.eqs, topOp q.lhs = some g → ∃ p₁ p₂, q.lhs = .app g [p₁, p₂] ∧ boolP p₁ = true ∧ boolP p₂ = true) (ht : AT g L t) : Canonical M E t := by
  -- no pattern matches
  have pno : ∀ {p : Term} {σ : Maude.Subst}, boolP p = true → SubstOk M σ → (∀ x ∈ p.vars, x ∈ σ.map Prod.fst) → ¬ AT g L (p.subst σ) := by
    intro p σ hp hσ hv h1
    cases p with
    | var X s =>
      simp only [boolP, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hp
      obtain ⟨t, h2⟩ := sig_mem.mp (hv (X, s) (by simp [Term.vars]))
      have h3 : Term.subst σ (.var X s) = t := by simp [Term.subst, h2]
      rw [h3] at h1
      exact at_fit h hL hd (hσ _ _ _ (Sk.other.lookup_mem2 h2)) h1 hp.1 hp.2
    | const c s =>
      simp only [boolP, Bool.not_eq_true'] at hp
      cases h1 with | leaf hl => exact hL.ns hl hp .const
    | app f ps =>
      simp only [boolP, beq_iff_eq] at hp; subst hp
      cases h1 with
      | leaf hl => exact hL.nx hl
      | app => exact hgx rfl
  have key : ∀ {t u}, EqStep M E t u → AT g L t → False := by
    intro t u h'
    induction h' with
    | top h' =>
      intro hp
      cases h' with
      | @ordinary q _ _ _ hq how hmt hc =>
        cases hp with
        | leaf hl => exact hL.can hl _ (.top (.ordinary hq how hmt hc))
        | app hne hs =>
          have h1 := (at_ax h hL hmt.2).2 (.app hne hs)
          have h3 : topOp q.lhs = some g := by
            have := hr q hq
            generalize hl : q.lhs = l at this h1
            cases l with
            | var => simp [topOp] at this
            | const => cases h1 with | leaf h1 => exact (hL.ng (hL.ax (hl ▸ hmt.2) h1)).elim
            | app =>
              simp only [Term.subst] at h1
              generalize hw : Term.app _ _ = w at h1
              cases h1 with
              | leaf h1 => subst hw; have := hmt.2; rw [hl] at this; exact (hL.ng (hL.ax this h1)).elim
              | app => simp only [Term.app.injEq] at hw; simp [topOp, hw.1]
          obtain ⟨p₁, p₂, h4, h5, h6⟩ := he q hq h3
          have hB := hmt.1.2
          rw [h4] at h1 hB
          simp only [Term.subst, Term.substs] at h1
          cases h1 with
          | leaf h1 => exact hL.ng h1
          | app _ h1 => exact pno h5 hmt.1.1 (fun x hx => (hB x).mpr (by simp [Term.vars, Term.varsL, hx])) (h1 _ (by simp))
      | @owise q f as as' σ σ' hq how htop hln hrd hno hmt hc =>
        have hf : f ≠ g := by
          rintro rfl
          simp only [pairD, Bool.and_eq_true, List.all_eq_true] at hd
          have := hd.2 q hq
          simp only [htop, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at this
          exact this _ how rfl
        generalize hw : Term.app f as = w at hp
        cases hp with
        | leaf hl => subst hw; exact hL.can hl _ (.top (.owise hq how htop hln hrd hno hmt hc))
        | app => simp only [Term.app.injEq] at hw; exact hf hw.1
    | builtin h' =>
      intro hp
      cases hp with
      | leaf hl => exact hL.can hl _ (.builtin h')
      | app =>
        obtain ⟨f, cs, d, h1, hd, hn, hs, -⟩ := hE.builtin_special h'
        cases h1; exact h.special d hd hn hs
    | @cong c d f xs ys h' ih =>
      intro hp
      generalize hw : Term.app f _ = w at hp
      cases hp with
      | leaf hl => subst hw; exact hL.can hl _ (.cong h')
      | app _ hs => simp only [Term.app.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw; exact ih (hs _ (by simp))
    | ax h1 _ ih => exact fun hp => ih ((at_ax h hL h1).1 hp)
  exact fun u hu => key hu ht

end

end RuleTr
