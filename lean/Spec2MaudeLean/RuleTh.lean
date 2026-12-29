import Spec2MaudeLean.RuleEm

/-!
# Both directions for a translated rule (step 13 of `PLAN.md`)

`RuleT`: the IL rule `lhs ~> rhs` (premises `cs`) and the patterns `P`, `P'` correspond.
`rule_sound`, `rule_complete`: such a rule is translated correctly, if the conditions correspond
(`CondS`, `CondC`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

structure RuleT (S : Store) (R : Rep) (Q Q' : TrP) (τ τ' : Typ) (qv : List (Id × Typ)) (cs : List Exp) (lhs rhs : Exp)
    (P P' : Term) (O₁ O₂ : List Occ) : Prop where
  ok : ∀ q ∈ qv, TyOk S q.2
  nd : (qv.map (·.1)).Nodup
  one : cs.length ≤ 1
  ins : insB (qv.map (·.1)) (.tup [lhs, rhs]) = true
  insc : ∀ c ∈ cs, insB (qv.map (·.1)) c = true
  noc : noc (.tup [lhs, rhs]) = true ∧ ∀ c ∈ cs, noc c = true
  tl : Tr S R (qv.map (·.1)) Q false τ lhs [P] O₁
  tr : Tr S R (qv.map (·.1)) Q' false τ' rhs [P'] O₂

/-- The values `η`, as values without annotations. -/
def VS (L : List Id) (η : Id → Exp) (y : Id) (w : Exp) : Prop := y ∈ L ∧ w = strip (η y)

/-- `σ'` is the substitution after the conditions; `σ''` reads the right-hand side `rt` as the
instance of the pattern `P'` (`σ'' = σ'`, `P' = rt` unless `rt` is a computed variable). -/
def RhsOk (M : Module) (E : Engine) (rt P' : Term) (σ' σ'' : Maude.Subst) : Prop :=
  EqStar M E (rt.subst σ') (P'.subst σ'')

/-- Maude's conditions give values for the IL rule that make its premises true. -/
def CondS (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (R : Rep) (qv : List (Id × Typ)) (cs : List Exp)
    (lt rt P' : Term) (O₁ O₂ : List Occ) (cond : List Cond) : Prop :=
  ∀ σ σ', SubstOk M σ → Binds σ lt → (∀ o ∈ O₁, OccM fr bi S M R σ o) → RJ M E (.cond σ cond σ') →
    ∃ (η : Id → Exp) (σ'' : Maude.Subst), RhsOk M E rt P' σ' σ'' ∧ (∀ q ∈ qv, IsVal (η q.1) ∧ Holds fr bi (.okExp (storeenv S) (η q.1) q.2)) ∧
      (∀ o ∈ O₁, OccA fr bi S M R (qv.map (·.1)) (VS (qv.map (·.1)) η) η σ o ∧ OccP fr bi S M (qv.map (·.1)) η σ o) ∧
      (∀ o ∈ O₂, OccA fr bi S M R (qv.map (·.1)) (VS (qv.map (·.1)) η) η σ'' o ∧ OccP fr bi S M (qv.map (·.1)) η σ'' o) ∧
      ∀ c ∈ cs, ∀ c', Ins (qv.map (·.1)) [] (VOf (qv.map (·.1)) η) c c' → Holds fr bi (.reduceExp S c' (some (.bool true)))

/-- The values of the IL variables give a match that satisfies Maude's conditions. `O₃`: what is
known of the result. -/
def CondC (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (R : Rep) (L : List Id) (cs : List Exp)
    (lt rt P' : Term) (O₁ O₂ O₃ : List Occ) (cond : List Cond) : Prop :=
  ∀ ρ : Id → Exp → Prop, (∀ y w w', ρ y w → ρ y w' → w = w') → (∀ y w, ρ y w → ∃ a, IsVal a ∧ w = strip a) → (∀ o ∈ O₁, OccI fr bi S R L ρ o) →
    (∀ o ∈ O₃, OccI fr bi S R L ρ o) →
    (∀ c ∈ cs, Den fr bi S L ρ c (.bool true)) →
    ∃ (η : Id → Exp) (σ σ' σ'' : Maude.Subst), RhsOk M E rt P' σ' σ'' ∧ SubstOk M σ ∧ Binds σ lt ∧ RJ M E (.cond σ cond σ') ∧
      (∀ o ∈ O₁, OccA fr bi S M R L ρ η σ o) ∧ ∀ o ∈ O₂, OccA fr bi S M R L ρ η σ'' o

/-- `RuleComplete` for the results in `W`. -/
def RuleCompleteW (W : Exp → Prop) (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert)
    (V : Scope) (x : Id) (τ τ' : Typ) (g : Name) (r : Rul) : Prop :=
  ∀ v t v' prs, V x [v] → c.enc τ v t → IsVal v' → W v' → InstOf fr bi S r (.tup [v, v']) prs →
    (∀ p ∈ prs, PremOk fr bi S p) →
    ∃ q ∈ M.rls, ∃ σ σ' tv, Match M q.lhs (.app g [t]) σ ∧ RJ M E (.cond σ q.cond σ') ∧
      c.enc τ' v' tv ∧ EqStar M E (q.rhs.subst σ') tv

/-- `v` is a well-typed value (up to annotations) with a representation. -/
def OutOk (fr : Id → Prop) (bi : Builtins) (S : Store) (R : Rep) (τ : Typ) (v : Exp) : Prop :=
  ∃ v₀ t, SameVal v v₀ ∧ WT fr bi S τ v₀ ∧ Enc R .own τ v₀ t

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {c : Cert} {V : Scope} {R : Rep}
  {Q Q' : TrP} {Rt : Name} {F : Name → Prop}

theorem ins_pair (h : Ins L [] W (.tup [a, b]) e') : ∃ a' b', e' = .tup [a', b'] ∧ Ins L [] W a a' ∧ Ins L [] W b b' := by
  cases h with
  | @tup _ es' hl hi =>
    match es', hl, hi with
    | [a', b'], _, hi => exact ⟨a', b', rfl, hi 0 (by simp) (by simp), hi 1 (by simp) (by simp)⟩

theorem den_pair (h : Den fr bi S L ρ (.tup [a, b]) (.tup [v, w])) : Den fr bi S L ρ a v ∧ Den fr bi S L ρ b w := by
  cases h with
  | other h => simp [known] at h
  | tup _ hi => exact ⟨hi 0 (by simp) (by simp), hi 1 (by simp) (by simp)⟩

/-- **Maude → IL.** -/
theorem rule_sound {x : Id} {t : Typ} {ruls : List Rul} {st : Stmt} {Rq h : Name} {e : Term} {F' : List Id}
    (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {K : ℕ} (hen : EncOk S M E c) (hc : c.enc = Enc R .own)
    (hg : ReqOp M g Rq h e) (hd : lookupRel S x = some ⟨[], t, ruls⟩) (hK : ∀ r ∈ ruls, szRul K r < K)
    (hR : RepWF R) (hU : UniqS S) (hm : MaOk M R Rt F Q.a Q.b) (hQ : ∀ P, Q.q P → QOk M R Rt F P)
    (hV : ∀ v, V x [v] → ∃ v', SameVal v v' ∧ WT fr bi S τ v')
    (hT : RuleT S R Q Q' τ τ' qv cs lhs rhs P P' O₁ O₂) (hr : Rul.mk (qps qv) (.mk (.tup [lhs, rhs]) (cs.map .if_)) ∈ ruls)
    (hdn : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ O₁ → Dn S R F' x₁ x₂) (hdm : ∀ o ∈ O₁, DnV M R o)
    (hσ : ∀ σ, SubstOk M σ → Binds σ st.lhs → ∀ o ∈ O₁, FitsV M σ o)
    (hl : st.lhs = .app g [P]) (hC : CondS S M E fr bi R qv cs st.lhs st.rhs P' O₁ O₂ st.cond) :
    RuleSound S M E fr bi c V x τ τ' g st := by
  intro v tm σ σ' hv ht hmt hcd
  have hinj : ∀ {τ v v' t t'}, Enc R .own τ v t → Enc R .own τ v' t' → AxEq M t t' → SameVal v v' := by
    intro τ v v' t t' h h'; exact hen.inj (by rw [hc]; exact h) (by rw [hc]; exact h')
  obtain ⟨v₀, hs₀, hw₀⟩ := hV v hv
  rw [hc] at ht
  have hx := hmt.2
  rw [hl] at hx
  simp only [Term.subst, Term.substs] at hx
  have hx := ReqOp.arg hg hx
  have hM := ext_ma hR hU hm hinj hQ hT.tl hdn hdm (hσ σ hmt.1.1 hmt.1.2) P v₀ tm rfl hw₀ (enc_sameVal ht hs₀) hx
  obtain ⟨η, σ'', hrh, hη, hOl, hOr, hcs⟩ := hC σ σ' hmt.1.1 hmt.1.2 hM hcd
  have hηL : ∀ y ∈ qv.map (·.1), IsVal (η y) := by
    intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact (hη q hq).1
  obtain ⟨_, vl, tl, h1, h2, h3, h4⟩ := tr_val hm.sm hm.sort hT.tl fun o ho => (hOl o ho).1
  cases h1
  obtain ⟨_, vr, tr, h5, h6, h7, h8⟩ := tr_val hm.sm hm.sort hT.tr fun o ho => (hOr o ho).1
  cases h5
  refine ⟨vr, tr, by rw [hc]; exact h6, EqStar.axR hrh h7, fun v'' hs hv'' => ?_⟩
  have hvv : IsVal (.tup [v, v'']) := .tup _ (by simpa using ⟨enc_val ht, hv''⟩)
  obtain ⟨e₂, cs₂, hi, hie, hlc, hic⟩ := inst_ex (arg := .tup [v, v'']) hT.ok hT.one hT.nd hT.ins hT.insc hF (hK _ hr) hη
  obtain ⟨l₂, r₂, rfl, hil, hir⟩ := ins_pair hie
  have hnat : ∀ {v v' t t'}, Enc R .own natT v t → Enc R .own natT v' t' → AxEq M t t' → SameVal v v' := hinj
  obtain ⟨rl, hrl⟩ := tr_prog hm.sm hm.sort hnat hF hηL hT.tl (fun o ho => (hOl o ho).1) (fun o ho => (hOl o ho).2) l₂ hil
  obtain ⟨rr, hrr⟩ := tr_prog hm.sm hm.sort hnat hF hηL hT.tr (fun o ho => (hOr o ho).1) (fun o ho => (hOr o ho).2) r₂ hir
  have hVv : ∀ y a, VOf (qv.map (·.1)) η y a → IsVal a := by rintro y a ⟨h, rfl⟩; exact hηL y h
  have hVs : ∀ y a, VOf (qv.map (·.1)) η y a → VS (qv.map (·.1)) η y (strip a) := by rintro y a ⟨h, rfl⟩; exact ⟨h, rfl⟩
  have e1 := h4 _ (red_den hil hrl hVv hVs)
  have e2 := h8 _ (red_den hir hrr hVv hVs)
  have e3 := sameVal_strip (hinj h2 ht (h3.symm.trans hx))
  have hrv : IsVal (.tup [rl, rr]) := .tup _ (by simpa using ⟨hrl.1, hrr.1⟩)
  refine relHolds_complete (ruleInst_of hF hd hK hr hi) fun pr hpr => ?_
  rcases List.mem_append.mp hpr with hpr | hpr
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hpr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
    exact premOk₀_if (hcs _ (List.getElem_mem (by omega)) _ (hic i (by omega) hi))
  · obtain rfl := List.mem_singleton.mp hpr
    refine premOk₀_if ?_
    refine reduce_trans (reduce_lift (fun e => .cmp (.poly .eq) (.tup [e, r₂]) (.tup [v, v'']))
      (fun h => .stepExp_CMP_ctx1 (.stepExp_TUP_ctx (n := 0) rfl h)) hrl.2) ?_
    refine reduce_trans (reduce_lift (fun e => .cmp (.poly .eq) (.tup [rl, e]) (.tup [v, v'']))
      (fun h => .stepExp_CMP_ctx1 (.stepExp_TUP_ctx (n := 1) rfl h)) hrr.2) (reduce_one ?_)
    refine .stepExp_CMP_EQ_true hrv hvv (strip_sameVal hrv hvv ?_)
    simp [strip, stripL, e1, e2, e3, sameVal_strip hs]

/-- **IL → Maude**, for the results in `W`. -/
theorem rule_completeW {x : Id} {st : Stmt} {F' : List Id} {W : Exp → Prop}
    (hW : O₃ = [] ∨ O₃ = O₂ ∧ (∀ v', W v' → OutOk fr bi S R τ' v') ∧ ∀ v x₁ x₂, .sub v x₁ x₂ ∈ O₂ → Dn S R F' x₁ x₂)
    (hen : EncOk S M E c) (hc : c.enc = Enc R .own)
    (hR : RepWF R) (hU : UniqS S) (hm : MaOk M R Rt F Q.a Q.b) (hF' : FrOk R F')
    (hV : ∀ v, V x [v] → ∃ v', SameVal v v' ∧ WT fr bi S τ v')
    (hT : RuleT S R Q Q' τ τ' qv cs lhs rhs P P' O₁ O₂) (hst : st ∈ M.rls)
    (hdn : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ O₁ → Dn S R F' x₁ x₂)
    (hl : st.lhs = .app g [P]) (hC : CondC S M E fr bi R (qv.map (·.1)) cs st.lhs st.rhs P' O₁ O₂ O₃ st.cond) :
    RuleCompleteW W S M E fr bi c V x τ τ' g (.mk (qps qv) (.mk (.tup [lhs, rhs]) (cs.map .if_))) := by
  intro v tm v' prs hv ht hv' hw' hi hok
  obtain ⟨v₀, hs₀, hw₀⟩ := hV v hv
  rw [hc] at ht
  obtain ⟨V', e₂, cs₂, hV', rfl, hie, hlc, hic⟩ := inst_inv hT.ok hT.one hT.nd hT.ins hT.insc hi
  let ρ : Id → Exp → Prop := fun y w => ∃ a, V' y a ∧ IsVal a ∧ w = strip a
  have hρ : ∀ y a w, V' y a → Den fr bi S [] (fun _ _ => False) a w → ρ y w := by
    intro y a w h hD
    rcases hV'.val y a h with h1 | ⟨z, rfl⟩
    · exact ⟨a, h, h1, hD.data_eq (isVal_data h1)⟩
    · exact (den_var hD).elim
  have hfn : ∀ y w w', ρ y w → ρ y w' → w = w' := by
    rintro y _ _ ⟨a, h, -, rfl⟩ ⟨b, h', -, rfl⟩; rw [hV'.fn y a b h h']
  have hnoc : ∀ y a, V' y a → noc a = true := by
    intro y a h
    rcases hV'.val y a h with h1 | ⟨z, rfl⟩
    exacts [noc_val h1, rfl]
  have hvv : IsVal (.tup [v, v']) := .tup _ (by simpa using ⟨enc_val ht, hv'⟩)
  have h1 : Den fr bi S (qv.map (·.1)) ρ (.tup [lhs, rhs]) (strip (.tup [v, v'])) := by
    have h := den_evalTrue (by simp only [noc, ins_noc hie hnoc hT.noc.1, noc_val hvv, Bool.true_and]; exact noc_val hvv) (premOk_if (hok (.if_ (.cmp (.poly .eq) e₂ (.tup [v, v']))) (by simp)))
    refine ins_den hie hV'.core hρ _ ?_
    cases h with
    | other h => simp [known] at h
    | eq h h' hb =>
      have h1 := hb.mp rfl
      have h2 := h'.data_eq (isVal_data hvv)
      rwa [h1, h2] at h
  obtain ⟨hDl, hDr⟩ := den_pair (by simpa [strip, stripL] using h1)
  have hcs : ∀ c ∈ cs, Den fr bi S (qv.map (·.1)) ρ c (.bool true) := by
    intro c hcm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcm
    refine ins_den (hic i hi (by omega)) hV'.core hρ _ (den_evalTrue (ins_noc (hic i hi (by omega)) hnoc (hT.noc.2 _ (List.getElem_mem _))) (premOk_if (hok _ ?_)))
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
  have hI := ext_il hR hU hF' hT.tl hdn v₀ tm hw₀ (enc_sameVal ht hs₀) (sameVal_strip hs₀ ▸ hDl)
  have hI' : ∀ o ∈ O₃, OccI fr bi S R (qv.map (·.1)) ρ o := by
    rcases hW with rfl | ⟨rfl, h2, h3⟩
    · simp
    · obtain ⟨v₁, t₁, h4, h5, h6⟩ := h2 v' hw'
      exact ext_il hR hU hF' hT.tr h3 v₁ t₁ h5 h6 (sameVal_strip h4 ▸ hDr)
  obtain ⟨η, σ, σ', σ'', hrh, hσ, hb, hcd, hOl, hOr⟩ := hC ρ hfn (by rintro y w ⟨a, -, h, rfl⟩; exact ⟨a, h, rfl⟩) hI hI' hcs
  obtain ⟨_, vl, tl, h2, h3, h4, h5⟩ := tr_val hm.sm hm.sort hT.tl hOl
  cases h2
  obtain ⟨_, vr, tr, h6, h7, h8, h9⟩ := tr_val hm.sm hm.sort hT.tr hOr
  cases h6
  have hs : SameVal vl v := strip_sameVal (enc_val h3) (enc_val ht) (h5 _ hDl).symm
  have hs' : SameVal vr v' := strip_sameVal (enc_val h7) hv' (h9 _ hDr).symm
  refine ⟨st, hst, σ, σ', tr, ⟨⟨hσ, hb⟩, ?_⟩, hcd, by rw [hc]; exact enc_sameVal h7 hs', EqStar.axR hrh h8⟩
  rw [hl]
  simp only [Term.subst, Term.substs]
  refine .cong (xs := []) (ys := []) (h4.trans ?_)
  exact hen.fn hs (by rw [hc]; exact h3) (by rw [hc]; exact ht)

/-- **IL → Maude.** -/
theorem rule_complete {x : Id} {st : Stmt} {F' : List Id}
    (hen : EncOk S M E c) (hc : c.enc = Enc R .own)
    (hR : RepWF R) (hU : UniqS S) (hm : MaOk M R Rt F Q.a Q.b) (hF' : FrOk R F')
    (hV : ∀ v, V x [v] → ∃ v', SameVal v v' ∧ WT fr bi S τ v')
    (hT : RuleT S R Q Q' τ τ' qv cs lhs rhs P P' O₁ O₂) (hst : st ∈ M.rls)
    (hdn : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ O₁ → Dn S R F' x₁ x₂)
    (hl : st.lhs = .app g [P]) (hC : CondC S M E fr bi R (qv.map (·.1)) cs st.lhs st.rhs P' O₁ O₂ [] st.cond) :
    RuleComplete S M E fr bi c V x τ τ' g (.mk (qps qv) (.mk (.tup [lhs, rhs]) (cs.map .if_))) :=
  fun v t v' prs h1 h2 h3 h4 h5 =>
    rule_completeW (W := fun _ => True) (O₃ := []) (.inl rfl) hen hc hR hU hm hF' hV hT hst hdn hl hC v t v' prs h1 h2 h3 trivial h4 h5

end

end RuleTr
