import Spec2MaudeLean.FunBd
import Spec2MaudeLean.FunCa
import Spec2MaudeLean.FunRd

/-!
# A definition with one clause (step H7 of `PLAN.md`)

`fun_correct`: a definition with one clause without premises, whose body reads a component of the
arguments, has the same results in Maude. `ACl`: the arguments carry only plain type names as
annotations; it is needed for Maude → IL only (`call_complete`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {L : List Id} {ρ : Id → Exp → Prop} {η : Id → Exp}

/-! ## Patterns and values -/

theorem den_ist (hp : pat p = true) : (∀ y ∈ evars p, ρ y (η y)) → Den fr bi S L ρ p (ist η p) := by
  refine pat_ind (P := fun p => (∀ y ∈ evars p, ρ y (η y)) → Den fr bi S L ρ p (ist η p)) ?_ ?_ ?_ ?_ _ p le_rfl hp
  · intro x h; exact .var (h x (by simp [evars]))
  · intro es ih hp h
    rw [patL_iff] at hp
    simp only [ist, istL_eq]
    refine .tup (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_map]
    refine ih _ (List.getElem_mem _) (hp _ (List.getElem_mem _)) fun y hy => h y ?_
    simp only [evars, evarsL_eq, List.mem_flatMap]; exact ⟨_, List.getElem_mem _, hy⟩
  · intro t m e q ih _ h; simp only [ist]; exact .inj (ih (by simpa [evars] using h))
  · intro e hd _ _ _; rw [ist_data _ _ _ le_rfl hd]; exact .data hd

theorem ist_inj {η' : Id → Exp} (hp : pat p = true) : ist η p = ist η' p → ∀ y ∈ evars p, η y = η' y := by
  refine pat_ind (P := fun p => ist η p = ist η' p → ∀ y ∈ evars p, η y = η' y) ?_ ?_ ?_ ?_ _ p le_rfl hp
  · intro x h y hy; simp only [evars, List.mem_singleton] at hy; subst hy; exact h
  · intro es ih hp h y hy
    rw [patL_iff] at hp
    simp only [ist, istL_eq, Exp.tup.injEq] at h
    simp only [evars, evarsL_eq, List.mem_flatMap] at hy
    obtain ⟨e, he, hy⟩ := hy
    exact ih e he (hp e he) (List.map_inj_left.mp h e he) y hy
  · intro t m e q ih _ h y hy
    simp only [ist, Exp.inj.injEq, true_and, and_true] at h
    exact ih h y (by simpa [evars] using hy)
  · intro e hd _ _ _ y hy; rw [evars_data _ _ le_rfl hd] at hy; cases hy

theorem ins_self : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → flat e = true → insB L e = true → Ins L [] (fun y a => y ∈ L ∧ a = .var y) e e := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e hn hf hi
    unfold insB at hi
    split at hi
    all_goals try (simp only [flat, Bool.and_eq_true] at hf)
    all_goals try (simp only [Bool.and_eq_true] at hi)
    all_goals try (simp at hn)
    · exact .var ⟨by simpa using hi, rfl⟩
    · exact .num
    · exact .bool
    · exact .none
    · exact .some (ih _ (by omega) hf hi)
    · exact .cvt (ih _ (by omega) hf hi)
    · exact .un (ih _ (by omega) hf hi)
    · rw [flatF_iff] at hf
      refine .str rfl (fun i a _ => ?_) fun i a _ => ?_
      all_goals obtain ⟨h1, h2, h3⟩ := insFs_iff hi _ (List.getElem_mem a)
      · exact ⟨rfl, h2, h2⟩
      · exact ih _ (by omega) (hf _ (List.getElem_mem _)) h1
    · rw [flatL_iff] at hf
      exact .tup rfl fun i h₁ _ => ih _ (by have := List.sizeOf_lt_of_mem (List.getElem_mem h₁); omega) (hf _ (List.getElem_mem _)) (insBs_iff hi _ (List.getElem_mem _))
    · rw [flatL_iff] at hf
      exact .list rfl fun i h₁ _ => ih _ (by have := List.sizeOf_lt_of_mem (List.getElem_mem h₁); omega) (hf _ (List.getElem_mem _)) (insBs_iff hi _ (List.getElem_mem _))
    · exact .inj (ih _ (by omega) hf hi)
    · cases hf
    · cases hf
    · exact .cat (ih _ (by omega) hf.1 hi.1) (ih _ (by omega) hf.2 hi.2)
    · exact .cmp (ih _ (by omega) hf.1 hi.1) (ih _ (by omega) hf.2 hi.2)
    · exact .bin (ih _ (by omega) hf.1 hi.1) (ih _ (by omega) hf.2 hi.2)
    · exact .proj (ih _ (by omega) hf.1 hi)
    · exact .dot (ih _ (by omega) hf.1 hi)
    · simp only [flatP, Bool.and_eq_true] at hf
      exact .idx (ih _ (by omega) hf.1 hi.1) (ih _ (by omega) hf.2.2 hi.2)
    · exact .sel (ih _ (by omega) hf hi)
    · exact .len (ih _ (by omega) hf hi)
    · rename_i a p b
      have := Ins.upd (L₀ := L) (L := []) (V := fun y a => y ∈ L ∧ a = .var y) (p := p) (is := idxs p) (ih a (by omega) hf.1.1 hi.1.1)
        (ih b (by omega) hf.2 hi.2) rfl fun i a b => by
          obtain ⟨h1, h2⟩ := insP_iff hi.1.2 _ (List.getElem_mem a); exact ih _ (by omega) ((flat_parts hf.1.2).2 _ (List.getElem_mem a)) h1
      rwa [reIdx_self] at this
    · obtain ⟨es, rfl, h2⟩ := insAs_iff hi
      obtain ⟨es', he, hf⟩ := flatA_iff.mp hf
      obtain rfl := List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) he
      exact .call rfl fun i a _ => ih _ (by have := (h2 _ (List.getElem_mem a)).2; omega) (hf _ (List.getElem_mem a)) (h2 _ (List.getElem_mem a)).1
    · cases hi

theorem evars_ins (hp : pat p = true) : insB L p = true → ∀ y ∈ evars p, y ∈ L := by
  refine pat_ind (P := fun p => insB L p = true → ∀ y ∈ evars p, y ∈ L) ?_ ?_ ?_ ?_ _ p le_rfl hp
  · intro x h y hy; simp only [evars, List.mem_singleton] at hy; subst hy; simpa [insB] using h
  · intro es ih hp h y hy
    rw [patL_iff] at hp
    simp only [evars, evarsL_eq, List.mem_flatMap] at hy
    obtain ⟨e, he, hy⟩ := hy
    exact ih e he (hp e he) (insBs_iff (by simpa [insB] using h) e he) y hy
  · intro t m e q ih _ h y hy
    refine ih ?_ y (by simpa [evars] using hy)
    unfold insB at h; split at h
    all_goals first | (rename_i he; cases he; assumption) | (cases h; done) | skip
    all_goals (rename_i he; cases he)
  · intro e hd _ _ _ y hy; rw [evars_data _ _ le_rfl hd] at hy; cases hy

/-- Only the variables in `L` matter. -/
theorem den_restr {b : Exp} (hf : flat b = true) (hi : insB L b = true) (h : Den fr bi S [] ρ b w) :
    Den fr bi S L (fun y w => y ∈ L ∧ ρ y w) b w :=
  ins_den (ins_self _ b le_rfl hf hi) (fun y a h => by rw [h.2]; rfl) (fun y a w h hD => by rw [h.2] at hD; exact ⟨h.1, den_var hD⟩) w h

/-! ## The values of the variables, as parts of the arguments -/

theorem cl_tup (h : Cl fr (.tup vs)) : ∀ v ∈ vs, Cl fr v := by
  unfold Cl at h
  cases h with
  | exp_TUP _ h => intro v hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact h i hi hi

theorem cl_inj (h : Cl fr (.inj t m e q)) : Cl fr e := by
  unfold Cl at h
  cases h with
  | exp_INJ _ h => exact h

theorem wt_tup_ok : ∀ {tbs : List TypBind} {vs : List Exp}, (∀ b ∈ tbs, TyOk S b.t) → WT fr bi S (.tup tbs) (.tup vs) →
    vs.length = tbs.length ∧ ∀ i (h₁ : i < vs.length) (h₂ : i < tbs.length), WT fr bi S tbs[i].t vs[i]
  | [], vs, _, h => by cases h with | tupNil => exact ⟨rfl, by simp⟩
  | .mk x t :: tbs, vs, ht, h => by
    cases h with
    | tupCons h₁ hs h₂ =>
      have : ∀ {s : Formal.Subst} {t'}, s.typ = [] → SubstR fr (.typ s (.tup tbs) t') → t' = .tup tbs := fun {s t'} h0 hs => by
        cases hs with
        | typ_TUP hl h =>
          replace h := h
          congr 1
          refine List.ext_getElem hl.symm fun i h₁ h₂ => ?_
          have h3 := h i h₂ h₁
          have h4 := ht _ (.tail _ (List.getElem_mem h₂))
          generalize tbs[i] = b at *
          generalize hb : (_ : List TypBind)[i]'h₁ = b' at *
          cases h3 with
          | typbind h3 => obtain rfl := tyOk_subst_inv h4 h0 h3; rfl
      rw [this rfl hs] at h₂
      obtain ⟨a, b⟩ := wt_tup_ok (fun b hb => ht b (.tail _ hb)) h₂
      refine ⟨by simp [a], fun i h₁' h₂' => ?_⟩
      cases i with
      | zero => exact h₁
      | succ i => exact b i (by simpa using h₁') (by simpa using h₂')

theorem wt_alias_cl {t₀ : Typ} (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t₀)]⟩) (ht₀ : TyOk S t₀)
    (h : WT fr bi S τ v) : (τ = .var x [] ∨ τ = .match_ x [] [.mk [] [] (.alias_ t₀)]) →
      ∃ v', strip v' = strip v ∧ WT fr bi S t₀ v' ∧ (Cl fr v → Cl fr v') := by
  induction h with
  | inj ht hx hm h hs hq =>
    intro hτ
    rcases expand_case hl hτ hx with h' | ⟨_, h', hx⟩ <;> cases h'
    refine ⟨_, by simp [strip], .inj (tyOk_okTyp ht₀) hx hm h hs hq, fun hc => ?_⟩
    unfold Cl at hc ⊢
    cases hc with
    | exp_INJ _ h ho h₃ => exact .exp_INJ (tyOk_subst ht₀ rfl) h ho h₃
  | str ht hx hl' ha h =>
    intro hτ
    rcases expand_str hl hτ hx with h' | ⟨_, h', hx⟩ <;> cases h'
    refine ⟨_, by simp [strip], .str (tyOk_okTyp ht₀) hx hl' ha h, fun hc => ?_⟩
    unfold Cl at hc ⊢
    cases hc with
    | exp_STR _ hl h => exact .exp_STR (tyOk_subst ht₀ rfl) hl h
  | conv _ hr h ih =>
    intro hτ
    rcases hτ with hτ | hτ <;> cases hτ
    rcases var_red hl hr with h' | h' | ⟨_, h', hr⟩
    · exact ih (.inl h')
    · exact ih (.inr h')
    · cases h'; exact ⟨_, rfl, wt_red ht₀ hr h, id⟩
  | _ => intro hτ; rcases hτ with hτ | hτ <;> cases hτ

theorem AlT.wt (h : AlT S t t') : ∀ {v}, WT fr bi S t v → ∃ a, WT fr bi S t' a ∧ (Cl fr v → Cl fr a) ∧ strip a = strip v := by
  induction h with
  | refl => intro v h; exact ⟨v, h, id, rfl⟩
  | step hl ht _ ih =>
    intro v h
    obtain ⟨v', h1, h2, h3⟩ := wt_alias_cl hl ht h (.inl rfl)
    obtain ⟨a, h4, h5, h6⟩ := ih h2
    exact ⟨a, h4, fun h => h5 (h3 h), h6.trans h1⟩

theorem wt_pat {qv : List (Id × Typ)} : ∀ (n : ℕ) (e : Exp) (t : Typ) (v : Exp), sizeOf e ≤ n → patT S qv t e = true → WT fr bi S t v →
    strip v = ist η e → ∀ q ∈ qv, q.1 ∈ evars e → ∃ a, WT fr bi S q.2 a ∧ (Cl fr v → Cl fr a) ∧ strip a = η q.1 := by
  intro n
  induction n with
  | zero => intro e _ _ h; cases e <;> simp at h
  | succ n ih =>
    intro e t v hn hp hw hs q hq hy
    cases e with
    | var x =>
      simp only [patT, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
      simp only [evars, List.mem_singleton] at hy
      obtain ⟨a, h7, h8, h9⟩ := (alT_sound ((hp.2 q hq).resolve_left fun h => h hy)).wt hw
      exact ⟨a, h7, h8, by rw [h9, hs, hy]; rfl⟩
    | tup es =>
      cases t with
      | tup tbs =>
        simp only [patT] at hp
        obtain ⟨h1, h2⟩ := patTs_iff hp
        have hv := wt_val hw
        simp only [ist, istL_eq] at hs
        cases hv with
        | tup vs _ =>
          simp only [strip, stripL_eq, Exp.tup.injEq] at hs
          obtain ⟨h3, h4⟩ := wt_tup_ok (fun b hb => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb; exact (h2 i hi (by omega)).2) hw
          simp only [evars, evarsL_eq, List.mem_flatMap] at hy
          obtain ⟨e, he, hy⟩ := hy
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          have := List.sizeOf_lt_of_mem he
          simp at hn
          obtain ⟨a, b, c, d⟩ := ih _ _ _ (by omega) (h2 i (by omega) hi).1 (h4 i (by omega) (by omega)) (by
            have := congrArg (·[i]?) hs
            simpa [show i < vs.length by omega, hi] using this) q hq hy
          exact ⟨a, b, fun h => c (cl_tup h _ (List.getElem_mem _)), d⟩
        | opt o => cases o <;> simp [strip] at hs
        | _ => simp [strip] at hs
      | _ => first | (simp [patT] at hp; done) | (unfold patT at hp; cases hp)
    | inj t' m e q' =>
      unfold patT at hp; split at hp
      all_goals first | (rename_i he; cases he; done) | skip
      · rename_i x _ _ _ _ he
        cases he
        split at hp
        · rename_i tcs hd
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
          obtain ⟨t₀, m', u, t', qp, qp', rfl, hm, hu, -⟩ := wt_case' (declV_eq hd) hw
          simp only [strip, ist, Exp.inj.injEq, true_and, and_true] at hs
          obtain ⟨rfl, hs⟩ := hs
          simp at hn
          obtain ⟨a, b, c, d⟩ := ih _ _ _ (by omega) ((hp.2 _ hm).resolve_left fun h => h rfl) hu hs q hq (by simpa [evars] using hy)
          exact ⟨a, b, fun h => c (cl_inj h), d⟩
        · cases hp
      · cases hp
    | num | bool | text => simp [evars] at hy
    | _ => first | (simp [patT] at hp; done) | (unfold patT at hp; cases hp)

end

/-! ## Terms without results -/

section
variable {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep}

/-- A canonical term with an operator that encodes no value, and without rule heads, has no result. -/
theorem no_result (hE : E.Sound M) (hrp : ∀ g, RlHead M g → PosOk M g) (hrr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) (hMo : ModOk M R)
    (hc : c.enc = Enc R .own) {u : Term} (hs : EqStar M E t u) (hu : Canonical M E u) {g : Name} (hg : PosOk M g) (hge : R.encName g = false)
    (hgu : 0 < cnt (ind g) u) (hr : ∀ g, RlHead M g → cnt (ind g) u = 0) : ¬ MaudeResults M E c τ t v := by
  rintro ⟨t₀, w, tv, hred, hstar, henc, hw⟩
  obtain ⟨t₁, h1, hax⟩ := hE.red_complete hs hu
  rw [h1] at hred; cases hred
  have hw' := star_stuck hrp hrr hstar fun g' hg' => by
    have h1 := axEq_pos (hrp g' hg') hax
    have h2 := hr g' hg'
    omega
  subst hw'
  rw [hc] at henc
  have h1 := axEq_pos hg (hax.trans hw)
  have h2 := enc_cnt hMo henc hge
  omega

/-- A term that reduces to the representation of a value has exactly this result. -/
theorem one_result (hE : E.Sound M) (hrp : ∀ g, RlHead M g → PosOk M g) (hrr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) (hMo : ModOk M R)
    (hen : EncOk S M E c) (hc : c.enc = Enc R .own) (hrl : ∀ g, RlHead M g → R.encName g = false) (hs : EqStar M E t u) (hu : Enc R .own τ v u) :
    MaudeResults M E c τ t v' ↔ SameVal v v' := by
  obtain ⟨t₁, h1, hax⟩ := hE.red_complete hs (hen.canon (by rw [hc]; exact hu))
  constructor
  · rintro ⟨t₀, w, tv, hred, hstar, henc, hw⟩
    rw [h1] at hred; cases hred
    have hw' := star_stuck hrp hrr hstar fun g hg => by
      have h1 := axEq_pos (hrp g hg) hax
      have h2 := enc_cnt hMo hu (hrl g hg)
      omega
    subst hw'
    exact hen.inj (by rw [hc]; exact hu) henc (hax.trans hw)
  · intro h
    exact ⟨t₁, t₁, u, h1, .refl, by rw [hc]; exact enc_sameVal hu h, hax.symm⟩

end

end RuleTr
