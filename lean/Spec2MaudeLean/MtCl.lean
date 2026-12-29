import Spec2MaudeLean.MtGd

/-!
# The clauses of a definition, tried in order (step H7 of `PLAN.md`)

`CsG Q ws cls`: for arguments of the shapes `ws`, each clause that applies gives shapes in `Q`, and the clauses after
it do so when it can be skipped. `cs_sound`: then every result of `MATCH` has a shape in `Q`.
-/

namespace RuleTr

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-! ## Renamings of patterns -/

/-- `s` renames the variables by `σ`. -/
def RnS (s : Subst) (σ : Id → Id) : Prop := (∀ x a, (x, a) ∈ s.exp → a = .var (σ x)) ∧ ∀ x, (∀ a, (x, a) ∉ s.exp) → σ x = x

theorem flat_ren {α : Type} {σ : Id → Id} {f : α → List Id} : ∀ {l l' : List α}, l.length = l'.length → (∀ i (h₁ : i < l.length) (h₂ : i < l'.length), f l'[i] = (f l[i]).map σ) →
    l'.flatMap f = (l.flatMap f).map σ
  | [], [], _, _ => rfl
  | a :: l, b :: l', hl, h => by
    simp only [List.flatMap_cons, List.map_append]
    rw [show f b = _ from h 0 (by simp) (by simp), flat_ren (by simpa using hl) fun i h₁ h₂ => h (i + 1) (by simp; omega) (by simp; omega)]
    rfl

theorem pvs_ren {s : Subst} {σ : Id → Id} (hs : RnS s σ) (p : Exp) (hp : pt p = true) : ∀ {p'}, SubstR Fresh (.exp s p p') → pvs p' = (pvs p).map σ := by
  refine exp_ind (P := fun p => pt p = true → ∀ {p'}, SubstR Fresh (.exp s p p') → pvs p' = (pvs p).map σ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ p le_rfl hp hp
  · intro x _ p' h
    cases h with
    | exp_VAR_subst h _ => rw [hs.1 _ _ h]; rfl
    | exp_VAR h => simp [pvs, hs.2 x h]
  · intro e _ _ _ _ _ _ ha _ p' h
    cases ha with
    | num => cases h; rfl
    | bool => cases h; rfl
    | text => cases h; rfl
    | none =>
      cases h with
      | exp_OPT ho h =>
        clear h; rename_i eo'
        cases eo' with
        | none => rfl
        | some => simp at ho
  · intro es ih hp p' h
    simp only [pt, ptL_iff] at hp
    cases h with
    | exp_TUP hl h =>
      simp only [pvs, pvsL_eq]
      exact flat_ren hl fun i h₁ h₂ => ih _ (List.getElem_mem h₁) (hp _ (List.getElem_mem h₁)) (h i h₁ h₂)
  · intro es ih hp p' h
    simp only [pt, ptL_iff] at hp
    cases h with
    | exp_LIST hl h =>
      simp only [pvs, pvsL_eq]
      exact flat_ren hl fun i h₁ h₂ => ih _ (List.getElem_mem h₁) (hp _ (List.getElem_mem h₁)) (h i h₁ h₂)
  · intro t m e q ih hp p' h
    cases h with | exp_INJ h₁ h₂ ho h₃ => exact (ih hp h₂ :)
  · intro e ih hp p' h
    cases h with
    | exp_OPT ho h =>
      rename_i eo'
      cases eo' with
      | none => simp at ho
      | some e' => exact (ih (by simpa [pt] using hp) (h _ e' rfl rfl) :)
  · intro t fs ih hp p' h
    simp only [pt, ptF_iff] at hp
    cases h with
    | exp_STR h₁ hl h =>
      rename_i _ fs'
      simp only [pvs, pvsF_eq]
      refine flat_ren (f := fun f : ExpField => pvs f.e) hl fun i h₁ h₂ => ?_
      have h3 := h i h₁ h₂
      have h4 : ∀ {q}, SubstR Fresh (.exp s fs[i].e q) → pvs q = (pvs fs[i].e).map σ := ih _ (List.getElem_mem h₁) (hp _ (List.getElem_mem h₁))
      generalize fs[i] = f at h3 h4 ⊢; generalize fs'[i] = f' at h3 ⊢
      cases h3 with | expfield h ho h' => exact h4 h
  · intro ps q ihp ihq hp p' h
    simp only [pt, Bool.and_eq_true, ptL_iff] at hp
    cases h with
    | exp_CAT h h' =>
      have h2 := ihq hp.2 h'
      cases h with
      | exp_LIST hl h =>
        simp only [pvs, pvsL_eq, List.map_append]
        rw [h2, flat_ren (f := pvs) hl fun i h₁ h₂ => ihp _ (List.getElem_mem h₁) (hp.1 _ (List.getElem_mem h₁)) (h i h₁ h₂)]
  · intro b it z t q ihq hp p' h
    simp only [pt, ptE, Bool.and_eq_true] at hp
    cases h with
    | exp_ITER h₁ h₂ hd hc h₃ h₄ hl h₅ =>
      obtain ⟨w', rfl, rfl⟩ := refreshPulls_one h₂
      obtain ⟨ep, rfl, h₆⟩ := one_all2 hl h₅
      cases h₆ with | exppull h₇ h₈ => simpa [pvs, pvsE] using ihq hp.2.2 h₈

/-! ## Refreshed quantifiers -/

theorem params_exp {s : Subst} {ps ps' : List Param} (hq : ∀ q ∈ ps, isExpParam q = true) (hl : ps.length = ps'.length)
    (h : All2 (fun a b => SubstR Fresh (.param s a b)) ps ps') : (∀ q ∈ ps', isExpParam q = true) ∧ nm ps' = nm ps := by
  have key : ∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length), isExpParam ps'[i] = true ∧ ps'[i].name = ps[i].name := by
    intro i a b
    have h1 := h i a b; have h2 := hq _ (List.getElem_mem a)
    generalize ps[i] = p at *; generalize ps'[i] = p' at *
    cases h1 with
    | param_EXP h => exact ⟨rfl, rfl⟩
    | _ => simp [isExpParam] at h2
  refine ⟨fun q hq => ?_, List.ext_getElem (by simp [nm, hl]) fun i a b => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq; exact (key i (by omega) hi).1
  · simp only [nm, List.length_map] at a b
    simp only [nm, List.getElem_map]; exact (key i b a).2

theorem refresh_nm : ∀ {qs qs' : List Param} {s : Subst}, (∀ q ∈ qs, isExpParam q = true) → SubstR Fresh (.refreshParams qs qs' s) →
    (∀ q ∈ qs', isExpParam q = true) ∧ (nm qs').Nodup ∧ (nm qs').length = (nm qs).length ∧ s = ren (nm qs) (nm qs')
  | [], _, _, _, h => by cases h; exact ⟨by simp, by simp [nm], rfl, rfl⟩
  | q :: qs, _, _, hq, h => by
    cases h with
    | refreshParams_cons h₁ hd hl h₂ h₃ =>
      rename_i qs₁ ps' s₂ q' s₁
      cases q with
      | exp x t =>
        obtain ⟨y, ⟨-, rfl⟩, rfl⟩ := h₁
        obtain ⟨a, b⟩ := params_exp (fun q h => hq q (.tail _ h)) hl h₂
        obtain ⟨c, d, e, rfl⟩ := refresh_nm a h₃
        refine ⟨fun q h => ?_, List.nodup_cons.mpr ⟨hd, d⟩, by simp [nm] at e ⊢; omega, ?_⟩
        · rcases List.mem_cons.mp h with rfl | h; exacts [rfl, c q h]
        · rw [b]; rfl
      | _ => have := hq _ (.head _); simp [isExpParam] at this
termination_by qs => qs.length
decreasing_by simp; omega

/-- A one-to-one renaming. -/
theorem ren_rn {L ys : List Id} (hL : L.Nodup) (hy : ys.Nodup) (hl : ys.length = L.length) :
    ∃ σ, RnS (ren L ys) σ ∧ (∀ x ∈ L, σ x ∈ ys ∧ (x, Exp.var (σ x)) ∈ (ren L ys).exp) ∧ ∀ x ∈ L, ∀ y ∈ L, σ x = σ y → x = y := by
  classical
  have hm : ∀ {x a}, (x, a) ∈ (ren L ys).exp ↔ ∃ (i : ℕ) (h₁ : i < L.length) (h₂ : i < ys.length), x = L[i] ∧ a = .var ys[i] := by
    intro x a
    simp only [ren, List.mem_iff_getElem, List.length_zip, List.length_map, List.getElem_zip, List.getElem_map, Prod.mk.injEq]
    exact ⟨fun ⟨i, h, a, b⟩ => ⟨i, by omega, by omega, a.symm, b.symm⟩, fun ⟨i, h₁, h₂, a, b⟩ => ⟨i, by omega, a.symm, b.symm⟩⟩
  let σ : Id → Id := fun x => if h : ∃ i, ∃ h : i < L.length, L[i] = x then ys[h.choose]'(by have := h.choose_spec.1; omega) else x
  have hσ : ∀ i (h : i < L.length), σ L[i] = ys[i]'(by omega) := by
    intro i h
    have hx : ∃ j, ∃ h : j < L.length, L[j] = L[i] := ⟨i, h, rfl⟩
    have h2 := hx.choose_spec.2
    have h3 : hx.choose = i := (List.Nodup.getElem_inj_iff hL).mp h2
    simp only [σ, dif_pos hx]; simp only [h3]
  refine ⟨σ, ⟨fun x a h => ?_, fun x h => ?_⟩, fun x hx => ?_, fun x hx y hy' h => ?_⟩
  · obtain ⟨i, h₁, h₂, rfl, rfl⟩ := hm.mp h; rw [hσ i h₁]
  · simp only [σ]; rw [dif_neg]; rintro ⟨i, hi, rfl⟩; exact h _ (hm.mpr ⟨i, hi, by omega, rfl, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [hσ i hi]; exact ⟨List.getElem_mem _, hm.mpr ⟨i, hi, by omega, rfl, rfl⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
    rw [hσ i hi, hσ j hj] at h
    have := (List.Nodup.getElem_inj_iff hy).mp h; subst this; rfl

/-! ## Clauses -/

variable (Fresh Bi S) in
/-- What is asked of the form of a clause. -/
structure ClK [Flag] (n : ℕ) (qs : List Param) (ps : List Exp) (b : Exp) (prs : List Prem) : Prop where
  q : ∀ q ∈ qs, isExpParam q = true
  qn : (nm qs).Nodup
  len : ps.length = n
  p : ∀ p ∈ ps, pt p = true ∧ wn Fresh Bi S p
  pn : (ps.flatMap pvs).Nodup
  pv : ∀ p ∈ ps, ∀ x ∈ pvs p, x ∈ nm qs
  b : nom b = true
  pr : IfE prs
  z : ps ≠ [] ∨ prs = []

def MtW (ws : List Exp) (η : Id → Exp) (ps : List Exp) : Prop := ps.map (ish η) = ws

variable (Fresh Bi S) in
def ApW (Q : Exp → Prop) (ws : List Exp) (qs : List Param) (ps : List Exp) (b : Exp) (prs : List Prem) : Prop :=
  ∀ η, Sh η → MtW ws η ps → ∀ L ρ, Rk (nm qs) η ρ → PrT Fresh Bi S L ρ prs → ∀ w, Den Fresh Bi S L ρ b w → Q w

variable (Fresh Bi S) in
def SkW (ws : List Exp) (qs : List Param) (ps : List Exp) (prs : List Prem) : Prop :=
  (∀ η, Sh η → ¬ MtW ws η ps) ∨ ∃ η, Sh η ∧ MtW ws η ps ∧ ∃ L ρ, Rk (nm qs) η ρ ∧ ∃ e, Prem.if_ e ∈ prs ∧ Den Fresh Bi S L ρ e (.bool false)

inductive CsG (Fresh : Id → Prop) (Bi : Builtins) (S : Store) [Flag] (Q : Exp → Prop) (ws : List Exp) : List Clause → Prop
  | nil : CsG Fresh Bi S Q ws []
  | cons {qs : List Param} {ps : List Exp} {b : Exp} {prs : List Prem} {rest : List Clause} (hk : ClK Fresh Bi S ws.length qs ps b prs) (ha : ApW Fresh Bi S Q ws qs ps b prs)
      (hr : SkW Fresh Bi S ws qs ps prs → CsG Fresh Bi S Q ws rest) : CsG Fresh Bi S Q ws (.mk qs (ps.map .exp) (.mk b prs) :: rest)

variable (Fresh Bi S) in
/-- A change of a clause that keeps what it does. -/
def CT [Flag] (Q : Exp → Prop) (ws : List Exp) (qs : List Param) (ps : List Exp) (b : Exp) (prs : List Prem) (c' : Clause) : Prop :=
  ∃ qs' ps' b' prs', c' = .mk qs' (ps'.map .exp) (.mk b' prs') ∧ ClK Fresh Bi S ws.length qs' ps' b' prs' ∧
    (ApW Fresh Bi S Q ws qs ps b prs → ApW Fresh Bi S Q ws qs' ps' b' prs') ∧ (SkW Fresh Bi S ws qs' ps' prs' → SkW Fresh Bi S ws qs ps prs)

theorem ck_ren [Flag] (hk : ClK Fresh Bi S ws.length qs ps b prs) (h : SubstR Fresh (.clause {} (.mk qs (ps.map .exp) (.mk b prs)) c')) : CT Fresh Bi S Q ws qs ps b prs c' := by
  cases h with
  | clause h₁ hc hl h₂ hl' h₃ h₄ =>
    rename_i qs₁ s' qs' as' epr'
    obtain ⟨a1, a2, a3, rfl⟩ := refresh_nm hk.q h₁
    obtain ⟨b1, b2⟩ := params_exp a1 hl h₂
    simp only [show ∀ s : Subst, ({} : Subst) ++ s = s from fun _ => rfl] at h₃ h₄
    obtain ⟨ps', rfl, h5⟩ := args_subst hl' h₃
    obtain ⟨b', prs', rfl, h6, h7⟩ := ifE_subst hk.pr h₄
    obtain ⟨σ, c1, c2, c3⟩ := ren_rn hk.qn a2 a3
    have hsd : SubD (ren (nm qs) (nm qs₁)) := ⟨rfl, rfl, fun x a h => by rw [c1.1 x a h]; rfl⟩
    have hv : ∀ x a, (x, a) ∈ (ren (nm qs) (nm qs₁)).exp → noc a = true := fun x a h => by rw [c1.1 x a h]; rfl
    obtain ⟨p1, -, p2, p3⟩ := h7.back (Bi := Bi) (S := S) hk.pr hsd hv
    have hln := h5.length_eq
    have g : ∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length), SubstR Fresh (.exp (ren (nm qs) (nm qs₁)) ps[i] ps'[i]) := fun i a c => (List.forall₂_iff_get.mp h5).2 i a c
    have k1 : ∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length), PSu Fresh Bi S (ren (nm qs) (nm qs₁)) ps[i] ps'[i] := fun i a c =>
      pt_subst rfl (fun x a h => by rw [c1.1 x a h]; exact ⟨rfl, trivial⟩) _ (hk.p _ (List.getElem_mem a)).1 (hk.p _ (List.getElem_mem a)).2 (g i a c)
    have k2 : ∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length), pvs ps'[i] = (pvs ps[i]).map σ := fun i a c => pvs_ren c1 _ (hk.p _ (List.getElem_mem a)).1 (g i a c)
    have k3 : ps'.flatMap pvs = (ps.flatMap pvs).map σ := flat_ren hln k2
    have hin : ∀ x ∈ ps.flatMap pvs, x ∈ nm qs := fun x hx => by obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx; exact hk.pv p hp x hx
    -- shapes before and after
    have m1 : ∀ η', MtW ws η' ps' → MtW ws (fun x => ish η' (.var (σ x))) ps := by
      intro η' h
      rw [← h]; unfold MtW
      refine List.ext_getElem (by simp [hln]) fun i a c => ?_
      simp only [List.length_map] at a c
      simp only [List.getElem_map]
      exact ((k1 i a c).2.2.2 η' _ ⟨fun x a h => by rw [c1.1 x a h], fun x h => by show ish η' (.var (σ x)) = η' x; rw [c1.2 x h]; rfl⟩).symm
    have rk : ∀ {η' L ρ}, Rk (nm qs') η' ρ → Rk (nm qs) (fun x => ish η' (.var (σ x))) (pull Fresh Bi S L (ren (nm qs) (nm qs₁)) ρ) := by
      intro η' L ρ hk' x hx w hw
      rcases hw with ⟨a, h, hD⟩ | ⟨h, -⟩
      · rw [c1.1 x a h] at hD
        cases hD with
        | var hD => exact hk' _ (b2 ▸ (c2 x hx).1) w hD
        | other hD => simp [known] at hD
      · exact absurd (c2 x hx).2 (h _)
    refine ⟨qs', ps', b', prs', rfl, ⟨b1, b2 ▸ a2, hln ▸ hk.len, fun p hp => ?_, ?_, fun p hp x hx => ?_, nom_subst h6 hv hk.b, p1, ?_⟩, fun ha η' hη hm L ρ hr ht w hD => ?_, fun hS => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact ⟨(k1 i (by omega) hi).1, (k1 i (by omega) hi).2.1⟩
    · rw [k3]; exact hk.pn.map_on fun x hx y hy h => c3 x (hin x hx) y (hin y hy) h
    · have : x ∈ ps'.flatMap pvs := List.mem_flatMap.mpr ⟨p, hp, hx⟩
      rw [k3] at this; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
      rw [b2]; exact (c2 y (hin y hy)).1
    · refine hk.z.imp (fun h h' => h (List.length_eq_zero_iff.mp (by rw [hln, h']; rfl))) fun h => ?_
      subst h; exact List.length_eq_zero_iff.mp (by simpa using h7.length_eq.symm)
    · exact ha _ (fun x => hη _) (m1 η' hm) L _ (rk hr) (fun e he => by obtain ⟨e', h, k⟩ := p2 e he; exact k _ _ _ (ht e' h)) w (den_subst' h6 hsd hk.b hD)
    · rcases hS with h | ⟨η', hη, hm, L, ρ, hr, e', he, hD⟩
      · refine .inl fun η hη hm => ?_
        classical
        -- the shapes of the new names
        let η' : Id → Exp := fun y => if h : ∃ x ∈ nm qs, σ x = y then η h.choose else .bool true
        refine h η' (fun y => ?_) ?_
        · simp only [η']; split; exacts [hη _, rfl]
        · rw [← hm]; unfold MtW
          refine List.ext_getElem (by simp [hln]) fun i a c => ?_
          simp only [List.length_map] at a c
          simp only [List.getElem_map]
          rw [(k1 i c a).2.2.2 η' (fun x => ish η' (.var (σ x))) ⟨fun x a h => by rw [c1.1 x a h], fun x h => by show ish η' (.var (σ x)) = η' x; rw [c1.2 x h]; rfl⟩]
          refine ish_congr (hk.p _ (List.getElem_mem c)).1 fun x hx => ?_
          have hx' := hk.pv _ (List.getElem_mem c) x hx
          have hex : ∃ z ∈ nm qs, σ z = σ x := ⟨x, hx', rfl⟩
          show ish η' (.var (σ x)) = η x
          simp only [ish, η', dif_pos hex]
          rw [c3 _ hex.choose_spec.1 x hx' hex.choose_spec.2]
      · obtain ⟨e, h, k⟩ := p3 e' he
        exact .inr ⟨_, fun x => hη _, m1 η' hm, L, _, rk hr, e, h, k _ _ _ hD⟩

theorem ck_step [Flag] (hk : ClK Fresh Bi S ws.length qs ps b prs) (hw : ∀ w ∈ ws, isData w = true) (h : Holds Fresh Bi (.stepClause S (.mk qs (ps.map .exp) (.mk b prs)) (some c'))) : CT Fresh Bi S Q ws qs ps b prs c' := by
  generalize hB : ps.map Arg.exp = as at h
  cases h with
  | stepClause_CLAUSE_ctx1 hn h =>
    rename_i q q' n
    subst hB
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn
    obtain ⟨k1, k2⟩ := step_param (hk.q _ (he ▸ List.getElem_mem hi)) h
    have hnm : nm (qs.set n q') = nm qs := by
      unfold nm; rw [List.map_set, k2, ← he]; exact List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all
    refine ⟨_, ps, b, prs, rfl, ⟨fun q hm => ?_, hnm ▸ hk.qn, hk.len, hk.p, hk.pn, by rw [hnm]; exact hk.pv, hk.b, hk.pr, hk.z⟩, by unfold ApW; rw [hnm]; exact id, by unfold SkW; rw [hnm]; exact id⟩
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    exacts [hk.q q hm, k1]
  | stepClause_CLAUSE_ctx2 hn h =>
    rename_i a a' n
    subst hB
    obtain ⟨hi, e₂, h3, h4⟩ := arg_set hn h
    rw [h4]
    obtain ⟨a1, a2⟩ := hk.p _ (List.getElem_mem hi)
    obtain ⟨j1, j2, j3, j4⟩ := (pt_step _ a1 a2).1 _ h3
    have hpv : (ps.set n e₂).flatMap pvs = ps.flatMap pvs := by
      rw [List.flatMap_def, List.flatMap_def, List.map_set, j3]
      exact congrArg _ (List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all)
    have hM : ∀ η, MtW ws η (ps.set n e₂) ↔ MtW ws η ps := by
      intro η
      have hset : (ps.set n e₂).map (ish η) = (ps.map (ish η)).set n (ish η e₂) := List.map_set
      unfold MtW; rw [hset]
      constructor
      · intro h
        have h1 : ws[n]'(by rw [← h]; simpa using hi) = ish η e₂ := by simp [← h]
        have h2 : ish η e₂ = ish η ps[n] := by
          have := (Sm.data (j4 η) (hw _ (List.getElem_mem (l := ws) (n := n) (by rw [← h]; simpa using hi)))).mp h1.symm
          rw [this, h1]
        rw [← h, h2]; exact (List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all)
      · intro h
        have h1 : ws[n]'(by rw [← h]; simpa using hi) = ish η ps[n] := by simp [← h]
        have h2 : ish η e₂ = ish η ps[n] := by
          have := (Sm.data (j4 η) (hw _ (List.getElem_mem (l := ws) (n := n) (by rw [← h]; simpa using hi)))).mpr h1.symm
          rw [this, h1]
        rw [← h, h2]; exact (List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all)
    refine ⟨qs, _, b, prs, rfl, ⟨hk.q, hk.qn, by simpa using hk.len, fun p hm => ?_, hpv ▸ hk.pn, fun p hm x hx => ?_, hk.b, hk.pr, hk.z.imp (fun h h' => h (by simpa using h')) id⟩,
      fun ha η hη hm => ha η hη ((hM η).mp hm), fun hS => ?_⟩
    · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      exacts [hk.p p hm, ⟨j1, j2⟩]
    · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact hk.pv p hm x hx
      · exact hk.pv _ (List.getElem_mem hi) x (j3 ▸ hx)
    · rcases hS with h | ⟨η, hη, hm, r⟩
      · exact .inl fun η hη hm => h η hη ((hM η).mpr hm)
      · exact .inr ⟨η, hη, (hM η).mp hm, r⟩
  | stepClause_CLAUSE_ctx4 =>
    have : ps = [] := by simpa using hB
    have := hk.z.resolve_left (fun h => h this); simp at this

theorem cs_ren [Flag] (h : CsG Fresh Bi S Q ws cls) : ∀ {cls'}, cls.length = cls'.length → All2 (fun a b => SubstR Fresh (.clause {} a b)) cls cls' → CsG Fresh Bi S Q ws cls' := by
  induction h with
  | nil => intro cls' hl _; rw [List.length_eq_zero_iff.mp hl.symm]; exact .nil
  | cons hk ha hr ih =>
    intro cls' hl h
    match cls', hl with
    | c :: cls', hl =>
      obtain ⟨qs', ps', b', prs', rfl, k1, k2, k3⟩ := ck_ren (Q := Q) hk (h 0 (by simp) (by simp))
      exact .cons k1 (k2 ha) fun hS => ih (k3 hS) (by simpa using hl) fun i a b => h (i + 1) (by simp; omega) (by simp; omega)

theorem cs_step [Flag] (hw : ∀ w ∈ ws, isData w = true) (h : CsG Fresh Bi S Q ws cls) : ∀ {n c c'}, cls[n]? = some c → Holds Fresh Bi (.stepClause S c (some c')) → CsG Fresh Bi S Q ws (cls.set n c') := by
  induction h with
  | nil => intro n c c' h; simp at h
  | cons hk ha hr ih =>
    intro n c c' hn h
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn; subst hn
      obtain ⟨qs', ps', b', prs', rfl, k1, k2, k3⟩ := ck_step (Q := Q) hk hw h
      exact .cons k1 (k2 ha) fun hS => hr (k3 hS)
    | succ n => exact .cons hk ha fun hS => ih hS (by simpa using hn) h

variable (Fresh Bi S) in
/-- Arguments of the shapes `ws`. -/
def AsOk [Flag] (ws : List Exp) (as : List Exp) : Prop := (∀ a ∈ as, core a = true ∧ wn Fresh Bi S a ∧ pvs a = []) ∧ as.map (ish shT) = ws

theorem rs_step [Flag] {as : List Exp} (ha : AsOk Fresh Bi S ws as) (hw : ∀ w ∈ ws, isData w = true) (hc : CsG Fresh Bi S Q ws cls) (h : RSt Fresh Bi S (.match_ (as.map .exp) cls) e') :
    ∃ as' cls', e' = .match_ (as'.map .exp) cls' ∧ AsOk Fresh Bi S ws as' ∧ CsG Fresh Bi S Q ws cls' ∧ cls'.length = cls.length := by
  rcases h with h | ⟨as₀, cls₀, he, h⟩
  · cases h with
    | exp_MATCH hl h₁ hl' h₂ =>
      obtain ⟨as', rfl, h3⟩ := args_subst hl h₁
      have hln := h3.length_eq
      have k : ∀ i (h₁ : i < as.length) (h₂ : i < as'.length), core as'[i] = true ∧ PSu Fresh Bi S {} as[i] as'[i] := fun i a b => by
        have h4 := (List.forall₂_iff_get.mp h3).2 i a b
        obtain ⟨h5, h6, -⟩ := ha.1 _ (List.getElem_mem a)
        exact ⟨core_subst h4 subD_nil h5, pt_subst rfl (by simp) _ (core_pt h5) h6 h4⟩
      refine ⟨as', _, rfl, ⟨fun a hm => ?_, ?_⟩, cs_ren hc hl' h₂, hl'.symm⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        obtain ⟨k1, k2, k3, k4, -⟩ := k i (by omega) hi
        exact ⟨k1, k3, by rw [k4.1 (by simp)]; exact (ha.1 _ (List.getElem_mem _)).2.2⟩
      · rw [← ha.2]; refine List.ext_getElem (by simp [hln]) fun i a b => ?_
        simp only [List.length_map] at a b
        simp only [List.getElem_map]; exact (k i b a).2.2.2.2 _ _ ⟨by simp, fun _ _ => rfl⟩
  · cases he
    rcases h with ⟨n, x, x', hn, h, rfl⟩ | ⟨n, x, x', hn, h, rfl⟩
    · obtain ⟨hi, e₂, h3, h4⟩ := arg_set hn h
      obtain ⟨a1, a2, a3⟩ := ha.1 _ (List.getElem_mem hi)
      obtain ⟨b1, b2, b3⟩ := core_ish sh_shT a1 a2 h3
      refine ⟨as.set n e₂, cls, by rw [h4], ⟨fun a hm => ?_, ?_⟩, hc, rfl⟩
      · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
        exacts [ha.1 a hm, ⟨b1.1, b1.2, b2.trans a3⟩]
      · rw [← ha.2, List.map_set, b3]; exact List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all
    · exact ⟨as, _, rfl, ha, cs_step hw hc hn h, by simp⟩

theorem rs_all [Flag] (hw : ∀ w ∈ ws, isData w = true) (h : RS Fresh Bi S e e') : ∀ {as : List Exp} {cls}, e = .match_ (as.map .exp) cls → AsOk Fresh Bi S ws as → CsG Fresh Bi S Q ws cls →
    ∃ as' cls', e' = .match_ (as'.map .exp) cls' ∧ AsOk Fresh Bi S ws as' ∧ CsG Fresh Bi S Q ws cls' ∧ cls'.length = cls.length := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun he ha hc => ⟨_, _, he, ha, hc, rfl⟩
  | head h _ ih =>
    rintro as cls rfl ha hc
    obtain ⟨as', cls', rfl, h1, h2, h3⟩ := rs_step ha hw hc h
    obtain ⟨as₂, cls₂, h4, h5, h6, h7⟩ := ih rfl h1 h2
    exact ⟨as₂, cls₂, h4, h5, h6, h7.trans h3⟩

theorem sc_flat : ∀ {ems : List ExpMatch}, (∀ p ∈ ems, pvs p.1 = []) → (ems.flatMap fun p => pvs p.2).Nodup → Sc ems
  | [], _, _ => trivial
  | p :: ems, h, hn => by
    simp only [List.flatMap_cons] at hn
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp hn
    refine ⟨h1, fun x _ => by rw [h p (.head _)]; simp, fun q hq x hx => ⟨by rw [h p (.head _)]; simp, fun hx' => h3 x hx' x (List.mem_flatMap.mpr ⟨q, hq, hx⟩) rfl⟩, sc_flat (fun q hq => h q (.tail _ hq)) h2⟩

/-- **Every result comes from the first clause that applies.** -/
theorem cs_sound [F : Flag] (kF : F.on) (hw : ∀ w ∈ ws, isData w = true) : ∀ {as : List Exp} {cls : List Clause} {L ρ w}, AsOk Fresh Bi S ws as → CsG Fresh Bi S Q ws cls →
    Den Fresh Bi S L ρ (.match_ (as.map .exp) cls) w → Q w := by
  intro as cls
  induction hN : cls.length using Nat.strong_induction_on generalizing as cls with
  | _ N ih =>
    intro L ρ w ha hc hD
    cases hc with
    | nil => exact wb_den hD (.mt (fun a h => (ha.1 a h).1) (by simp) (by simp))
    | @cons qs ps b prs rest hk hA hr =>
      have hla : as.length = ps.length := by rw [hk.len, ← ha.2]; simp
      have e1 : (as.zip ps).map (·.1) = as := List.map_fst_zip (by omega)
      have e2 : (as.zip ps).map (·.2) = ps := List.map_snd_zip (by omega)
      have hM : ∀ η, Mt η (as.zip ps) ↔ MtW ws η ps := by
        intro η
        have h0 : ∀ a ∈ as, ish η a = ish shT a := fun a hm => ish_congr (core_pt (ha.1 a hm).1) fun x hx => by rw [(ha.1 a hm).2.2] at hx; simp at hx
        rw [MtW, ← ha.2]
        constructor
        · intro h; refine List.ext_getElem (by simp [hla]) fun i a c => ?_
          simp only [List.length_map] at a c
          have := h (as[i], ps[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
          simp only [List.getElem_map]; rw [← h0 _ (List.getElem_mem c)]; exact this.symm
        · intro h p hp
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          simp only [List.length_zip] at hi
          have := List.getElem_of_eq h (i := i) (by simp; omega)
          simp only [List.getElem_map] at this
          simp only [List.getElem_zip]; rw [h0 _ (List.getElem_mem _)]; exact this.symm
      have hz : ∀ p ∈ as.zip ps, pvs p.1 = [] := fun p hp => (ha.1 _ (List.of_mem_zip hp).1).2.2
      have hsc : Sc (as.zip ps) := sc_flat hz (by
        have : (as.zip ps).flatMap (fun p => pvs p.2) = ((as.zip ps).map (·.2)).flatMap pvs := by rw [List.flatMap_map]
        rw [e2] at this
        rw [this]; exact hk.pn)
      refine gd2_den hD ?_
      have hg := Gd2.cl (Fresh := Fresh) (Bi := Bi) (S := S) (Q := Q) F (ems := as.zip ps) (qs := qs) (b := b) (prs := prs) (rest := rest) hk.q
        ⟨fun p hp => ⟨(ha.1 _ (List.of_mem_zip hp).1).1, (ha.1 _ (List.of_mem_zip hp).1).2.1⟩, fun p hp => hk.p _ (List.of_mem_zip hp).2, hsc,
          fun p hp x hx => by rw [hz p hp] at hx; exact hk.pv _ (List.of_mem_zip hp).2 x (by simpa using hx)⟩ hk.b ⟨hk.pr.o, fun p hp => hk.pr p (List.mem_of_mem_tail hp), fun _ => hk.pr⟩
        (fun η hη hm => hA η hη ((hM η).mp hm)) fun hS => .den fun e' he L ρ w hD => ?_
      · rwa [e1, e2] at hg
      · have hS' : SkW Fresh Bi S ws qs ps prs := by
          rcases hS kF with h | ⟨η, hη, hm, r⟩
          · exact .inl fun η hη hm => h η hη ((hM η).mpr hm)
          · exact .inr ⟨η, hη, (hM η).mp hm, r⟩
        rw [e1] at he
        obtain ⟨as', cls', rfl, h1, h2, h3⟩ := rs_all hw he rfl ha (hr hS')
        exact ih _ (by subst hN; simp) h3 h1 h2 hD

end

end RuleTr
