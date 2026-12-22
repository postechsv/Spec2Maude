import Spec2MaudeLean.FunPat
import Spec2MaudeLean.FunFl

/-!
# A matching step loses no result (step H7 of `PLAN.md`)

`PP V ems`: the pairs (value, pattern) are data against patterns, no variable occurs twice, and the
records of a pair have the same order (`ROp`). `Mat η ems`: with the values `η`, every pattern has the
shape of its value. `dec_mat`: if `ems` becomes `ems'` by a matching step with the substitution `s`,
then `PP` holds for `ems'`, and values that match `ems'` match `ems` when `s` is put back.
-/

namespace RuleTr

set_option linter.unusedSectionVars false

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

theorem key_uniq : ∀ {l : List (Id × Exp)}, (l.map Prod.fst).Nodup → (x, a) ∈ l → (x, b) ∈ l → a = b
  | [], _, h, _ => by simp at h
  | (y, c) :: l, hn, h, h' => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h1 | h1 <;> rcases List.mem_cons.mp h' with h2 | h2
    · cases h1; cases h2; rfl
    · cases h1; exact absurd (by simp; exact ⟨_, h2⟩) hn.1
    · cases h2; exact absurd (by simp; exact ⟨_, h1⟩) hn.1
    · exact key_uniq hn.2 h1 h2

def PP (V : Id → Exp → Prop) (ems : List ExpMatch) : Prop :=
  (∀ p ∈ ems, isData p.1 = true ∧ pat p.2 = true ∧ ROp V (strip p.1) p.2) ∧ (ems.flatMap fun p => evars p.2).Nodup

def Mat (η : Id → Exp) (ems : List ExpMatch) : Prop := ∀ p ∈ ems, ist η p.2 = strip p.1

/-- A type after steps and substitutions of values. -/
def Reach (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Typ → Typ → Prop :=
  Relation.ReflTransGen fun a b => Holds Fresh Bi (.stepTyp S a (some b)) ∨ ∃ s : Subst, s.typ = [] ∧ SubstR Fresh (.typ s a b)

/-- The shapes that a variable quantified in `qs` may be guessed to have. -/
def QV (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (qs : List Param) (x : Id) (w : Exp) : Prop :=
  ∃ t t' v, .exp x t ∈ qs ∧ Reach Fresh Bi S t t' ∧ ValOf S t' v ∧ w = strip v

def ExpPs (qs : List Param) : Prop := ∀ q ∈ qs, isExpParam q = true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-- What a matching substitution looks like. -/
structure MS (ems : List ExpMatch) (s : Subst) : Prop where
  typ : s.typ = []
  data : ∀ x a, (x, a) ∈ s.exp → isData a = true
  nd : (s.exp.map Prod.fst).Nodup
  sub : ∀ x a, (x, a) ∈ s.exp → x ∈ ems.flatMap fun p => evars p.2

theorem MS.nil : MS ems {} := ⟨rfl, by simp, by simp, by simp⟩

theorem qv_param (hq : ExpPs qs) {s : Subst} (hs : s.typ = []) (hl : qs.length = qs'.length) (h : All2 (fun a b => SubstR Fresh (.param s a b)) qs qs') :
    ExpPs qs' ∧ ∀ x w, QV Fresh Bi S qs' x w → QV Fresh Bi S qs x w := by
  have key : ∀ i (h₁ : i < qs.length) (h₂ : i < qs'.length), ∃ x t t', qs[i] = .exp x t ∧ qs'[i] = .exp x t' ∧ SubstR Fresh (.typ s t t') := by
    intro i h₁ h₂
    have h3 := hq _ (List.getElem_mem h₁)
    have h4 := h i h₁ h₂
    generalize qs[i] = a at *; generalize qs'[i] = b at *
    cases h4 with
    | param_EXP h => exact ⟨_, _, _, rfl, rfl, h⟩
    | _ => simp [isExpParam] at h3
  constructor
  · intro q hq'; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq'
    obtain ⟨x, t, t', -, h2, -⟩ := key i (hl ▸ hi) hi; rw [h2]; rfl
  · rintro x w ⟨t, t', v, h1, h2, h3, h4⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h1
    obtain ⟨y, u, u', h5, h6, h7⟩ := key i (hl ▸ hi) hi
    rw [he] at h6; cases h6
    exact ⟨u, t', v, h5 ▸ List.getElem_mem _, .head (.inr ⟨s, hs, h7⟩) h2, h3, h4⟩

/-- `s` put back into `η'`. -/
noncomputable def back (s : Subst) (η' : Id → Exp) : Id → Exp := fun x => by
  classical exact if h : ∃ a, (x, a) ∈ s.exp then strip h.choose else η' x

theorem back_ext {s : Subst} (hn : (s.exp.map Prod.fst).Nodup) (η' : Id → Exp) : Ext s η' (back s η') := by
  constructor
  · intro x a h
    have h' : ∃ a, (x, a) ∈ s.exp := ⟨a, h⟩
    simp only [back, h', dite_true]
    rw [key_uniq hn h'.choose_spec h]
  · intro x h
    have : ¬ ∃ a, (x, a) ∈ s.exp := by simpa using h
    simp [back, this]

theorem subst_pairsP {s : Subst} {ems₂ ems₂' : List ExpMatch} (hl : ems₂.length = ems₂'.length) (hd : ∀ x a, (x, a) ∈ s.exp → isData a = true)
    (h₂ : All2 (fun a b => SubstR Fresh (.exp s a.1 b.1)) ems₂ ems₂') (h₃ : All2 (fun a b => SubstR Fresh (.exp s a.2 b.2)) ems₂ ems₂')
    (hp : ∀ p ∈ ems₂, isData p.1 = true ∧ pat p.2 = true ∧ ROp V (strip p.1) p.2)
    (hV : ∀ x ∈ ems₂.flatMap (fun p => evars p.2), ∀ a, (x, a) ∈ s.exp → V x (strip a)) (hV' : ∀ x w, V' x w → V x w) :
    (∀ p ∈ ems₂', isData p.1 = true ∧ pat p.2 = true ∧ ROp V' (strip p.1) p.2) ∧
    (ems₂'.flatMap fun p => evars p.2).Sublist (ems₂.flatMap fun p => evars p.2) ∧
    ∀ η' η, Ext s η' η → Mat η' ems₂' → Mat η ems₂ := by
  have key : ∀ i (h₁ : i < ems₂.length) (h₂' : i < ems₂'.length), isData ems₂'[i].1 = true ∧ strip ems₂'[i].1 = strip ems₂[i].1 ∧
      pat ems₂'[i].2 = true ∧ (evars ems₂'[i].2).Sublist (evars ems₂[i].2) ∧ (∀ η' η, Ext s η' η → ist η' ems₂'[i].2 = ist η ems₂[i].2) ∧
      ROp V' (strip ems₂'[i].1) ems₂'[i].2 := by
    intro i h₁ h₂'
    obtain ⟨a1, a2, a3⟩ := hp _ (List.getElem_mem h₁)
    obtain ⟨b1, b2⟩ := data_subst (h₂ i h₁ h₂') a1
    obtain ⟨c1, c2, c3, -, c4⟩ := pat_subst hd a2 (h₃ i h₁ h₂')
    exact ⟨b1, b2, c1, c2, c3, b2 ▸ c4 V V' _ (fun x hx => hV x (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hx⟩)) hV' a3⟩
  refine ⟨fun p hp => ?_, flatMap_sublist hl fun i h₁ h₂ => (key i h₁ h₂).2.2.2.1, fun η' η he hm p hp => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨a, -, b, -, -, c⟩ := key i (hl ▸ hi) hi; exact ⟨a, b, c⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨-, a, -, -, b, -⟩ := key i hi (hl ▸ hi)
    rw [← a, ← b η' η he]; exact hm _ (List.getElem_mem _)

/-- The result of a matching step with the substitution `s`. -/
structure Dec (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (V : Id → Exp → Prop) (qs : List Param) (ems : List ExpMatch) (s : Subst)
    (qs' : List Param) (ems' : List ExpMatch) : Prop where
  ps : ExpPs qs'
  qv : ∀ x w, QV Fresh Bi S qs' x w → QV Fresh Bi S qs x w
  ms : MS ems s
  pp : PP V ems'
  vs : ∀ x ∈ ems'.flatMap fun p => evars p.2, x ∈ ems.flatMap fun p => evars p.2
  mat : ∀ η' η, Ext s η' η → Mat η' ems' → Mat η ems

/-- A step of one pair, in a list of pairs. -/
theorem dec_ctx {qs₁ qs qs₂ qs' qs₂' : List Param} {ems₁ ems₂ ems' ems₂' : List ExpMatch} {em : ExpMatch} {s : Subst}
    (hq : ExpPs (qs₁ ++ qs ++ qs₂)) (hpp : PP V (ems₁ ++ em :: ems₂))
    (hl : qs₂.length = qs₂'.length) (h₁ : All2 (fun a b => SubstR Fresh (.param s a b)) qs₂ qs₂') (hl' : ems₂.length = ems₂'.length)
    (h₂ : All2 (fun a b => SubstR Fresh (.exp s a.1 b.1)) ems₂ ems₂') (h₃ : All2 (fun a b => SubstR Fresh (.exp s a.2 b.2)) ems₂ ems₂')
    (ih : ExpPs qs → PP V [em] → Dec Fresh Bi S V qs [em] s qs' ems') :
    Dec Fresh Bi S V (qs₁ ++ qs ++ qs₂) (ems₁ ++ em :: ems₂) s (qs₁ ++ qs' ++ qs₂') (ems₁ ++ ems' ++ ems₂') := by
  obtain ⟨hp, hn⟩ := hpp
  have hq0 : ExpPs qs := fun q h => hq q (by simp [h])
  have hq1 : ExpPs qs₁ := fun q h => hq q (by simp [h])
  have hq2 : ExpPs qs₂ := fun q h => hq q (by simp [h])
  have mon : ∀ {l l' : List Param}, (∀ q ∈ l, q ∈ l') → ∀ x w, QV Fresh Bi S l x w → QV Fresh Bi S l' x w :=
    fun h x w ⟨t, t', v, a, b⟩ => ⟨t, t', v, h _ a, b⟩
  simp only [List.flatMap_append, List.flatMap_cons] at hn
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
  obtain ⟨m1, m2, m3⟩ := List.nodup_append.mp n2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih hq0 ⟨by simpa using hp em (by simp), by simpa using m1⟩
  obtain ⟨b1, b2⟩ := qv_param (Bi := Bi) (S := S) hq2 a3.typ hl h₁
  have hV : ∀ x w, QV Fresh Bi S (qs₁ ++ qs' ++ qs₂') x w → QV Fresh Bi S (qs₁ ++ qs ++ qs₂) x w := by
    rintro x w ⟨t, t', v, h, r⟩
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact ⟨t, t', v, by simp [h], r⟩
    · exact mon (by simp +contextual) x w (a2 x w ⟨t, t', v, h, r⟩)
    · exact mon (by simp +contextual) x w (b2 x w ⟨t, t', v, h, r⟩)
  have hs : ∀ x a, (x, a) ∈ s.exp → x ∈ evars em.2 := fun x a h => by simpa using a3.sub x a h
  obtain ⟨c1, c2, c3⟩ := subst_pairsP hl' a3.data h₂ h₃ (fun p h => hp p (by simp [h]))
    (fun x hx a h => absurd rfl (m3 x (hs x a h) x hx)) (fun _ _ h => h)
  simp only [List.flatMap_append, List.flatMap_singleton] at a5
  refine ⟨?_, hV, ⟨a3.typ, a3.data, a3.nd, fun x a h => by simp [hs x a h]⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro q h; simp only [List.mem_append] at h
    rcases h with (h | h) | h; exacts [hq1 q h, a1 q h, b1 q h]
  · intro p h; simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact hp p (by simp [h])
    · exact a4.1 p h
    · exact c1 p h
  · simp only [List.flatMap_append]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨n1, a4.2, fun x h y h' => n3 x h y (by simp [a5 y h'])⟩, m2.sublist c2, fun x h y h' => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact n3 x h y (by simp only [List.mem_append]; exact .inr (c2.subset h'))
    · exact m3 x (a5 x h) y (c2.subset h')
  · intro x h; simp only [List.flatMap_append, List.flatMap_cons, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    exacts [.inl h, .inr (.inl (a5 x h)), .inr (.inr (c2.subset h))]
  · intro η' η he hm p h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · rw [← hm p (by simp [h])]
      refine ist_congr (hp p (by simp [h])).2.1 fun x hx => he.2 x fun a ha => ?_
      exact n3 x (List.mem_flatMap.mpr ⟨p, h, hx⟩) x (by simp [hs x a ha]) rfl
    · exact a6 η' η he (fun q h => hm q (by simp [h])) _ (.head _)
    · exact c3 η' η he (fun q h => hm q (by simp [h])) p h

/-- What a matching step does. -/
def MatJ (Fresh : Id → Prop) (Bi : Builtins) : J → Prop
  | .stepExpmatchPlain _ ems (some ems') => ∀ V, PP V ems →
      PP V ems' ∧ (ems'.flatMap fun p => evars p.2).Sublist (ems.flatMap fun p => evars p.2) ∧ ∀ η, Mat η ems' → Mat η ems
  | .stepExpmatch S qs ems s qs' (some ems') => ∀ V, ExpPs qs → PP V ems → Dec Fresh Bi S V qs ems s qs' ems'
  | _ => True

theorem pat_zip {es es' : List Exp} (f : ExpMatch → List Id) (hf : f = fun p => evars p.2) (hl : es.length = es'.length) :
    (es.zip es').flatMap f = es'.flatMap evars := by
  subst hf
  induction es generalizing es' with
  | nil => cases es' <;> simp at hl ⊢
  | cons e es ih => cases es' with
    | nil => simp at hl
    | cons e' es' => simp [ih (by simpa using hl)]

theorem pp_zip {es es' : List Exp} (hl : es.length = es'.length) (h₁ : ∀ e ∈ es, isData e = true) (h₂ : ∀ e ∈ es', pat e = true)
    (h : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), ROp V (strip es[i]) es'[i]) (hn : (es'.flatMap evars).Nodup) : PP V (es.zip es') := by
  refine ⟨fun p hp => ?_, by rw [pat_zip _ rfl hl]; exact hn⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [List.getElem_zip]
  exact ⟨h₁ _ (List.getElem_mem _), h₂ _ (List.getElem_mem _), h i _ _⟩

theorem mat_zip {es es' : List Exp} (hl : es.length = es'.length) (h : Mat η (es.zip es')) : es'.map (ist η) = es.map strip := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp at h₁ h₂ ⊢
  simpa using h (es[i], es'[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)

theorem dataL_vars {es : List Exp} (h : ∀ e ∈ es, isData e = true) : es.flatMap evars = [] := by
  rw [List.flatMap_eq_nil_iff]; exact fun e he => evars_data _ _ le_rfl (h e he)

theorem dec_matJ {j : J} (h : Holds Fresh Bi j) : MatJ Fresh Bi j := by
  induction h
  case stepExpmatchPlain_ctx1 h _ =>
    intro V ⟨h1, h2⟩
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    obtain ⟨d, e⟩ := data_step h a
    refine ⟨⟨by simpa using ⟨d, b, e ▸ c⟩, by simpa using h2⟩, by simp, fun η hm => ?_⟩
    simp only [Mat, List.forall_mem_singleton] at hm ⊢; rw [hm, e]
  case stepExpmatchPlain_ctx2 h _ =>
    intro V ⟨h1, h2⟩
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    obtain ⟨d, e, f, g⟩ := pat_step b h
    refine ⟨⟨by simpa using ⟨a, d, g _ _ c⟩, by simpa [e] using h2⟩, by simp [e], fun η hm => ?_⟩
    simp only [Mat, List.forall_mem_singleton] at hm ⊢; rw [← hm, f]
  case stepExpmatchPlain_eq h1 h2 h =>
    intro V _
    refine ⟨⟨by simp, by simp⟩, by simp, fun η _ => ?_⟩
    simp only [Mat, List.forall_mem_singleton]
    rw [ist_data _ _ _ le_rfl (isVal_data h2), sameVal_strip h]
  case stepExpmatchPlain_TUP hl =>
    intro V ⟨h1, h2⟩
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    simp only [isData, isDataL_iff, pat, patL_iff, strip, stripL_eq] at a b c
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, evars, evarsL_eq] at h2
    refine ⟨pp_zip hl a b (fun i h₁ h₂ => ?_) h2, by rw [pat_zip _ rfl hl]; simp [evars, evarsL_eq], fun η hm => ?_⟩
    · have := c.tup_inv i (by simpa using h₁) h₂; rwa [List.getElem_map] at this
    · simp only [Mat, List.forall_mem_singleton, ist, istL_eq, strip, stripL_eq]; rw [mat_zip hl hm]
  case stepExpmatchPlain_LIST_good hl =>
    intro V ⟨h1, _⟩
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    have b : isData _ = true := b
    have c := c.data_inv b
    simp only [isData, isDataL_iff, strip, stripL_eq] at a b c
    refine ⟨pp_zip hl a (fun e he => pat_data _ le_rfl (b e he)) (fun i h₁ h₂ => ?_) (by rw [dataL_vars b]; simp), by rw [pat_zip _ rfl hl, dataL_vars b]; simp, fun η hm => ?_⟩
    · cases c with
      | list c =>
        have := c _ rfl i (by simpa using h₁) (by simpa using h₂)
        rw [List.getElem_map, List.getElem_map] at this; exact .data (b _ (List.getElem_mem _)) this
    · simp only [Mat, List.forall_mem_singleton, ist, strip, stripL_eq]
      rw [← mat_zip hl hm, List.map_congr_left fun e he => ist_data η _ e le_rfl (b e he)]
  case stepExpmatchPlain_INJ_good h =>
    subst h
    intro V ⟨h1, h2⟩
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    simp only [isData, pat, strip] at a b c
    refine ⟨⟨by simpa using ⟨a, b, c.inj_inv⟩, by simpa [evars] using h2⟩, by simp [evars], fun η hm => ?_⟩
    simp only [Mat, List.forall_mem_singleton, ist, strip] at hm ⊢; rw [hm]
  case stepExpmatchPlain_OPT_good_none =>
    intro V _
    exact ⟨⟨by simp, by simp⟩, by simp, fun η _ => by simp [Mat, ist, strip]⟩
  case stepExpmatchPlain_OPT_good_some =>
    intro V ⟨h1, h2⟩
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    have b : isData _ = true := b
    have c := c.data_inv b
    simp only [isData, strip] at a b c
    have hv := evars_data _ _ le_rfl b
    cases c with
    | some c =>
      refine ⟨⟨by simpa using ⟨a, pat_data _ le_rfl b, .data b (c _ rfl)⟩, by simp [hv]⟩, by simp [hv], fun η hm => ?_⟩
      simp only [Mat, List.forall_mem_singleton, ist, strip] at hm ⊢; rw [← hm, ist_data _ _ _ le_rfl b]
  case stepExpmatchPlain_STR efs efs' es _ t t' hl hm =>
    intro V ⟨h1, _⟩
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    have b : isData _ = true := b
    have c := c.data_inv b
    simp only [isData, isDataF_iff, strip, stripF_eq] at a b c
    cases c with
    | str hn hc =>
      obtain ⟨h3, h4⟩ := hn _ _ rfl
      have hfa : ∀ l : List ExpField, (l.map stripFd).map ExpField.a = l.map ExpField.a := by
        intro l; rw [List.map_map]; exact List.map_congr_left fun f _ => by simp [stripFd, ExpField.a]
      rw [hfa, hfa] at h3; rw [hfa] at h4
      have hl2 : efs.length = efs'.length := by simpa using congrArg List.length h3
      have hes : es = efs.map ExpField.e := by
        refine List.ext_getElem (by simp [hl2, hl]) fun i h₁ h₂ => ?_
        have h₂' : i < efs'.length := hl ▸ h₁
        obtain ⟨k, hk, he⟩ := List.getElem_of_mem (hm i h₂' h₁)
        have h5 : (efs.map ExpField.a)[k]'(by simpa using hk) = (efs.map ExpField.a)[i]'(by simpa [hl2] using h₂') := by
          rw [List.getElem_map, he]; simp only [ExpField.a, h3, List.getElem_map]
        have hki : k = i := (List.Nodup.getElem_inj_iff h4).mp h5
        subst hki; simp [he, ExpField.e]
      subst hes
      have hd' : ∀ e ∈ efs'.map ExpField.e, isData e = true := by
        intro e he; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he; exact b f hf
      have hl3 : (efs.map ExpField.e).length = (efs'.map ExpField.e).length := by simp [hl2]
      refine ⟨pp_zip hl3 (fun e he => ?_) (fun e he => pat_data _ le_rfl (hd' e he)) (fun i h₁ h₂ => .data (hd' _ (List.getElem_mem _)) ?_)
        (by rw [dataL_vars hd']; simp), by rw [pat_zip _ rfl hl3, dataL_vars hd']; simp, fun η hm => ?_⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he; exact a f hf
      · have := hc _ _ rfl i (by simpa using h₁) (by simpa using h₂)
        simpa [stripFd, ExpField.e] using this
      · have h6 := mat_zip hl3 hm
        rw [List.map_congr_left fun e he => ist_data η _ e le_rfl (hd' e he)] at h6
        simp only [Mat, List.forall_mem_singleton, ist, strip, stripF_eq, Exp.str.injEq, true_and]
        refine List.ext_getElem (by simp [hl2]) fun i h₁ h₂ => ?_
        have e1 := congrArg (·[i]?) h6
        have e2 := congrArg (·[i]?) h3
        simp at h₁ h₂
        simp [h₁, h₂] at e1 e2
        simp [stripFd, e1, e2]
  case stepExpmatch_plain ih =>
    intro V hq hp
    obtain ⟨a, b, c⟩ := ih V hp
    refine ⟨hq, fun _ _ h => h, .nil, a, fun x hx => b.subset hx, fun η' η he hm => c η ?_⟩
    have : η = η' := funext fun x => he.2 x (by simp)
    exact this ▸ hm
  case stepExpmatch_ctx hl h₁ hl' h₂ h₃ ih =>
    exact fun V hq hp => dec_ctx hq hp hl h₁ hl' h₂ h₃ (ih V)
  all_goals first
    | trivial
    | (simp only [MatJ]; done)
    | (intro V ⟨h1, _⟩; have := (h1 _ (.head _)).2.1; simp [pat, isData] at this; done)
    | (intro V _ ⟨h1, _⟩; have := (h1 _ (.head _)).2.1; simp [pat, isData] at this; done)

end

end RuleTr
