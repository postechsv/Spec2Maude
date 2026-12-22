import Spec2MaudeLean.RuleGu

/-!
# Matching the arguments of a definition: patterns (step H7 of `PLAN.md`)

A pattern here is a variable, a constructor or tuple of patterns, or data (`pat`). `ist η p` is the
shape of `p` with the values `η`. Formal matching decomposes pairs (value, pattern) step by step;
`RO a p` says that records at the same position have the same fields in the same order, which
`Step_expmatch_plain/STR` does not check. It holds for two values of the declared shape of one type
(`ro_val`), hence also after `MATCH-guess`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

mutual
def pat : Exp → Bool
  | .var _ => true
  | .tup es => patL es
  | .inj _ _ e _ => pat e
  | e => isData e
def patL : List Exp → Bool
  | [] => true
  | e :: es => pat e && patL es
end

mutual
/-- The variables of a pattern. -/
def evars : Exp → List Id
  | .var x => [x]
  | .tup es => evarsL es
  | .inj _ _ e _ => evars e
  | _ => []
def evarsL : List Exp → List Id
  | [] => []
  | e :: es => evars e ++ evarsL es
end

theorem evarsL_eq : ∀ es : List Exp, evarsL es = es.flatMap evars
  | [] => rfl
  | e :: es => by simp [evarsL, evarsL_eq es]

mutual
/-- The shape of a pattern with the shapes `η` for the variables. -/
def ist (η : Id → Exp) : Exp → Exp
  | .var x => η x
  | .tup es => .tup (istL η es)
  | .inj _ m e _ => .inj dT m (ist η e) none
  | e => strip e
def istL (η : Id → Exp) : List Exp → List Exp
  | [] => []
  | e :: es => ist η e :: istL η es
end

theorem patL_iff : ∀ {es : List Exp}, patL es = true ↔ ∀ e ∈ es, pat e = true
  | [] => by simp [patL]
  | e :: es => by simp [patL, patL_iff]

theorem istL_eq (η : Id → Exp) : ∀ es : List Exp, istL η es = es.map (ist η)
  | [] => rfl
  | e :: es => by simp [istL, istL_eq η es]

theorem pat_ind {P : Exp → Prop} (hv : ∀ x, P (.var x)) (ht : ∀ es, (∀ e ∈ es, pat e = true → P e) → patL es = true → P (.tup es))
    (hi : ∀ t m e q, P e → pat e = true → P (.inj t m e q)) (hd : ∀ e, isData e = true → (∀ es, e ≠ .tup es) → (∀ t m e' q, e ≠ .inj t m e' q) → P e) :
    ∀ (n : ℕ) e, sizeOf e ≤ n → pat e = true → P e := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e h hp
    cases e with
    | var x => exact hv x
    | tup es =>
      refine ht es (fun e he hp' => ih e ?_ hp') (by simpa [pat] using hp)
      have := List.sizeOf_lt_of_mem he; simp at h; omega
    | inj t m e q =>
      have hp : pat e = true := by simpa [pat] using hp
      exact hi t m e q (ih e (by simp at h; omega) hp) hp
    | _ => exact hd _ (by simpa [pat] using hp) (by simp) (by simp)

theorem pat_data {e : Exp} : ∀ (n : ℕ), sizeOf e ≤ n → isData e = true → pat e = true := by
  intro n
  induction n generalizing e with
  | zero => intro h; cases e <;> simp at h
  | succ n ih =>
    intro h hd
    cases e with
    | tup es =>
      simp only [pat, patL_iff]; simp only [isData, isDataL_iff] at hd
      intro e he; have := List.sizeOf_lt_of_mem he; simp at h; exact ih (by omega) (hd e he)
    | inj t m e q => simp only [pat]; simp at h; exact ih (by omega) (by simpa [isData] using hd)
    | _ => simpa [pat] using hd

theorem ist_data (η : Id → Exp) : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → isData e = true → ist η e = strip e := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e h hd
    cases e with
    | var => simp [isData] at hd
    | tup es =>
      simp only [ist, strip, istL_eq, stripL_eq]; simp only [isData, isDataL_iff] at hd
      congr 1; refine List.map_congr_left fun e he => ?_
      have := List.sizeOf_lt_of_mem he; simp at h; exact ih e (by omega) (hd e he)
    | inj t m e q => simp only [ist, strip]; simp at h; rw [ih e (by omega) (by simpa [isData] using hd)]
    | _ => simp [ist]

theorem evars_data : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → isData e = true → evars e = [] := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e h hd
    cases e with
    | var => simp [isData] at hd
    | tup es =>
      simp only [evars, evarsL_eq, List.flatMap_eq_nil_iff]; simp only [isData, isDataL_iff] at hd
      intro e he; have := List.sizeOf_lt_of_mem he; simp at h; exact ih e (by omega) (hd e he)
    | inj t m e q => simp at h; simp only [evars]; exact ih e (by omega) (by simpa [isData] using hd)
    | _ => rfl

theorem ist_congr {η η' : Id → Exp} (hp : pat p = true) : (∀ x ∈ evars p, η x = η' x) → ist η p = ist η' p := by
  refine pat_ind (P := fun p => (∀ x ∈ evars p, η x = η' x) → ist η p = ist η' p) ?_ ?_ ?_ ?_ _ p le_rfl hp
  · intro x h; exact h x (by simp [evars])
  · intro es ih hp h
    simp only [ist, istL_eq]; rw [patL_iff] at hp
    congr 1; refine List.map_congr_left fun e he => ih e he (hp e he) fun x hx => h x ?_
    simp only [evars, evarsL_eq, List.mem_flatMap]; exact ⟨e, he, hx⟩
  · intro t m e q ih _ h; simp only [ist]; rw [ih (by simpa [evars] using h)]
  · intro e hd _ _ _; rw [ist_data _ _ _ le_rfl hd, ist_data _ _ _ le_rfl hd]

theorem flatMap_sublist {α β : Type} {f : α → List β} : ∀ {l l' : List α} (hl : l.length = l'.length)
    (h : ∀ i (h₁ : i < l.length) (h₂ : i < l'.length), (f l'[i]).Sublist (f l[i])), (l'.flatMap f).Sublist (l.flatMap f)
  | [], [], _, _ => .refl _
  | a :: l, b :: l', hl, h => by
    simp only [List.flatMap_cons]
    exact (h 0 (by simp) (by simp)).append (flatMap_sublist (by simpa using hl) fun i h₁ h₂ => h (i + 1) (by simp; omega) (by simp; omega))

/-! ## Records in the same order -/

/-- At equal positions of the shapes `u` and `w`, records have the same fields in the same order. -/
inductive ROd : Exp → Exp → Prop
  | num : ROd u (.num n)
  | bool : ROd u (.bool b)
  | text : ROd u (.text t)
  | tup (h : ∀ us, u = .tup us → ∀ i (h₁ : i < us.length) (h₂ : i < ws.length), ROd us[i] ws[i]) : ROd u (.tup ws)
  | list (h : ∀ us, u = .list us → ∀ i (h₁ : i < us.length) (h₂ : i < ws.length), ROd us[i] ws[i]) : ROd u (.list ws)
  | none : ROd u (.opt none)
  | some (h : ∀ u', u = .opt (some u') → ROd u' w) : ROd u (.opt (some w))
  | inj (h : ∀ t' u' q', u = .inj t' m u' q' → ROd u' w) : ROd u (.inj t m w q)
  | str {gs : List ExpField} (hn : ∀ t' fs, u = .str t' fs → fs.map ExpField.a = gs.map ExpField.a ∧ (fs.map ExpField.a).Nodup)
      (h : ∀ t' (fs : List ExpField), u = .str t' fs → ∀ i (h₁ : i < fs.length) (h₂ : i < gs.length), ROd fs[i].e gs[i].e) :
      ROd u (.str t gs)

/-- `ROd` for a pattern; `V x w`: the variable `x` may be guessed to be `w`. -/
inductive ROp (V : Id → Exp → Prop) : Exp → Exp → Prop
  | var (h : ∀ w, V x w → ROd u w) : ROp V u (.var x)
  | tup {es : List Exp} (h : ∀ us, u = .tup us → ∀ i (h₁ : i < us.length) (h₂ : i < es.length), ROp V us[i] es[i]) : ROp V u (.tup es)
  | inj (h : ∀ t' u' q', u = .inj t' m u' q' → ROp V u' e) : ROp V u (.inj t m e q)
  | data (hd : isData e = true) (h : ROd u (strip e)) : ROp V u e

theorem ROp.mono (h : ROp V u e) (hV : ∀ x w, V' x w → V x w) : ROp V' u e := by
  induction h with
  | var h => exact .var fun w hw => h w (hV _ _ hw)
  | tup _ ih => exact .tup ih
  | inj _ ih => exact .inj ih
  | data hd h => exact .data hd h

theorem ROp.tup_inv (h : ROp V (.tup us) (.tup es)) : ∀ i (h₁ : i < us.length) (h₂ : i < es.length), ROp V us[i] es[i] := by
  cases h with
  | tup h => exact h _ rfl
  | data hd h =>
    simp only [strip, stripL_eq] at h; simp only [isData, isDataL_iff] at hd
    cases h with
    | tup h => exact fun i h₁ h₂ => .data (hd _ (List.getElem_mem _)) (by have := h _ rfl i h₁ (by simpa using h₂); rwa [List.getElem_map] at this)

theorem ROp.inj_inv (h : ROp V (.inj t' m u q') (.inj t m e q)) : ROp V u e := by
  cases h with
  | inj h => exact h _ _ _ rfl
  | data hd h => simp only [strip] at h; cases h with | inj h => exact .data (by simpa [isData] using hd) (h _ _ _ rfl)

theorem ROp.data_inv (hd : isData e = true) (h : ROp V u e) : ROd u (strip e) := by
  induction h with
  | var => simp [isData] at hd
  | tup _ ih =>
    simp only [strip, stripL_eq]; simp only [isData, isDataL_iff] at hd
    exact .tup fun us hu i h₁ h₂ => by simpa using ih us hu i h₁ (by simpa using h₂) (hd _ (List.getElem_mem _))
  | inj _ ih => simp only [strip]; exact .inj fun t' u' q' hu => ih t' u' q' hu (by simpa [isData] using hd)
  | data _ h => exact h

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-- A step of a pattern changes annotations only. -/
theorem pat_step (hp : pat e = true) : ∀ {e'}, Holds Fresh Bi (.stepExp S e (some e')) →
    pat e' = true ∧ evars e' = evars e ∧ (∀ η, ist η e' = ist η e) ∧ ∀ V u, ROp V u e → ROp V u e' := by
  refine pat_ind (P := fun e => ∀ {e'}, Holds Fresh Bi (.stepExp S e (some e')) →
      pat e' = true ∧ evars e' = evars e ∧ (∀ η, ist η e' = ist η e) ∧ ∀ V u, ROp V u e → ROp V u e')
    ?_ ?_ ?_ ?_ _ e le_rfl hp
  · intro x e' h; cases h
  · intro es ih hp e' h
    cases h with
    | stepExp_TUP_ctx hn h =>
      have hm := List.mem_of_getElem? hn
      rw [patL_iff] at hp
      obtain ⟨h1, h2, h3, h4⟩ := ih _ hm (hp _ hm) h
      refine ⟨by simp only [pat, patL_iff]; exact all_set hp h1, ?_, fun η => by simp only [ist, istL_eq]; rw [map_set_eq (ist η) hn (h3 η)], ?_⟩
      · simp only [evars, evarsL_eq, List.flatMap_def]; rw [map_set_eq evars hn h2]
      · intro V u hr
        refine .tup fun us hu i h₁ h₂ => ?_
        subst hu
        have hr := hr.tup_inv i h₁ (by simpa using h₂)
        rw [List.getElem_set]
        split
        · rename_i he; subst he
          obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hn
          exact h4 _ _ (he ▸ hr)
        · exact hr
  · intro t m e q ih hp e' h
    have key : ∀ t' q' V u, ROp V u (.inj t m e q) → ROp V u (.inj t' m e q') := fun t' q' V u hr =>
      .inj fun t₁ u₁ q₁ hu => by subst hu; exact hr.inj_inv
    cases h with
    | stepExp_INJ => exact ⟨by simpa [pat] using hp, rfl, fun _ => rfl, key _ _⟩
    | stepExp_INJ_ctx1 => exact ⟨by simpa [pat] using hp, rfl, fun _ => rfl, key _ _⟩
    | stepExp_INJ_ctx2 h =>
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      exact ⟨by simpa [pat] using h1, by simpa [evars] using h2, fun η => by simp [ist, h3 η],
        fun V u hr => .inj fun t₁ u₁ q₁ hu => by subst hu; exact h4 _ _ hr.inj_inv⟩
    | stepExp_INJ_ctx3 => exact ⟨by simpa [pat] using hp, rfl, fun _ => rfl, key _ _⟩
  · intro e hd _ _ e' h
    obtain ⟨h1, h2⟩ := data_step h hd
    exact ⟨pat_data _ le_rfl h1, by rw [evars_data _ _ le_rfl h1, evars_data _ _ le_rfl hd],
      fun η => by rw [ist_data η _ _ le_rfl h1, ist_data η _ _ le_rfl hd, h2], fun V u hr => .data h1 (h2 ▸ hr.data_inv hd)⟩

/-- The environment before the substitution `s` of values. -/
def Ext (s : Subst) (η' η : Id → Exp) : Prop :=
  (∀ x a, (x, a) ∈ s.exp → η x = strip a) ∧ ∀ x, (∀ a, (x, a) ∉ s.exp) → η x = η' x

theorem pat_subst {s : Subst} (hs : ∀ x a, (x, a) ∈ s.exp → isData a = true) (hp : pat p = true) :
    ∀ {p'}, SubstR Fresh (.exp s p p') → pat p' = true ∧ (evars p').Sublist (evars p) ∧ (∀ η' η, Ext s η' η → ist η' p' = ist η p) ∧
      (∀ x ∈ evars p', ∀ a, (x, a) ∉ s.exp) ∧
      ∀ V V' u, (∀ x ∈ evars p, ∀ a, (x, a) ∈ s.exp → V x (strip a)) → (∀ x w, V' x w → V x w) → ROp V u p → ROp V' u p' := by
  refine pat_ind (P := fun p => ∀ {p'}, SubstR Fresh (.exp s p p') → pat p' = true ∧ (evars p').Sublist (evars p) ∧
      (∀ η' η, Ext s η' η → ist η' p' = ist η p) ∧ (∀ x ∈ evars p', ∀ a, (x, a) ∉ s.exp) ∧
      ∀ V V' u, (∀ x ∈ evars p, ∀ a, (x, a) ∈ s.exp → V x (strip a)) → (∀ x w, V' x w → V x w) → ROp V u p → ROp V' u p')
    ?_ ?_ ?_ ?_ _ p le_rfl hp
  · intro x p' h
    cases h with
    | exp_VAR_subst h _ =>
      have := hs _ _ h
      refine ⟨pat_data _ le_rfl this, by rw [evars_data _ _ le_rfl this]; simp,
        fun η' η he => by rw [ist_data η' _ _ le_rfl this]; exact (he.1 _ _ h).symm, by rw [evars_data _ _ le_rfl this]; simp, ?_⟩
      intro V V' u hV _ hr
      cases hr with
      | var hr => exact .data this (hr _ (hV x (by simp [evars]) _ h))
      | data hd => simp [isData] at hd
    | exp_VAR h =>
      refine ⟨rfl, .refl _, fun η' η he => (he.2 _ h).symm, ?_, fun V V' u _ hV hr => hr.mono hV⟩
      intro y hy; simp [evars] at hy; subst hy; exact h
  · intro es ih hp p' h
    cases h with
    | exp_TUP hl h =>
      rw [patL_iff] at hp
      have key := fun i h₁ h₂ => ih _ (List.getElem_mem h₁) (hp _ (List.getElem_mem h₁)) (h i h₁ h₂)
      refine ⟨?_, ?_, fun η' η he => ?_, ?_, ?_⟩
      · simp only [pat, patL_iff]
        intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        exact (key i (hl ▸ hi) hi).1
      · simp only [evars, evarsL_eq]; exact flatMap_sublist hl fun i h₁ h₂ => (key i h₁ h₂).2.1
      · simp only [ist, istL_eq]; congr 1
        exact List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by
          simpa using (key i (by simpa using h₂) (by simpa using h₁)).2.2.1 η' η he
      · intro x hx; simp only [evars, evarsL_eq, List.mem_flatMap] at hx
        obtain ⟨e, he, hx⟩ := hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        exact (key i (hl ▸ hi) hi).2.2.2.1 x hx
      · intro V V' u hV hV' hr
        refine .tup fun us hu i h₁ h₂ => ?_
        subst hu
        refine (key i (hl ▸ h₂) h₂).2.2.2.2 V V' _ (fun x hx => hV x ?_) hV' (hr.tup_inv i h₁ (hl ▸ h₂))
        simp only [evars, evarsL_eq, List.mem_flatMap]; exact ⟨_, List.getElem_mem _, hx⟩
  · intro t m e q ih hp p' h
    cases h with
    | exp_INJ _ h =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨by simpa [pat] using h1, by simpa [evars] using h2, fun η' η he => by simp [ist, h3 η' η he], by simpa [evars] using h4,
        fun V V' u hV hV' hr => .inj fun t₁ u₁ q₁ hu => by subst hu; exact h5 V V' _ (by simpa [evars] using hV) hV' hr.inj_inv⟩
  · intro e hd _ _ p' h
    obtain ⟨h1, h2⟩ := data_subst h hd
    exact ⟨pat_data _ le_rfl h1, by rw [evars_data _ _ le_rfl h1]; simp, fun η' η _ => by rw [ist_data η' _ _ le_rfl h1, ist_data η _ _ le_rfl hd, h2],
      by rw [evars_data _ _ le_rfl h1]; simp, fun V V' u _ _ hr => .data h1 (h2 ▸ hr.data_inv hd)⟩

end

end RuleTr
