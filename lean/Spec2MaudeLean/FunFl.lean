import Spec2MaudeLean.IlDen

/-!
# Expressions without iterations and calls (step H7 of `PLAN.md`)

`flat e`: no iteration, call, `MATCH` or coercion inside `e`. Reduction and the substitution of values keep
`flat`, and for a flat `e` the names `L` in `Den` do not matter (they only guard the binders of
iterations). Coercions are left out because `stepExp_SUB_STR` may create expressions that do not
occur in its input (it has no premise `|atom*| = |e*|`). So matching may replace the variables of a clause one at a time.
-/

namespace RelEv

open Formal DefIL

set_option autoImplicit true
set_option relaxedAutoImplicit true

mutual
def flat : Exp → Bool
  | .num _ | .var _ | .bool _ | .text _ | .opt none => true
  | .un _ e | .inj _ _ e _ | .opt (some e) | .lift e | .sel e _ | .len e | .cvt e _ _ => flat e
  | .bin _ a b | .cmp _ a b | .mem a b | .cat a b => flat a && flat b
  | .tup es | .list es => flatL es
  | .str _ fs => flatF fs
  | .acc e p => flat e && flatP p
  | .upd a p b | .ext a p b => flat a && flatP p && flat b
  | .iter .. | .call .. | .match_ .. | .sub .. => false
def flatL : List Exp → Bool
  | [] => true
  | e :: es => flat e && flatL es
def flatF : List ExpField → Bool
  | [] => true
  | .mk _ e _ :: fs => flat e && flatF fs
def flatP : Path → Bool
  | .root => true
  | .the p | .dot p _ | .proj p _ => flatP p
  | .idx p e => flatP p && flat e
  | .slice p a b => flatP p && flat a && flat b
end

theorem flatL_iff : ∀ {es : List Exp}, flatL es = true ↔ ∀ e ∈ es, flat e = true
  | [] => by simp [flatL]
  | e :: es => by simp [flatL, flatL_iff]

theorem flatF_iff : ∀ {fs : List ExpField}, flatF fs = true ↔ ∀ f ∈ fs, flat f.e = true
  | [] => by simp [flatF]
  | .mk a e q :: es => by simp [flatF, flatF_iff, ExpField.e]

theorem flat_data : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → isData e = true → flat e = true := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e h hd
    cases e with
    | tup es | list es =>
      simp only [isData, isDataL_iff] at hd; simp only [flat, flatL_iff]
      intro e he; have := List.sizeOf_lt_of_mem he; simp at h; exact ih e (by omega) (hd e he)
    | inj t m e q => simp at h; simp only [flat]; exact ih e (by omega) (by simpa [isData] using hd)
    | opt o => cases o with
      | none => rfl
      | some e => simp at h; simp only [flat]; exact ih e (by omega) (by simpa [isData] using hd)
    | str t fs =>
      simp only [isData, isDataF_iff] at hd; simp only [flat, flatF_iff]
      intro f hf; have := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at h; exact ih _ (by omega) (hd f hf)
    | num | bool | text => rfl
    | _ => simp [isData] at hd

theorem flat_of_data (h : isData e = true) : flat e = true := flat_data _ e le_rfl h
theorem flat_of_val (h : IsVal e) : flat e = true := flat_of_data (isVal_data h)

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

def FlatJ : J → Prop
  | .stepExp _ e (some e') => flat e = true → flat e' = true
  | .stepPath _ p (some p') => flatP p = true → flatP p' = true
  | .stepExpfield _ f (some f') => flat f.e = true → flat f'.e = true
  | _ => True

theorem flatF_fields : ∀ {as : List Atom} {es : List Exp}, as.length = es.length →
    (flatF (fieldsT as es) = true ↔ flatL es = true) := by
  intro as es h
  simp only [flatF_iff, flatL_iff]
  constructor
  · intro h' e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact h' (.mk (as[i]'(by omega)) es[i] (some trueqpr)) (by
      refine List.mem_iff_getElem.mpr ⟨i, by simp [fieldsT]; omega, by simp [fieldsT]⟩)
  · intro h' f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    simp [fieldsT] at hi ⊢
    exact h' _ (List.getElem_mem _)

theorem all_vals {vs : List Exp} (h : AllL IsVal vs) {v : Exp} (hm : v ∈ vs) : flat v = true := flat_of_val (h v hm)

set_option maxHeartbeats 4000000 in
theorem flat_stepJ {j : J} (h : Holds Fresh Bi j) : FlatJ j := by
  induction h
  all_goals first
    | trivial
    | (simp only [FlatJ]; done)
    | (rename_i ih; simp only [FlatJ, flat, flatP, flatL, flatF, Bool.and_eq_true, ExpField.e] at ih ⊢; tauto)
    | (simp only [FlatJ, flat, flatP, flatL, flatF, Bool.and_eq_true, ExpField.e]; tauto)
    | skip
  case stepExp_SEL_tup hv _ h => exact fun _ => flat_of_val (hv _ (List.mem_of_getElem? h))
  case stepExp_CAT_list =>
    simp only [FlatJ, flat, flatL_iff, Bool.and_eq_true, List.mem_append]
    rintro ⟨h1, h2⟩ e (h | h); exacts [h1 e h, h2 e h]
  case stepExp_CAT_str hl₁ hl₂ =>
    simp only [FlatJ, flat, Bool.and_eq_true]
    rw [flatF_fields hl₁, flatF_fields hl₂, flatF_fields (by simp [← hl₁, ← hl₂])]
    simp only [flatL_iff]
    rintro ⟨h1, h2⟩ e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.getElem_zipWith, flat, Bool.and_eq_true]
    exact ⟨h1 _ (List.getElem_mem _), h2 _ (List.getElem_mem _)⟩
  case stepExp_STR =>
    simp only [FlatJ, flat, flatF_iff]
    intro h f hf
    obtain ⟨ef, hef, b, rfl⟩ := mem_zipWith_left hf
    exact h ef hef
  case stepExp_ACC_IDX_inb hv _ _ h _ => exact fun _ => flat_of_val (hv _ (List.mem_of_getElem? h))
  case stepExp_ACC_SLICE_inb hv _ _ =>
    simp only [FlatJ, flat, flatL_iff]
    exact fun _ e he => flat_of_val (hv e (List.mem_of_mem_drop (List.mem_of_mem_take he)))
  case stepExp_ACC_DOT hv _ hn _ _ => exact fun _ => flat_of_val (hv _ (List.mem_of_getElem? hn))
  case stepExp_UPD_IDX_inb hv _ _ =>
    simp only [FlatJ, flat, flatP, flatL_iff, Bool.and_eq_true]
    rintro ⟨⟨h1, h2, -⟩, h3⟩
    refine ⟨⟨h1, h2⟩, fun e he => ?_⟩
    rcases List.mem_or_eq_of_mem_set he with he | rfl
    exacts [flat_of_val (hv e he), h3]
  case stepExp_UPD_SLICE_inb hv _ _ =>
    simp only [FlatJ, flat, flatP, flatL_iff, Bool.and_eq_true, List.mem_append]
    rintro ⟨⟨h1, ⟨h2, -⟩, -⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro e ((he | he) | he)
    exacts [flat_of_val (hv e (List.mem_of_mem_take he)), h3 e he, flat_of_val (hv e (List.mem_of_mem_drop he))]
  case stepExp_UPD_DOT hv _ _ _ _ =>
    simp only [FlatJ, flat, flatP, flatF_iff, Bool.and_eq_true]
    rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, fun f hf => ?_⟩
    rcases List.mem_or_eq_of_mem_set hf with hf | rfl
    exacts [flat_of_val (hv f hf), h3]
  case stepExp_LIST_ctx hn _ ih | stepExp_TUP_ctx hn _ ih =>
    simp only [FlatJ, flat, flatL_iff] at ih ⊢
    intro h e he
    rcases List.mem_or_eq_of_mem_set he with he | rfl
    exacts [h e he, ih (h _ (List.mem_of_getElem? hn))]
  case stepExp_STR_ctx2 hn _ ih =>
    simp only [FlatJ, flat, flatF_iff] at ih ⊢
    intro h e he
    rcases List.mem_or_eq_of_mem_set he with he | rfl
    exacts [h e he, ih (h _ (List.mem_of_getElem? hn))]

theorem flat_step (h : Holds Fresh Bi (.stepExp S e (some e'))) (hf : flat e = true) : flat e' = true := flat_stepJ h hf

/-! ## Substitution of values -/

def FlatS : SJ → Prop
  | .exp s e e' => (∀ x a, (x, a) ∈ s.exp → isData a = true) → flat e = true → flat e' = true
  | .path s p p' => (∀ x a, (x, a) ∈ s.exp → isData a = true) → flatP p = true → flatP p' = true
  | .expfield s f f' => (∀ x a, (x, a) ∈ s.exp → isData a = true) → flat f.e = true → flat f'.e = true
  | _ => True

theorem flatL_all2 {es es' : List Exp} (hl : es.length = es'.length)
    (h : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), flat es[i] = true → flat es'[i] = true) (hf : flatL es = true) : flatL es' = true := by
  rw [flatL_iff] at hf ⊢
  intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact h i (hl ▸ hi) hi (hf _ (List.getElem_mem _))

set_option maxHeartbeats 1000000 in
theorem flat_substS {j : SJ} (h : SubstR Fresh j) : FlatS j := by
  induction h
  case exp_VAR_subst h _ => exact fun hs _ => flat_of_data (hs _ _ h)
  case exp_TUP hl _ ih | exp_LIST hl _ ih =>
    intro hs hf; simp only [flat] at hf ⊢
    exact flatL_all2 hl (fun i h₁ h₂ => ih i h₁ h₂ hs) hf
  case exp_STR hl _ _ ih =>
    intro hs hf; simp only [flat, flatF_iff] at hf ⊢
    intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ih i (hl ▸ hi) hi hs (hf _ (List.getElem_mem _))
  case exp_OPT eo eo' ho _ ih =>
    intro hs hf
    cases eo <;> cases eo' <;> simp at ho <;> simp only [flat] at hf ⊢
    exact ih _ _ rfl rfl hs hf
  all_goals first
    | trivial
    | (simp only [FlatS]; done)
    | (simp only [FlatS, flat, flatP, flatL, flatF, Bool.and_eq_true, ExpField.e] at *; tauto)

theorem flat_subst {s : Subst} (h : SubstR Fresh (.exp s e e')) (hs : ∀ x a, (x, a) ∈ s.exp → isData a = true) (hf : flat e = true) :
    flat e' = true := flat_substS h hs hf

theorem known_flat {L L' : List Id} (h : flat e = true) : known L e = known L' e := by
  cases e with
  | iter => simp [flat] at h
  | acc e p => cases p <;> rfl
  | _ => rfl

theorem flat_parts : ∀ {p : Path}, flatP p = true → (∀ q ∈ prefs p, flatP q = true) ∧ ∀ i ∈ idxs p, flat i = true
  | .root, _ => by simp [prefs, idxs]
  | .the p, h | .dot p _, h | .proj p _, h => by
    have h' : flatP p = true := by simpa [flatP] using h
    obtain ⟨h1, h2⟩ := flat_parts h'
    exact ⟨by simpa [prefs] using ⟨h', h1⟩, by simpa [idxs] using h2⟩
  | .idx p i, h => by
    simp only [flatP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := flat_parts h.1
    exact ⟨by simpa [prefs] using ⟨h.1, h1⟩, by simpa [idxs] using ⟨h.2, h2⟩⟩
  | .slice p a b, h => by
    simp only [flatP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := flat_parts h.1.1
    exact ⟨by simpa [prefs] using ⟨h.1.1, h1⟩, by simpa [idxs] using ⟨h.1.2, h.2, h2⟩⟩

/-- The names `L` do not matter. -/
theorem den_flat {L L' : List Id} (h : Den Fresh Bi S L ρ e w) : flat e = true → Den Fresh Bi S L' ρ e w := by
  induction h with
  | other hk => intro hf; exact .other (by rw [known_flat (L' := L) hf]; exact hk)
  | num => intro; exact .num
  | bool => intro; exact .bool
  | text => intro; exact .text
  | var h => intro; exact .var h
  | tup hl _ ih => intro hf; simp only [flat, flatL_iff] at hf; exact .tup hl fun i h₁ h₂ => ih i h₁ h₂ (hf _ (List.getElem_mem _))
  | list hl _ ih => intro hf; simp only [flat, flatL_iff] at hf; exact .list hl fun i h₁ h₂ => ih i h₁ h₂ (hf _ (List.getElem_mem _))
  | none => intro; exact .none
  | some _ ih => intro hf; exact .some (ih (by simpa [flat] using hf))
  | inj _ ih => intro hf; exact .inj (ih (by simpa [flat] using hf))
  | str hl _ ih => intro hf; simp only [flat, flatF_iff] at hf; exact .str hl fun i h₁ h₂ => ih i h₁ h₂ (hf _ (List.getElem_mem _))
  | quest0 | quest1 | star | sup | sub => intro hf; simp [flat] at hf
  | cat _ _ h i1 i2 => intro hf; simp only [flat, Bool.and_eq_true] at hf; exact .cat (i1 hf.1) (i2 hf.2) h
  | eq _ _ h i1 i2 => intro hf; simp only [flat, Bool.and_eq_true] at hf; exact .eq (i1 hf.1) (i2 hf.2) h
  | ne _ _ h i1 i2 => intro hf; simp only [flat, Bool.and_eq_true] at hf; exact .ne (i1 hf.1) (i2 hf.2) h
  | cmpNum _ _ h i1 i2 => intro hf; simp only [flat, Bool.and_eq_true] at hf; exact .cmpNum (i1 hf.1) (i2 hf.2) h
  | binNum _ _ h i1 i2 => intro hf; simp only [flat, Bool.and_eq_true] at hf; exact .binNum (i1 hf.1) (i2 hf.2) h
  | binBool _ _ i1 i2 => intro hf; simp only [flat, Bool.and_eq_true] at hf; exact .binBool (i1 hf.1) (i2 hf.2)
  | len _ ih => intro hf; exact .len (ih (by simpa [flat] using hf))
  | sel _ hn ih => intro hf; exact .sel (ih (by simpa [flat] using hf)) hn
  | root _ ih => intro hf; exact .root (ih (by simpa [flat, flatP] using hf))
  | the _ ih => intro hf; exact .the (ih (by simpa [flat, flatP] using hf))
  | idx _ _ hn i1 i2 =>
    intro hf; simp only [flat, flatP, Bool.and_eq_true] at hf i1
    exact .idx (i1 ⟨hf.1, hf.2.1⟩) (i2 hf.2.2) hn
  | dot _ hn ha ih => intro hf; exact .dot (ih (by simpa [flat, flatP] using hf)) hn ha
  | proj _ ih => intro hf; exact .proj (ih (by simpa [flat, flatP] using hf))
  | upd hp _ hl hl' _ _ hr ih₂ ih ihi =>
    intro hf
    simp only [flat, Bool.and_eq_true] at hf
    obtain ⟨h1, h2⟩ := flat_parts hf.1.2
    exact .upd hp (ih₂ hf.2) hl hl' (fun i a b => ih i a b (by simp only [flat, Bool.and_eq_true]; exact ⟨hf.1.1, h1 _ (List.getElem_mem _)⟩))
      (fun i a b => ihi i a b (h2 _ (List.getElem_mem _))) hr
  | ext hp _ ih =>
    intro hf
    simp only [flat, Bool.and_eq_true] at hf ih
    exact .ext hp (ih ⟨hf.1, ⟨hf.1.1, hf.1.2⟩, hf.2⟩)
end

end RelEv
