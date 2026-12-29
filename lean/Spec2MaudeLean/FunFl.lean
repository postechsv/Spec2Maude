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
  | .call _ as => flatA as
  | .iter .. | .match_ .. | .sub .. => false
def flatA : List Arg → Bool
  | [] => true
  | .exp e :: as => flat e && flatA as
  | _ :: _ => false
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

theorem flatA_iff : ∀ {as : List Arg}, flatA as = true ↔ ∃ es : List Exp, as = es.map .exp ∧ ∀ e ∈ es, flat e = true
  | [] => by simp [flatA]
  | .exp e :: as => by
    simp only [flatA, Bool.and_eq_true, flatA_iff]
    constructor
    · rintro ⟨h, es, rfl, h'⟩; exact ⟨e :: es, rfl, by simpa using ⟨h, h'⟩⟩
    · rintro ⟨es, h, h'⟩
      cases es with
      | nil => cases h
      | cons e' es => simp only [List.map_cons, List.cons.injEq, Arg.exp.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨h' _ (.head _), es, rfl, fun e he => h' e (.tail _ he)⟩
  | .typ _ :: _ | .fun_ _ :: _ | .gram _ :: _ => by
    simp only [flatA, Bool.false_eq_true, false_iff]
    rintro ⟨es, h, -⟩; cases es <;> simp at h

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

/-! ## Substitution of values -/

def FlatS : SJ → Prop
  | .exp s e e' => (∀ x a, (x, a) ∈ s.exp → isData a = true) → flat e = true → flat e' = true
  | .path s p p' => (∀ x a, (x, a) ∈ s.exp → isData a = true) → flatP p = true → flatP p' = true
  | .expfield s f f' => (∀ x a, (x, a) ∈ s.exp → isData a = true) → flat f.e = true → flat f'.e = true
  | .arg s (.exp e) a => (∀ x a, (x, a) ∈ s.exp → isData a = true) → flat e = true → ∃ e', a = .exp e' ∧ flat e' = true
  | _ => True

/-- The arguments of a call after a substitution. -/
theorem args_subst0 {s : Subst} {es : List Exp} {as' : List Arg} (hl : (es.map Arg.exp).length = as'.length) (h₂ : All2 (fun a b => SubstR Fresh (.arg s a b)) (es.map .exp) as')
    (ih : ∀ i (h₁ : i < (es.map Arg.exp).length) (h₂ : i < as'.length), FlatS (.arg s (es.map Arg.exp)[i] as'[i])) :
    ∃ es' : List Exp, as' = es'.map .exp ∧ ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), (∀ x a, (x, a) ∈ s.exp → isData a = true) → flat es[i] = true → flat es'[i] = true := by
  have hx : ∀ i (h : i < as'.length), ∃ e, as'[i] = .exp e ∧ ((∀ x a, (x, a) ∈ s.exp → isData a = true) → flat (es[i]'(by simp only [List.length_map] at hl; omega)) = true → flat e = true) := by
    intro i h
    have h4 := h₂ i (by rw [hl]; exact h) h
    have h5 := ih i (by rw [hl]; exact h) h
    simp only [List.getElem_map] at h4 h5
    generalize as'[i] = a at *
    cases h4 with | arg_EXP h => exact ⟨_, rfl, fun hs hf => by obtain ⟨e', h6, h7⟩ := h5 hs hf; cases h6; exact h7⟩
  choose f hf1 hf2 using hx
  refine ⟨List.ofFn fun i : Fin as'.length => f i.1 i.2, List.ext_getElem (by simp) fun i a b => by simp [hf1 i a], fun i a b => ?_⟩
  simp at b; simpa using hf2 i b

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
  case exp_CALL h₁ hl h₂ ih =>
    intro hs hf; simp only [flat] at hf ⊢
    obtain ⟨es, rfl, h⟩ := flatA_iff.mp hf
    obtain ⟨es', rfl, h3⟩ := args_subst0 hl h₂ fun i a b => ih i a b
    exact flatA_iff.mpr ⟨es', rfl, fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      simp only [List.length_map] at hl
      exact h3 i (by omega) hi hs (h _ (List.getElem_mem _))⟩
  case arg_EXP ih => exact fun hs hf => ⟨_, rfl, ih hs hf⟩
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
theorem den_flat {L L' : List Id} (h : Den Fresh Bi S L ρ e w) (_ : flat e = true) : Den Fresh Bi S L' ρ e w := h.anyL L'
end

end RelEv
