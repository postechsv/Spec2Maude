import Spec2MaudeLean.FunSd
import Spec2MaudeLean.RuleIe

/-!
# A matching call evaluates to the body (step H7 of `PLAN.md`)

`call_complete`: the arguments `vs` have the shapes of the patterns with the values `η`; then the
call evaluates to a value of the body. The derivation guesses `η` (`MATCH-guess`), reduces the patterns
and the body, removes the equal pairs from the last one on (`MATCH-match`), and ends with `MATCH-true`.

Every `MATCH-match` substitutes the empty substitution into the body, which contains the values `η` with
their annotations. `Cl`: this does not change a value. It holds if the annotations are type names
(`state`, `val_(I32)`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp}

/-- The empty substitution keeps `a`. -/
def Cl (Fresh : Id → Prop) (a : Exp) : Prop := SubstR Fresh (.exp {} a a)

theorem path_cl : ∀ {p : Path} {is : List Exp}, is.length = (idxs p).length →
    (∀ i (a : i < (idxs p).length) (b : i < is.length), Cl Fresh is[i]) → SubstR Fresh (.path {} (reIdx p is) (reIdx p is))
  | .root, _, _, _ => .path_ROOT
  | .idx p _, i :: is, hl, h => .path_IDX (path_cl (p := p) (by simpa [idxs] using hl) fun j a b => h (j + 1) (by simpa [idxs] using a) (by simpa using b))
      (h 0 (by simp [idxs]) (by simp))
  | .slice p _ _, i :: j :: is, hl, h =>
    .path_SLICE (path_cl (p := p) (by simpa [idxs] using hl) fun j a b => h (j + 2) (by simpa [idxs] using a) (by simpa using b))
      (h 0 (by simp [idxs]) (by simp)) (h 1 (by simp [idxs]) (by simp))
  | .dot p _, is, hl, h => .path_DOT (path_cl (p := p) hl h)
  | .the p, is, hl, h => .path_THE (path_cl (p := p) hl h)
  | .proj p _, is, hl, h => .path_PROJ (path_cl (p := p) hl h)
  | .idx .., [], h, _ | .slice .., [], h, _ | .slice .., [_], h, _ => by simp [idxs] at h

theorem ins_cl (h : Ins L [] (VOf L η) e e') (hf : flat e = true) (hη : ∀ y ∈ L, Cl Fresh (η y)) : Cl Fresh e' := by
  induction h with
  | var h => obtain ⟨h, rfl⟩ := h; exact hη _ h
  | num => exact .exp_num
  | bool => exact .exp_BOOL
  | none => exact .exp_OPT rfl (fun a b h => by cases h)
  | call hl _ ih =>
    simp only [flat] at hf; obtain ⟨es, he, hf⟩ := flatA_iff.mp hf
    obtain rfl := List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) he
    refine .exp_CALL (.inr ⟨by simp, rfl⟩) rfl (all2_refl fun a ha => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact .arg_EXP (ih i (by omega) hi (hf _ (List.getElem_mem _)))
  | some _ ih => exact .exp_OPT rfl (fun a b h h' => by cases h; cases h'; exact ih (by simpa [flat] using hf))
  | cvt _ ih => exact .exp_CVT (ih (by simpa [flat] using hf))
  | un _ ih => exact .exp_UN (ih (by simpa [flat] using hf))
  | @str _ fs fs' hl ha _ ih =>
    simp only [flat, flatF_iff] at hf
    refine .exp_STR (subst_var_nil _) rfl (all2_refl fun f hm => ?_)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have h1 := ih i (by omega) hi (hf _ (List.getElem_mem _))
    have h2 := (ha i (by omega) hi).2.2
    generalize fs'[i] = g at h1 h2
    obtain ⟨a, e, q⟩ := g
    simp only [ExpField.qp] at h2; subst h2
    exact .expfield h1 rfl (fun a b h => by cases h)
  | tup hl _ ih =>
    simp only [flat, flatL_iff] at hf
    exact .exp_TUP rfl (all2_refl fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact ih i (by omega) hi (hf _ (List.getElem_mem _)))
  | list hl _ ih =>
    simp only [flat, flatL_iff] at hf
    exact .exp_LIST rfl (all2_refl fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact ih i (by omega) hi (hf _ (List.getElem_mem _)))
  | inj _ ih => exact .exp_INJ (subst_var_nil _) (ih (by simpa [flat] using hf)) rfl (fun a b h => by cases h)
  | sub | iter => simp [flat] at hf
  | cat _ _ ih₁ ih₂ => simp [flat] at hf; exact .exp_CAT (ih₁ hf.1) (ih₂ hf.2)
  | proj _ ih => exact .exp_ACC (ih (by simpa [flat, flatP] using hf)) (.path_PROJ .path_ROOT)
  | dot _ ih => exact .exp_ACC (ih (by simpa [flat, flatP] using hf)) (.path_DOT .path_ROOT)
  | idx _ _ ih₁ ih₂ => simp [flat, flatP] at hf; exact .exp_ACC (ih₁ hf.1) (.path_IDX .path_ROOT (ih₂ hf.2))
  | sel _ ih => exact .exp_SEL (ih (by simpa [flat] using hf))
  | len _ ih => exact .exp_LEN (ih (by simpa [flat] using hf))
  | cmp _ _ ih₁ ih₂ => simp [flat] at hf; exact .exp_CMP (ih₁ hf.1) (ih₂ hf.2)
  | bin _ _ ih₁ ih₂ => simp [flat] at hf; exact .exp_BIN (ih₁ hf.1) (ih₂ hf.2)
  | upd _ _ hl _ ih₁ ih₂ ih =>
    simp only [flat, Bool.and_eq_true] at hf
    exact .exp_UPD (ih₁ hf.1.1) (path_cl hl fun i a b => ih i a b ((flat_parts hf.1.2).2 _ (List.getElem_mem _))) (ih₂ hf.2)

/-- One substitution of the values `η` for all quantified variables. -/
def vals (qv : List (Id × Typ)) (η : Id → Exp) : Subst := { exp := qv.map fun q => (q.1, η q.1) }

theorem vals_mem {qv : List (Id × Typ)} : (x, a) ∈ (vals qv η).exp ↔ x ∈ qv.map (·.1) ∧ a = η x := by
  simp only [vals, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨q, h, rfl, rfl⟩; exact ⟨⟨q, h, rfl⟩, rfl⟩
  · rintro ⟨⟨q, h, rfl⟩, rfl⟩; exact ⟨q, h, rfl, rfl⟩

theorem vals_ins {qv : List (Id × Typ)} (hv : ∀ y ∈ qv.map (·.1), IsVal (η y)) (he : insB (qv.map (·.1)) e = true)
    (h : SubstR Fresh (.exp (vals qv η) e e')) : Ins (qv.map (·.1)) [] (VOf (qv.map (·.1)) η) e e' := by
  refine ins_step (ins_refl he) h ⟨rfl, rfl, fun x a h => ?_, fun x a h => (vals_mem.mp h).1, by simp⟩ ?_
  · obtain ⟨h1, rfl⟩ := vals_mem.mp h; exact core_of_data (isVal_data (hv _ h1))
  · rintro y _ a ⟨hy, rfl⟩ h
    cases h with
    | exp_VAR_subst h _ => exact vals_mem.mp h
    | exp_VAR h => exact absurd (vals_mem.mpr ⟨hy, rfl⟩) (h _)

/-- The value `u` is allowed for a variable of type `t`. -/
def VarOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (t : Typ) (u : Exp) : Prop :=
  IsVal u ∧ Holds Fresh Bi (.okExp (storeenv S) u t) ∧ ValOf S t u ∧ Cl Fresh u

theorem vals_ok {qv : List (Id × Typ)} (hn : (qv.map (·.1)).Nodup) (ht : ∀ q ∈ qv, TyOk S q.2) (hη : ∀ q ∈ qv, VarOk Fresh Bi S q.2 (η q.1)) :
    Holds Fresh Bi (.okSubst (storeenv S) (vals qv η) (qps qv)) := by
  have hm : ∀ i (h : i < qv.length), (qps qv)[i]'(by simpa [qps] using h) = .exp qv[i].1 qv[i].2 := by intro i h; simp [qps]
  refine .okSubst (as' := qv.map fun q => .exp (η q.1)) (ps' := qps qv)
    (ss := qv.map fun q => { exp := [(q.1, η q.1)] }) (by simp [qps]) rfl (by simp [qps]) ?_ ?_ ?_
  · intro i a b
    simp only [List.length_map] at b
    rw [hm i b]; simp only [List.getElem_map]
    have h : (qv[i].1, η qv[i].1) ∈ (vals qv η).exp := vals_mem.mpr ⟨List.mem_map_of_mem (List.getElem_mem _), rfl⟩
    exact .arg_EXP (.exp_VAR_subst h (.nodup (by simpa [vals, Function.comp_def] using hn) h))
  · intro i a b
    have b' : i < qv.length := by simpa [qps] using b
    rw [hm i b']
    exact .param_EXP (tyOk_subst (ht _ (List.getElem_mem _)) rfl)
  · intro i a b c
    simp only [List.length_map] at a
    rw [hm i a]; simp only [List.getElem_map]
    exact .okArg_EXP (hη _ (List.getElem_mem _)).2.1

/-- Reducing the patterns of the first clause. -/
theorem clause_red {as : List Arg} {epr : ExpPrems} {cls : List Clause} : ∀ {ps rs : List Exp}, ps.length = rs.length →
    All2 (fun p r => Holds Fresh Bi (.reduceExp S p (some r))) ps rs → ∀ pre : List Exp,
    Holds Fresh Bi (.reduceExp S (.match_ as (.mk [] ((pre ++ ps).map .exp) epr :: cls)) (some (.match_ as (.mk [] ((pre ++ rs).map .exp) epr :: cls))))
  | [], [], _, _, _ => .reduceExp_refl
  | p :: ps, r :: rs, hl, h, pre => by
    have h0 : Holds Fresh Bi (.reduceExp S p (some r)) := h 0 (by simp) (by simp)
    refine reduce_trans (reduce_lift (fun e => .match_ as (.mk [] ((pre ++ e :: ps).map .exp) epr :: cls)) (fun {e e'} he => ?_) h0) ?_
    · have := Holds.stepExp_MATCH_ctx2 (Fresh := Fresh) (Bi := Bi) (S := S) (as := as) (cls := .mk [] ((pre ++ e :: ps).map .exp) epr :: cls) (n := 0) rfl
        (.stepClause_CLAUSE_ctx2 (qs := []) (n := pre.length) (by simp) (.stepArg_EXP_ctx he))
      simpa [List.map_set] using this
    · have := clause_red (as := as) (epr := epr) (cls := cls) (by simpa using hl) (fun i a b => h (i + 1) (by simpa using a) (by simpa using b)) (pre ++ [r])
      simpa using this

theorem reduce_argE {r : Exp} (h : Holds Fresh Bi (.reduceExp S e (some r))) : Holds Fresh Bi (.reduceArg S (.exp e) (some (.exp r))) := by
  generalize hj : J.reduceExp S e (some r) = j at h
  induction h generalizing e with
  | reduceExp_refl => cases hj; exact .reduceArg_refl
  | reduceExp_step h _ _ ih => cases hj; exact .reduceArg_step (.stepArg_EXP_ctx h) (ih rfl)
  | _ => cases hj

theorem call_complete {qv : List (Id × Typ)} {ps₀ : List Param} {t₀ : Typ} {ps vs : List Exp} {b w : Exp} {K : ℕ}
    (hx : lookupFun S x = some ⟨ps₀, t₀, [.mk (qps qv) (ps.map .exp) (.mk b [])]⟩)
    (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (hK : ∀ e ∈ b :: ps, szE K e < K)
    (ht : ∀ q ∈ qv, TyOk S q.2) (hn : (qv.map (·.1)).Nodup) (hi : ∀ e ∈ b :: ps, insB (qv.map (·.1)) e = true) (hf : flat b = true)
    (hη : ∀ q ∈ qv, VarOk Fresh Bi S q.2 (η q.1)) (hv : ∀ v ∈ vs, IsVal v) (hl : vs.length = ps.length)
    (hp : ∀ i (h₁ : i < vs.length) (h₂ : i < ps.length), ∀ p', Ins (qv.map (·.1)) [] (VOf (qv.map (·.1)) η) ps[i] p' →
      ∃ r, Red Fresh Bi S p' r ∧ strip r = strip vs[i])
    (hb : ∀ b', Ins (qv.map (·.1)) [] (VOf (qv.map (·.1)) η) b b' → ∃ r, Red Fresh Bi S b' r ∧ strip r = w) :
    ∃ v', CallEval Fresh Bi S x (vs.map .exp) v' ∧ strip v' = w := by
  have hηv : ∀ y ∈ qv.map (·.1), IsVal (η y) := by
    intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact (hη q hq).1
  have hηc : ∀ y ∈ qv.map (·.1), Cl Fresh (η y) := by
    intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact (hη q hq).2.2.2
  by_cases hq0 : qv = []
  · subst hq0
    have hr : ∀ e ∈ b :: ps, Ins [] [] (VOf [] η) e e := fun e he => by
      have h := ins_refl (hi e he)
      have hV : (fun (y : Id) (a : Exp) => y ∈ ([] : List Id) ∧ a = .var y) = VOf [] η := by funext y a; simp [VOf]
      exact hV ▸ h
    obtain ⟨r, hr₁, hrw⟩ := hb b (hr b (by simp))
    obtain ⟨rs, hlr, hrs⟩ := Encode.choose_list (n := ps.length) (P := fun i r => ∀ (h : i < vs.length) (h' : i < ps.length),
        Red Fresh Bi S ps[i] r ∧ strip r = strip vs[i]) fun i hi' => by
      obtain ⟨r, hr', hs⟩ := hp i (by omega) (by omega) _ (hr _ (by simp))
      exact ⟨r, fun _ _ => ⟨hr', hs⟩⟩
    have hrv : ∀ q ∈ rs, IsVal q := by
      intro q hq; obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hq; exact (hrs i h (by omega) (by omega)).1.1
    refine ⟨r, ⟨.reduceExp_step (.stepExp_CALL_apply hx fun e he => by obtain ⟨v, hv', h⟩ := List.mem_map.mp he; cases h; exact hv _ hv') (reduce_trans (clause_red (by omega) (fun i a c => (hrs i c (by omega) (by omega)).1.2) [])
      (reduce_trans (match_eq_all (ins_cl (hr b (by simp)) hf hηc) _ vs rs [] rfl (by omega) (fun i h₁ h₂ => ?_) hv hrv) hr₁.2)), hr₁.1⟩, hrw⟩
    exact strip_sameVal (hv _ (List.getElem_mem _)) (hrv _ (List.getElem_mem _)) (hrs i h₂ (by omega) (by omega)).2.symm
  have ex : ∀ e ∈ b :: ps, ∃ e', SubstR Fresh (.exp (vals qv η) e e') := fun e he =>
    subst_ex hF K _ (.E e) le_rfl (hK e he) _
  obtain ⟨b', hb'⟩ := ex b (by simp)
  obtain ⟨ps', hlp, hps'⟩ := all2_ex (R := fun a b => SubstR Fresh (.exp (vals qv η) a b)) (xs := ps) fun p hp => ex p (by simp [hp])
  have hbi := vals_ins hηv (hi b (by simp)) hb'
  obtain ⟨r, hr, hrw⟩ := hb b' hbi
  obtain ⟨rs, hlr, hrs⟩ := Encode.choose_list (n := ps'.length) (P := fun i r => ∀ (h : i < vs.length) (h' : i < ps'.length),
      Red Fresh Bi S ps'[i] r ∧ strip r = strip vs[i]) fun i hi' => by
    obtain ⟨r, hr, hs⟩ := hp i (by omega) (by omega) _ (vals_ins hηv (hi _ (by simp)) (hps' i (by omega) hi'))
    exact ⟨r, fun _ _ => ⟨hr, hs⟩⟩
  have hrs' : ∀ i (h₁ : i < vs.length) (h₂ : i < rs.length), Red Fresh Bi S (ps'[i]'(by omega)) rs[i] ∧ strip rs[i] = strip vs[i] :=
    fun i h₁ h₂ => hrs i h₂ h₁ (by omega)
  have hrv : ∀ q ∈ rs, IsVal q := by
    intro q hq; obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hq; exact (hrs' i (by omega) h).1.1
  refine ⟨r, ⟨.reduceExp_step (.stepExp_CALL_apply hx fun e he => by obtain ⟨v, hv', h⟩ := List.mem_map.mp he; cases h; exact hv _ hv') (.reduceExp_step ?_ (reduce_trans (clause_red (by omega) (fun i a c => (hrs' i (by omega) c).1.2) [])
    (reduce_trans (match_eq_all (ins_cl hbi hf hηc) _ vs rs [] rfl (by omega) (fun i h₁ h₂ => ?_) hv hrv) hr.2))), hr.1⟩, hrw⟩
  · have hq : ∀ {y t}, Param.exp y t ∈ qps qv → (y, t) ∈ qv := by
      intro y t h; obtain ⟨q, hq, he⟩ := List.mem_map.mp h; cases he; exact hq
    refine .stepExp_MATCH_guess (s := vals qv η) (as'' := ps'.map .exp) (vals_ok hn ht hη) ?_ ?_ ?_ ⟨by simp [vals], by simp [vals], by simp [vals]⟩ (by simp [hlp])
      (fun i a c => ?_) (.expprems .refreshPrems_nil (by rw [subst_app_nil']; exact hb') rfl (fun _ h => by simp at h))
      (bs := vs.map .exp) (bs' := rs.map .exp) ⟨rfl, by simp; omega⟩ (fun i a c => by simp only [List.getElem_map]; exact .reduceArg_refl)
      (fun i a c => ?_) (fun i a c => ?_) .reducePrems_refl (by simpa [qps] using hq0)
    · intro y a h
      obtain ⟨h1, rfl⟩ := vals_mem.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
      exact ⟨(hη q hq).1, q.2, List.mem_map_of_mem (f := fun q : Id × Typ => Param.exp q.1 q.2) hq⟩
    · simpa [vals, Function.comp_def] using hn
    · intro y a t h h'
      obtain ⟨-, rfl⟩ := vals_mem.mp h
      exact ⟨t, tyOk_subst (ht _ (hq h')) rfl, (hη _ (hq h')).2.2.1⟩
    · simp only [List.getElem_map]; exact .arg_EXP (hps' i (by simpa using a) (by simpa using c))
    · simp only [List.length_map] at a c
      simp only [List.getElem_map]; exact reduce_argE (hrs' i (by omega) c).1.2
    · simp only [List.length_map] at a c
      simp only [List.getElem_map]
      exact ⟨hv _ (List.getElem_mem _), hrv _ (List.getElem_mem _), strip_sameVal (hv _ (List.getElem_mem _)) (hrv _ (List.getElem_mem _)) (hrs' i a c).2.symm⟩
  · exact strip_sameVal (hv _ (List.getElem_mem _)) (hrv _ (List.getElem_mem _)) (hrs' i h₁ h₂).2.symm

end

end RuleTr
