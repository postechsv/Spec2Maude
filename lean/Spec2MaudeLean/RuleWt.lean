import Spec2MaudeLean.IlDen
import Spec2MaudeLean.RelClosed
import Spec2MaudeLean.View

/-!
# Well-typed values (step 13 of `PLAN.md`)

`WT S τ v`: the value `v` has type `τ`, and the side conditions of its cases hold (`uN(32)` holds
numbers below `2^32`). This is what a valid configuration gives. `WT` is `Ok_exp` for values
(`wt_okExp`), written so that it can be taken apart: `wt_case`, `wt_alias`, `wt_tup`.

`TyOk S τ`: a type without variables, as they occur in the quantifiers of the covered rules
(`val*`, `labelidx`, `val_(I32)`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false

open Formal DefIL RelEv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Types without variables -/

/-- `τ'` is `τ` with its aliases unfolded. -/
inductive AlTo (S : Store) : Typ → Typ → Prop
  | refl : AlTo S t t
  | step (h : lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t)]⟩) (h' : AlTo S t t') : AlTo S (.var x []) t'

inductive TyOk (S : Store) : Typ → Prop
  | op (o : OpTyp) : TyOk S (.op o)
  | nul (hl : lookupTyp S x = some ⟨[], insts⟩) : TyOk S (.var x [])
  | num (n : ℕ) (hl : lookupTyp S x = some ⟨[.exp z τ], insts⟩) (hr : AlTo S τ natT) :
      TyOk S (.var x [.exp (.num (.nat n))])
  | cse (hl : lookupTyp S x = some ⟨[.exp z (.var y [])], insts⟩)
      (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : .mk m (.mk (.tup []) trueqpr) ∈ tcs) :
      TyOk S (.var x [.exp (.inj (.var y []) m (.tup []) none)])
  | iter (hi : it ∈ [Iter.quest, Iter.star]) (h : TyOk S t) : TyOk S (.iter t it)

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

theorem reduceT_trans {t t' : Typ} {r : Option Typ} (h₁ : Holds Fresh Bi (.reduceTyp S t (some t')))
    (h₂ : Holds Fresh Bi (.reduceTyp S t' r)) : Holds Fresh Bi (.reduceTyp S t r) := by
  generalize hj : J.reduceTyp S t (some t') = j at h₁
  induction h₁ generalizing t with
  | reduceTyp_refl => cases hj; exact h₂
  | reduceTyp_step h _ _ ih => cases hj; exact .reduceTyp_step h (ih rfl)
  | _ => cases hj

theorem alTo_red (h : AlTo S t t') : Holds Fresh Bi (.reduceTyp S t (some t')) := by
  induction h with
  | refl => exact .reduceTyp_refl
  | step h _ ih => exact .reduceTyp_step (.stepTyp_VAR_apply h) (.reduceTyp_step .stepTyp_MATCH_alias ih)

theorem subst_var_nil' (s : Subst) (hs : s.typ = []) (y : Id) : SubstR Fresh (.typ s (.var y []) (.var y [])) :=
  .typ_VAR (by simp [hs]) rfl (fun _ h => by simp at h)

theorem tyOk_subst (h : TyOk S t) {s : Subst} (hs : s.typ = []) : SubstR Fresh (.typ s t t) := by
  induction h generalizing s with
  | op => exact .typ_optyp
  | nul => exact subst_var_nil' _ hs _
  | num => exact .typ_VAR (by simp) rfl (all2_refl (by simpa using .arg_EXP .exp_num))
  | cse =>
    exact .typ_VAR (by simp) rfl (all2_refl (by
      simpa using .arg_EXP (.exp_INJ (subst_var_nil' _ hs _) (.exp_TUP rfl (fun _ h => by simp at h)) rfl
        (fun a b h => by cases h))))
  | iter hi _ ih =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact .typ_ITER (s' := {}) ⟨rfl, rfl⟩ (ih (by show _ ++ _ = _; rw [hs]; rfl)) .iter_QUEST
    · exact .typ_ITER (s' := {}) ⟨rfl, rfl⟩ (ih (by show _ ++ _ = _; rw [hs]; rfl)) .iter_STAR

theorem tyOk_subst_inv (h : TyOk S t) {s : Subst} (hs : s.typ = []) {t' : Typ} (h' : SubstR Fresh (.typ s t t')) : t' = t := by
  induction h generalizing s t' with
  | op => cases h'; rfl
  | nul =>
    cases h' with
    | typ_VAR_subst h => rw [hs] at h; cases h
    | typ_VAR _ hl _ => obtain rfl := List.eq_nil_of_length_eq_zero hl.symm; rfl
  | num =>
    cases h' with
    | @typ_VAR _ _ _ as' _ hl h =>
      match as', hl with
      | [a], _ =>
        have h5 := h 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h5
        clear h
        cases h5 with | arg_EXP h5 => cases h5; rfl
  | cse =>
    cases h' with
    | @typ_VAR _ _ _ as' _ hl h =>
      match as', hl with
      | [a], _ =>
        have h5 := h 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h5
        clear h
        cases h5 with
        | arg_EXP h5 => cases h5 with
          | @exp_INJ _ _ _ _ _ _ _ qp' h₁ h₂ ho _ =>
            cases h₂ with
            | exp_TUP hl _ =>
              obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
              cases h₁ with
              | typ_VAR_subst h => rw [hs] at h; cases h
              | typ_VAR _ hl _ =>
                obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
                rw [Option.isSome_none, eq_comm, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ho
                rw [ho]
  | iter hi _ ih =>
    cases h' with
    | typ_ITER h₁ h₂ h₃ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;>
      · obtain ⟨rfl, rfl⟩ := h₁
        cases h₃
        rw [ih (by show _ ++ _ = _; rw [hs]; rfl) h₂]

theorem okTyp_nul (hl : lookupTyp S x = some ⟨[], insts⟩) : Holds Fresh Bi (.okTyp (storeenv S) (.var x [])) :=
  .okTyp_VAR hl .okArgs_empty

theorem tyOk_okTyp (h : TyOk S t) : Holds Fresh Bi (.okTyp (storeenv S) t) := by
  induction h with
  | op => exact .okTyp_optyp
  | nul hl => exact okTyp_nul hl
  | num n hl hr =>
    exact .okTyp_VAR hl (.okArgs_cons (ps' := []) (.okArg_EXP (.okExp_conv .okExp_NAT
      (.eqTyp (alTo_red hr) .reduceTyp_refl))) rfl (fun _ h => by simp at h) .okArgs_empty)
  | cse hl hy hm =>
    refine .okTyp_VAR hl (.okArgs_cons (ps' := []) (.okArg_EXP ?_) rfl (fun _ h => by simp at h) .okArgs_empty)
    exact .okExp_INJ (okTyp_nul hy) (.expandTyp_def (insts := []) (.reduceTyp_step (.stepTyp_VAR_apply hy) .reduceTyp_refl))
      hm .okExp_TUP_eps (fun _ h => by cases h)
  | iter hi _ ih => exact .okTyp_ITER ih hi

/-! ## Well-typed values -/

/-- The side conditions reduce to true. -/
def QRed (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : QuantPrems → QuantPrems → Prop :=
  Relation.ReflTransGen fun a b => Holds Fresh Bi (.stepQuantprems S a (some b))

/-- `v` is a value of type `τ` whose side conditions hold. -/
inductive WT (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Typ → Exp → Prop
  | nat (n : ℕ) : WT Fresh Bi S natT (.num (.nat n))
  | int (i : ℤ) : WT Fresh Bi S (.op (.num .int)) (.num (.int i))
  | bool (b : Bool) : WT Fresh Bi S boolT (.bool b)
  | text (s : String) : WT Fresh Bi S (.op .text) (.text s)
  | list (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (h : ∀ v ∈ vs, WT Fresh Bi S t v) :
      WT Fresh Bi S (.iter t .star) (.list vs)
  | none (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) : WT Fresh Bi S (.iter t .quest) (.opt none)
  | some (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (h : WT Fresh Bi S t v) :
      WT Fresh Bi S (.iter t .quest) (.opt (some v))
  | tupNil : WT Fresh Bi S (.tup []) (.tup [])
  | tupCons (h₁ : WT Fresh Bi S t₁ v₁) (hs : SubstR Fresh (.typ { exp := [(x₁, v₁)] } (.tup tbs) t'))
      (h₂ : WT Fresh Bi S t' (.tup vs)) : WT Fresh Bi S (.tup (.mk x₁ t₁ :: tbs)) (.tup (v₁ :: vs))
  | inj {t : Typ} {tcs : List TypCase} {m : Mixop} {t' : Typ} {qp : QuantPrems} {v : Exp} {qp' : QuantPrems}
      (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (hx : Holds Fresh Bi (.expandTyp S t (.variant tcs)))
      (hm : .mk m (.mk t' qp) ∈ tcs) (h : WT Fresh Bi S t' v)
      (hs : SubstR Fresh (.quantprems (tupsubst v t') qp qp')) (hq : QRed Fresh Bi S qp' trueqpr) :
      WT Fresh Bi S t (.inj t m v (some trueqpr))
  | str {efs : List ExpField} {tfs : List TypField}
      (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (hx : Holds Fresh Bi (.expandTyp S t (.struct tfs)))
      (hl : efs.length = tfs.length)
      (ha : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), efs[i].a = tfs[i].a ∧ efs[i].qp = some trueqpr)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), WT Fresh Bi S tfs[i].tp.t efs[i].e) :
      WT Fresh Bi S t (.str t efs)
  | conv (ht : Holds Fresh Bi (.okTyp (storeenv S) (.var x as)))
      (hr : Holds Fresh Bi (.reduceTyp S (.var x as) (some t'))) (h : WT Fresh Bi S t' v) : WT Fresh Bi S (.var x as) v

theorem wt_val (h : WT Fresh Bi S τ v) : IsVal v := by
  induction h with
  | nat | int => exact .num _
  | bool => exact .bool _
  | text => exact .text _
  | list _ _ ih => exact .list _ ih
  | none => exact .opt _ (by simp)
  | some _ _ ih => exact .opt _ (by simpa using ih)
  | tupNil => exact .tup _ (by simp)
  | tupCons _ _ _ ih₁ ih₂ =>
    cases ih₂ with | tup _ h => exact .tup _ (by simpa using ⟨ih₁, h⟩)
  | inj _ _ _ _ _ _ ih => exact .inj _ _ _ ih
  | str _ _ hl ha _ ih =>
    refine .str _ _ (fun f hf => ?_) (fun f hf => ?_)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf; exact (ha i hi (by omega)).2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf; exact ih i hi (by omega)
  | conv _ _ _ ih => exact ih

theorem okQ_true {E : Env} : Holds Fresh Bi (.okQuantprems E trueqpr) := .okQuantprems .okParams_empty .okPrems_eps

theorem wt_okExp (h : WT Fresh Bi S τ v) : Holds Fresh Bi (.okExp (storeenv S) v τ) := by
  induction h with
  | nat => exact .okExp_NAT
  | int => exact .okExp_INT
  | bool => exact .okExp_BOOL
  | text => exact .okExp_TEXT
  | list ht _ ih => exact .okExp_LIST (fun v h => ih v h) ht
  | none ht => exact .okExp_OPT (by simp) ht
  | some ht _ ih => exact .okExp_OPT (by simpa using ih) ht
  | tupNil => exact .okExp_TUP_eps
  | tupCons _ hs _ ih₁ ih₂ => exact .okExp_TUP_cons ih₁ hs ih₂
  | inj ht hx hm _ _ _ ih => exact .okExp_INJ ht hx hm ih (fun q h => by cases h; exact okQ_true)
  | str ht hx hl ha _ ih =>
    exact .okExp_STR ht hx hl (fun i a b => (ha i a b).1) ih
      (fun f hf q hq => by
        obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hf
        rw [(ha i h (by omega)).2] at hq; cases hq; exact okQ_true)
  | conv _ hr _ ih => exact .okExp_conv ih (.eqTyp hr .reduceTyp_refl)

/-! ## Reducing a declared type -/

theorem argmatch_nil' (h : Holds Fresh Bi (.stepArgmatch S qs [] s qs' r)) : False := by
  generalize hj : J.stepArgmatch S qs [] s qs' r = j at h
  cases h with
  | stepArgmatch_plain h | stepArgmatch_plain_fail h =>
    cases hj; generalize hj : J.stepArgmatchPlain S _ _ = j at h; cases h <;> cases hj
  | _ => simp at hj

/-- The unfolded definition of `x` steps only if it is an alias. -/
theorem match_step {dt : DefTyp} (h : Holds Fresh Bi (.stepTyp S (.match_ x [] [.mk [] [] dt]) (some t))) : dt = .alias_ t := by
  cases h with
  | stepTyp_MATCH_alias => rfl
  | stepTyp_MATCH_match _ h => exact (argmatch_nil' h).elim
  | stepTyp_MATCH_match_fail _ h => exact (argmatch_nil' h).elim
  | stepTyp_MATCH_ctx1 hn => simp at hn
  | stepTyp_MATCH_ctx2 hn h =>
    have h0 := List.mem_of_getElem? hn
    simp only [List.mem_singleton] at h0; subst h0
    cases h with
    | stepInst_INST_ctx1 hn | stepInst_INST_ctx2 hn => simp at hn

theorem match_red {dt : DefTyp} (h : Holds Fresh Bi (.reduceTyp S (.match_ x [] [.mk [] [] dt]) (some t))) :
    t = .match_ x [] [.mk [] [] dt] ∨ ∃ t₀, dt = .alias_ t₀ ∧ Holds Fresh Bi (.reduceTyp S t₀ (some t)) := by
  cases h with
  | reduceTyp_refl => exact .inl rfl
  | reduceTyp_step h h' => exact .inr ⟨_, match_step h, h'⟩

theorem var_red {dt : DefTyp} (hl : lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩)
    (h : Holds Fresh Bi (.reduceTyp S (.var x []) (some t))) :
    t = .var x [] ∨ t = .match_ x [] [.mk [] [] dt] ∨ ∃ t₀, dt = .alias_ t₀ ∧ Holds Fresh Bi (.reduceTyp S t₀ (some t)) := by
  cases h with
  | reduceTyp_refl => exact .inl rfl
  | reduceTyp_step h h' =>
    cases h with
    | stepTyp_VAR_apply hl' => rw [hl] at hl'; cases hl'; exact .inr (match_red h')
    | stepTyp_VAR_ctx hn => simp at hn

theorem expand_var {tcs : List TypCase} (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩) :
    Holds Fresh Bi (.expandTyp S (.var x []) (.variant tcs)) :=
  .expandTyp_def (insts := []) (.reduceTyp_step (.stepTyp_VAR_apply hl) .reduceTyp_refl)

/-- What a value of a declared variant is. -/
def IsCase (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (x : Id) (tcs : List TypCase) (v : Exp) : Prop :=
  ∃ t₀ m e t' qp qp', v = .inj t₀ m e (some trueqpr) ∧ .mk m (.mk t' qp) ∈ tcs ∧ WT Fresh Bi S t' e ∧
    (t₀ = .var x [] ∨ t₀ = .match_ x [] [.mk [] [] (.variant tcs)]) ∧
    SubstR Fresh (.quantprems (tupsubst e t') qp qp') ∧ QRed Fresh Bi S qp' trueqpr

theorem expand_case {dt : DefTyp} {tcs : List TypCase} (hl : lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩)
    (ht : t = .var x [] ∨ t = .match_ x [] [.mk [] [] dt]) (h : Holds Fresh Bi (.expandTyp S t (.variant tcs))) :
    dt = .variant tcs ∨ ∃ t₀, dt = .alias_ t₀ ∧ Holds Fresh Bi (.expandTyp S t₀ (.variant tcs)) := by
  cases h with
  | expandTyp_def h =>
    rcases ht with rfl | rfl
    · rcases var_red hl h with h' | h' | ⟨t₀, h1, h'⟩
      · cases h'
      · cases h'; exact .inl rfl
      · exact .inr ⟨t₀, h1, .expandTyp_def h'⟩
    · rcases match_red h with h' | ⟨t₀, h1, h'⟩
      · cases h'; exact .inl rfl
      · exact .inr ⟨t₀, h1, .expandTyp_def h'⟩

theorem expand_str {dt : DefTyp} {tfs : List TypField} (hl : lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩)
    (ht : t = .var x [] ∨ t = .match_ x [] [.mk [] [] dt]) (h : Holds Fresh Bi (.expandTyp S t (.struct tfs))) :
    dt = .struct tfs ∨ ∃ t₀, dt = .alias_ t₀ ∧ Holds Fresh Bi (.expandTyp S t₀ (.struct tfs)) := by
  cases h with
  | expandTyp_def h =>
    rcases ht with rfl | rfl
    · rcases var_red hl h with h' | h' | ⟨t₀, h1, h'⟩
      · cases h'
      · cases h'; exact .inl rfl
      · exact .inr ⟨t₀, h1, .expandTyp_def h'⟩
    · rcases match_red h with h' | ⟨t₀, h1, h'⟩
      · cases h'; exact .inl rfl
      · exact .inr ⟨t₀, h1, .expandTyp_def h'⟩

theorem wt_case {tcs : List TypCase} (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩)
    (h : WT Fresh Bi S τ v) : (τ = .var x [] ∨ τ = .match_ x [] [.mk [] [] (.variant tcs)]) → IsCase Fresh Bi S x tcs v := by
  induction h with
  | inj ht hx hm h hs hq =>
    intro hτ
    rcases expand_case hl hτ hx with h' | ⟨_, h', _⟩ <;> cases h'
    exact ⟨_, _, _, _, _, _, rfl, hm, h, hτ, hs, hq⟩
  | str ht hx =>
    intro hτ
    rcases expand_str hl hτ hx with h' | ⟨_, h', _⟩ <;> cases h'
  | conv _ hr _ ih =>
    intro hτ
    rcases hτ with hτ | hτ <;> cases hτ
    rcases var_red hl hr with h | h | ⟨_, h, _⟩
    · exact ih (.inl h)
    · exact ih (.inr h)
    · cases h
  | _ => intro hτ; rcases hτ with hτ | hτ <;> cases hτ

theorem wt_case' {tcs : List TypCase} (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩)
    (h : WT Fresh Bi S (.var x []) v) : IsCase Fresh Bi S x tcs v := wt_case hl h (.inl rfl)

theorem wt_iter_red (hi : it ∈ [Iter.quest, Iter.star]) (h : Holds Fresh Bi (.reduceTyp S (.iter t it) (some t'))) :
    ∃ t₁, t' = .iter t₁ it ∧ Holds Fresh Bi (.reduceTyp S t (some t₁)) := by
  generalize hj : J.reduceTyp S (.iter t it) (some t') = j at h
  induction h generalizing t with
  | reduceTyp_refl => cases hj; exact ⟨_, rfl, .reduceTyp_refl⟩
  | reduceTyp_step h _ _ ih =>
    cases hj
    cases h with
    | stepTyp_ITER_ctx h => obtain ⟨t₁, h1, h2⟩ := ih rfl; exact ⟨t₁, h1, .reduceTyp_step h h2⟩
  | _ => cases hj

theorem wt_list (h : WT Fresh Bi S (.iter t .star) v) : ∃ vs, v = .list vs ∧ ∀ u ∈ vs, WT Fresh Bi S t u := by
  generalize hτ : Typ.iter t .star = τ at h
  cases h with
  | list _ h => cases hτ; exact ⟨_, rfl, h⟩
  | inj _ hx | str _ hx =>
    subst hτ
    cases hx with
    | expandTyp_def h => obtain ⟨_, h, _⟩ := wt_iter_red (by simp) h; cases h
  | _ => cases hτ

/-- The annotation of a value: from the case without its side conditions, at its type, to the value. -/
theorem wt_inj_red (h : WT Fresh Bi S τ v) : ∀ {t m e q}, v = .inj t m e q →
    q = some trueqpr ∧ Holds Fresh Bi (.reduceTyp S τ (some t)) ∧
      Holds Fresh Bi (.reduceExp S (.inj t m e none) (some (.inj t m e (some trueqpr)))) := by
  induction h with
  | @inj t tcs m t' qp v qp' ht hx hm h hs hq =>
    intro _ _ _ _ he; cases he
    refine ⟨rfl, .reduceTyp_refl, .reduceExp_step (.stepExp_INJ hx hm hs) ?_⟩
    have : ∀ {a b}, QRed Fresh Bi S a b → Holds Fresh Bi (.reduceExp S (.inj t m v (some a)) (some (.inj t m v (some b)))) := by
      intro a b h
      induction h with
      | refl => exact .reduceExp_refl
      | tail _ h ih => exact reduce_trans ih (reduce_one (.stepExp_INJ_ctx3 h))
    exact this hq
  | conv _ hr _ ih =>
    intro _ _ _ _ he
    obtain ⟨h1, h2, h3⟩ := ih he
    exact ⟨h1, reduceT_trans hr h2, h3⟩
  | _ => intro _ _ _ _ he; cases he

theorem reduce_annot {t t' : Typ} (h : Holds Fresh Bi (.reduceTyp S t (some t'))) (m : Mixop) (e : Exp) (q : Option QuantPrems) :
    Holds Fresh Bi (.reduceExp S (.inj t m e q) (some (.inj t' m e q))) := by
  generalize hj : J.reduceTyp S t (some t') = j at h
  induction h generalizing t with
  | reduceTyp_refl => cases hj; exact .reduceExp_refl
  | reduceTyp_step h _ _ ih => cases hj; exact .reduceExp_step (.stepExp_INJ_ctx1 h) (ih rfl)
  | _ => cases hj

/-! ## Another number in a case `%(n)` -/

theorem wt_num_ok (h : WT Fresh Bi S t v) : ∀ {n k : ℕ}, v = .num (.nat n) → Holds Fresh Bi (.okExp (storeenv S) (.num (.nat k)) t) := by
  induction h with
  | nat => intro _ _ _; exact .okExp_NAT
  | conv _ hr _ ih => intro _ _ h; exact .okExp_conv (ih h) (.eqTyp hr .reduceTyp_refl)
  | _ => intro _ _ h; cases h

theorem wt_nil_tup (h : WT Fresh Bi S (.tup tbs) (.tup [])) : tbs = [] := by
  generalize hτ : Typ.tup tbs = τ at h
  generalize hv : Exp.tup [] = v at h
  cases h with
  | tupNil => cases hτ; rfl
  | tupCons => cases hv
  | _ => first | (cases hτ; done) | (cases hv; done)

theorem wt_tup1_ok (h : WT Fresh Bi S t v) : ∀ {n k : ℕ}, v = .tup [.num (.nat n)] → Holds Fresh Bi (.okExp (storeenv S) (.tup [.num (.nat k)]) t) := by
  induction h with
  | tupCons h₁ hs h₂ =>
    intro _ k h
    cases h
    cases hs with
    | typ_TUP hl hi =>
      obtain rfl := wt_nil_tup h₂
      obtain rfl := List.eq_nil_of_length_eq_zero (by simpa using hl)
      exact .okExp_TUP_cons (wt_num_ok h₁ rfl) (.typ_TUP (tbs' := []) rfl (fun i h => by simp at h)) .okExp_TUP_eps
  | conv _ hr _ ih => intro _ _ h; exact .okExp_conv (ih h) (.eqTyp hr .reduceTyp_refl)
  | _ => intro _ _ h; cases h

/-- Typing does not look at the side conditions, so every number is a value of the type. -/
theorem wt_natw_ok (h : WT Fresh Bi S τ v) : ∀ {t m} {n : ℕ} {q}, v = .inj t m (.tup [.num (.nat n)]) q →
    ∀ k : ℕ, Holds Fresh Bi (.okExp (storeenv S) (.inj t m (.tup [.num (.nat k)]) (some trueqpr)) τ) := by
  induction h with
  | inj ht hx hm h =>
    intro _ _ _ _ he k; cases he
    exact .okExp_INJ ht hx hm (wt_tup1_ok h rfl) (fun q h => by cases h; exact okQ_true)
  | conv _ hr _ ih => intro _ _ _ _ he k; exact .okExp_conv (ih he k) (.eqTyp hr .reduceTyp_refl)
  | _ => intro _ _ _ _ he; cases he

/-! ## Changing the type -/

theorem wt_op_red (h : Holds Fresh Bi (.reduceTyp S (.op o) (some t'))) : t' = .op o := by
  cases h with
  | reduceTyp_refl => rfl
  | reduceTyp_step h => cases h

/-- A value of a reduct of `t` is a value of `t`. -/
theorem wt_red (ht : TyOk S t) : ∀ {t' v}, Holds Fresh Bi (.reduceTyp S t (some t')) → WT Fresh Bi S t' v → WT Fresh Bi S t v := by
  induction ht with
  | op => intro _ _ h h'; rw [← wt_op_red h]; exact h'
  | nul hl => intro _ _ h h'; exact .conv (tyOk_okTyp (.nul hl)) h h'
  | num n hl hr => intro _ _ h h'; exact .conv (tyOk_okTyp (.num n hl hr)) h h'
  | cse hl hy hm => intro _ _ h h'; exact .conv (tyOk_okTyp (.cse hl hy hm)) h h'
  | iter hi ht ih =>
    intro _ v h h'
    obtain ⟨t₁, rfl, h1⟩ := wt_iter_red hi h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    generalize hτ : Typ.iter t₁ _ = τ at h'
    cases h' with
    | list _ h' => cases hτ; exact .list (tyOk_okTyp ht) fun v hv => ih h1 (h' v hv)
    | none => cases hτ; exact .none (tyOk_okTyp ht)
    | some _ h' => cases hτ; exact .some (tyOk_okTyp ht) (ih h1 h')
    | inj _ hx | str _ hx =>
      subst hτ
      cases hx with
      | expandTyp_def h => obtain ⟨_, h, _⟩ := wt_iter_red (by rcases hi with rfl | rfl <;> simp) h; cases h
    | _ => cases hτ

theorem sameVal_refl (h : IsVal v) : SameVal v v := strip_sameVal h h rfl

theorem wt_alias {t₀ : Typ} (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t₀)]⟩) (ht₀ : TyOk S t₀)
    (h : WT Fresh Bi S τ v) : (τ = .var x [] ∨ τ = .match_ x [] [.mk [] [] (.alias_ t₀)]) →
      ∃ v', strip v' = strip v ∧ WT Fresh Bi S t₀ v' := by
  induction h with
  | inj ht hx hm h hs hq =>
    intro hτ
    rcases expand_case hl hτ hx with h' | ⟨_, h', hx⟩ <;> cases h'
    exact ⟨_, by simp [strip], .inj (tyOk_okTyp ht₀) hx hm h hs hq⟩
  | str ht hx hl' ha h =>
    intro hτ
    rcases expand_str hl hτ hx with h' | ⟨_, h', hx⟩ <;> cases h'
    exact ⟨_, by simp [strip], .str (tyOk_okTyp ht₀) hx hl' ha h⟩
  | conv _ hr h ih =>
    intro hτ
    rcases hτ with hτ | hτ <;> cases hτ
    rcases var_red hl hr with h' | h' | ⟨_, h', hr⟩
    · exact ih (.inl h')
    · exact ih (.inr h')
    · cases h'; exact ⟨_, rfl, wt_red ht₀ hr h⟩
  | _ => intro hτ; rcases hτ with hτ | hτ <;> cases hτ

/-! ## Tuples -/

/-- The type of the `i`-th component does not depend on the others, or is `x(b)` where `b` is the
component before it. -/
theorem wt_tup {tbs : List TypBind} : ∀ {vs : List Exp}, WT Fresh Bi S (.tup tbs) (.tup vs) → vs.length = tbs.length ∧
    (∀ (h₁ : 0 < vs.length) (h₂ : 0 < tbs.length), WT Fresh Bi S tbs[0].t vs[0]) ∧
    ∀ i (h₁ : i < vs.length) (h₂ : i < tbs.length),
      (TyOk S tbs[i].t → WT Fresh Bi S tbs[i].t vs[i]) ∧
      ∀ j x b, i = j + 1 → ∀ (h₃ : j < vs.length) (h₄ : j < tbs.length), tbs[i].t = .var x [.exp (.var b)] → tbs[j].x = b →
        (∀ k (h : k < j), tbs[k].x ≠ b) → WT Fresh Bi S (.var x [.exp vs[j]]) vs[i] := by
  obtain ⟨n, hn⟩ : ∃ n, tbs.length = n := ⟨_, rfl⟩
  induction n generalizing tbs with
  | zero =>
    intro vs h
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    generalize hτ : Typ.tup [] = τ at h
    generalize hv : Exp.tup vs = v at h
    cases h with
    | tupNil => cases hv; simp
    | tupCons => cases hτ
    | _ => first | (cases hτ; done) | (cases hv; done)
  | succ n ih =>
    intro vs h
    obtain ⟨tb, tbs, rfl⟩ : ∃ tb tbs', tbs = tb :: tbs' := by cases tbs with | nil => simp at hn | cons a b => exact ⟨a, b, rfl⟩
    generalize hτ : Typ.tup (tb :: tbs) = τ at h
    generalize hv : Exp.tup vs = v at h
    cases h with
    | tupNil => cases hτ
    | @tupCons t₁ v₁ x₁ _ t' vs' h₁ hs h₂ =>
      cases hτ; cases hv
      cases hs with
      | typ_TUP hl hs =>
        rename_i tbs'
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
        obtain ⟨h3, h0, h4⟩ := ih (by omega) h₂
        have hb : ∀ i (h₁ : i < tbs.length) (h₂ : i < tbs'.length), tbs'[i].x = tbs[i].x ∧
            SubstR Fresh (.typ { exp := [(x₁, v₁)] } tbs[i].t tbs'[i].t) := by
          intro i h₁ h₂
          have := hs i h₁ h₂
          generalize tbs[i] = a, tbs'[i] = b at this
          cases this with | typbind h => exact ⟨rfl, h⟩
        refine ⟨by simp; omega, fun _ _ => ‹_›, fun i h₁ h₂ => ?_⟩
        simp only [List.length_cons] at h₁ h₂
        cases i with
        | zero => exact ⟨fun _ => ‹_›, by simp⟩
        | succ i =>
          obtain ⟨h5, h6⟩ := h4 i (by omega) (by omega)
          obtain ⟨h7, h8⟩ := hb i (by omega) (by omega)
          refine ⟨fun hc => ?_, fun j x b hij h₃ h₄ ht hj hk => ?_⟩
          · simp only [List.getElem_cons_succ] at hc ⊢
            have := tyOk_subst_inv hc rfl h8
            rw [this] at h5; exact h5 hc
          · obtain rfl : i = j := by omega
            simp only [List.getElem_cons_succ] at ht ⊢
            obtain ⟨u, heq⟩ : ∃ u, tbs'[i].t = u := ⟨_, rfl⟩
            rw [ht, heq] at h8
            cases h8 with
            | @typ_VAR _ _ _ as' _ hl' h9 =>
              match as', hl' with
              | [a], _ =>
                have h10 := h9 0 (by simp) (by simp)
                simp only [List.getElem_cons_zero] at h10
                cases h10 with
                | arg_EXP h10 =>
                  cases i with
                  | zero =>
                    simp only [List.getElem_cons_zero, TypBind.x] at hj; subst hj
                    cases h10 with
                    | exp_VAR_subst h => simp at h; subst h; have := h0 (by omega) (by omega); rwa [heq] at this
                    | exp_VAR h => exact absurd (by simp) (h v₁)
                  | succ i =>
                    have hne : x₁ ≠ b := by simpa [TypBind.x] using hk 0 (by omega)
                    cases h10 with
                    | exp_VAR_subst h => simp at h; exact absurd h.1.symm hne
                    | exp_VAR h =>
                      simp only [List.length_cons] at h₃ h₄
                      refine h6 i x b rfl (by omega) (by omega) heq ?_ ?_
                      · rw [(hb i (by omega) (by omega)).1]; simpa using hj
                      · intro k hk'
                        rw [(hb k (by omega) (by omega)).1]
                        simpa using hk (k + 1) (by omega)
    | _ => first | (cases hτ; done) | (cases hv; done)

/-- A value of type `x(v)` is a value of type `x(p)` if `v` is the value of the case `p`. -/
theorem wt_dep {tcs : List TypCase} (hl : lookupTyp S x = some ⟨[.exp z (.var y [])], insts⟩)
    (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : .mk m (.mk (.tup []) trueqpr) ∈ tcs)
    (hv : WT Fresh Bi S (.var y []) v) (hs : strip v = .inj dT m (.tup []) none)
    (h : WT Fresh Bi S (.var x [.exp v]) u) : WT Fresh Bi S (.var x [.exp (.inj (.var y []) m (.tup []) none)]) u := by
  refine .conv (tyOk_okTyp (.cse hl hy hm)) ?_ h
  obtain ⟨t₀, m', e, _, _, _, rfl, -⟩ := wt_case' hy hv
  simp only [strip, Exp.inj.injEq, true_and, and_true] at hs
  obtain ⟨rfl, he⟩ := hs
  obtain rfl : e = .tup [] := by
    cases e with
    | tup es => cases es <;> simp_all [strip, stripL]
    | opt o => cases o <;> simp [strip] at he
    | _ => simp [strip] at he
  obtain ⟨-, h1, h2⟩ := wt_inj_red hv rfl
  have h3 := reduce_trans (reduce_annot h1 m' (.tup []) none) h2
  generalize hj : J.reduceExp S (.inj (.var y []) m' (.tup []) none) _ = j at h3
  generalize Exp.inj (.var y []) m' (.tup []) none = a at hj
  clear h1 h2 h hv
  induction h3 generalizing a with
  | reduceExp_refl => cases hj; exact .reduceTyp_refl
  | reduceExp_step h _ _ ih =>
    cases hj
    exact .reduceTyp_step (.stepTyp_VAR_ctx (n := 0) rfl (.stepArg_EXP_ctx h)) (by simpa using ih _ rfl)
  | _ => cases hj

end

end RuleTr
