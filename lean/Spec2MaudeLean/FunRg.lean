import Spec2MaudeLean.FunKn

/-!
# Numbers with a range (step H7 of `PLAN.md`)

    syntax uN(N) = i  -- if i >= 0 /\ i <= 2^N - 1

`rg_red`: `uN(n)` accepts `k` when `k <= 2^n - 1`: the condition of the type reduces to nothing.
`RgT`: the types that stand for `uN(n)` through names.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal DefIL

set_option autoImplicit true
set_option relaxedAutoImplicit true

abbrev nI (a : Exp) : Exp := .cvt a .nat .int
/-- `i >= 0 /\ i <= 2^N - 1`. -/
def rgE (i N : Exp) : Exp :=
  .bin (.bool .and) (.cmp (.num .ge) i (nE 0)) (.cmp (.num .le) i (.cvt (.bin (.num .sub) (nI (.bin (.num .pow) (nE 2) N)) (nI (nE 1))) .int .nat))
/-- The definition of `uN`. -/
def rgD (N i : Id) (τ : Typ) (m : Mixop) : TypDef := ⟨[.exp N τ], [.mk [.exp N τ] [.exp (.var N)] (.variant [.mk m (.mk (.tup [.mk i natT]) (.mk [] [.if_ (rgE (.var i) (.var N))]))])]⟩

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

theorem rgE_sub {s : Subst} (h₁ : SubstR Fresh (.exp s i i')) (h₂ : SubstR Fresh (.exp s N N')) : SubstR Fresh (.exp s (rgE i N) (rgE i' N')) :=
  .exp_BIN (.exp_CMP h₁ .exp_num) (.exp_CMP h₁ (.exp_CVT (.exp_BIN (.exp_CVT (.exp_BIN .exp_num h₂)) (.exp_CVT .exp_num))))

/-- The condition is true for a number in the range. -/
theorem rgE_red {n k : ℕ} (h : k + 1 ≤ 2 ^ n) : Holds Fresh Bi (.reduceExp S (rgE (.sel (.tup [nE k]) 0) (nE n)) (some (.bool true))) := by
  have hs : Holds Fresh Bi (.reduceExp S (.sel (.tup [nE k]) 0) (some (nE k))) := reduce_one (.stepExp_SEL_tup (vs := [nE k]) (fun i h => by simp at h; subst h; exact .num _) rfl)
  have h1 : Holds Fresh Bi (.reduceExp S (.cmp (.num .ge) (.sel (.tup [nE k]) 0) (nE 0)) (some (.bool true))) :=
    reduce_trans (reduce_lift (fun e => .cmp (.num .ge) e (nE 0)) (fun h => .stepExp_CMP_ctx1 h) hs) (reduce_one (.stepExp_CMP_NUM (by simp [numcmp])))
  have h2 : Holds Fresh Bi (.reduceExp S (.cvt (.bin (.num .sub) (nI (.bin (.num .pow) (nE 2) (nE n))) (nI (nE 1))) .int .nat) (some (nE (2 ^ n - 1)))) := by
    have a1 : Holds Fresh Bi (.reduceExp S (nI (.bin (.num .pow) (nE 2) (nE n))) (some (.num (.int ((2 ^ n : ℕ) : ℤ))))) :=
      reduce_trans (reduce_one (.stepExp_CVT_ctx (.stepExp_BIN_NUM (n := .nat (2 ^ n)) (by simp [numbin])))) (reduce_one (.stepExp_CVT_NUM_good (by simp [numcvt, numcvtInt])))
    have a2 : Holds Fresh Bi (.reduceExp S (nI (nE 1)) (some (.num (.int 1)))) := reduce_one (.stepExp_CVT_NUM_good (by simp [numcvt, numcvtInt]))
    have a3 : Holds Fresh Bi (.reduceExp S (.bin (.num .sub) (nI (.bin (.num .pow) (nE 2) (nE n))) (nI (nE 1))) (some (.num (.int (((2 ^ n - 1 : ℕ) : ℤ)))))) := by
      refine reduce_trans (reduce_lift (fun e => .bin (.num .sub) e (nI (nE 1))) (fun h => .stepExp_BIN_ctx1 h) a1) (reduce_trans (reduce_lift (fun e => .bin (.num .sub) (.num (.int ((2 ^ n : ℕ) : ℤ))) e) (fun h => .stepExp_BIN_ctx2 h) a2)
        (reduce_one (.stepExp_BIN_NUM ?_)))
      have : 1 ≤ 2 ^ n := by omega
      simp only [numbin]; congr 2; push_cast [Nat.cast_sub this]; ring
    refine reduce_trans (reduce_lift (fun e => .cvt e .int .nat) (fun h => .stepExp_CVT_ctx h) a3) (reduce_one (.stepExp_CVT_NUM_good ?_))
    show (if (0 : ℤ) ≤ ((2 ^ n - 1 : ℕ) : ℤ) then some (Num.nat ((2 ^ n - 1 : ℕ) : ℤ).toNat) else none) = _
    rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  have h3 : Holds Fresh Bi (.reduceExp S (.cmp (.num .le) (.sel (.tup [nE k]) 0) (.cvt (.bin (.num .sub) (nI (.bin (.num .pow) (nE 2) (nE n))) (nI (nE 1))) .int .nat)) (some (.bool true))) := by
    refine reduce_trans (reduce_lift (fun e => .cmp (.num .le) e _) (fun h => .stepExp_CMP_ctx1 h) hs) (reduce_trans (reduce_lift (fun e => .cmp (.num .le) (nE k) e) (fun h => .stepExp_CMP_ctx2 h) h2) (reduce_one (.stepExp_CMP_NUM ?_)))
    simp only [numcmp]; congr 1; simp; omega
  exact reduce_trans (reduce_lift (fun e => .bin (.bool .and) e _) (fun h => .stepExp_BIN_ctx1 h) h1) (reduce_trans (reduce_lift (fun e => .bin (.bool .and) (.bool true) e) (fun h => .stepExp_BIN_ctx2 h) h3)
    (reduce_one (.stepExp_BIN_BOOL (op := .and) (b₁ := true) (b₂ := true))))

theorem prems_if {e : Exp} (h : Holds Fresh Bi (.reduceExp S e (some (.bool true)))) : QRed Fresh Bi S (.mk [] [.if_ e]) trueqpr := by
  generalize hj : J.reduceExp S e (some (.bool true)) = j at h
  induction h generalizing e with
  | reduceExp_refl => cases hj; exact .single (.stepQuantprems_ctx (.stepPrems_IF_true))
  | reduceExp_step h₁ _ _ ih => cases hj; exact .head (.stepQuantprems_ctx (.stepPrems_IF_ctx h₁)) (ih rfl)
  | _ => cases hj

/-- What `uN(n)` stands for: a case whose condition speaks about `n`. -/
theorem rg_expand (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {x N i : Id} {τ : Typ} {m : Mixop} (hx : lookupTyp S x = some (rgD N i τ m)) (hNi : N ≠ i) (n : ℕ) :
    ∃ i', Holds Fresh Bi (.expandTyp S (.var x [.exp (nE n)]) (.variant [.mk m (.mk (.tup [.mk i' natT]) (.mk [] [.if_ (rgE (.var i') (nE n))]))])) := by
  obtain ⟨i', hi', -⟩ := hF []
  refine ⟨i', .expandTyp_def (.reduceTyp_step (.stepTyp_VAR_apply hx) (.reduceTyp_step (.stepTyp_MATCH_match (s := { exp := [(N, nE n)] }) (qs' := []) (ams := []) rfl .stepArgmatch_EXP ?_) .reduceTyp_refl))⟩
  refine .deftyp_VARIANT rfl (all2_one (.typcase (.typprems (s' := { exp := [(i, .var i')] }) (s'' := {}) (s''' := {}) (t' := .tup [.mk i' natT]) (prs' := [.if_ (rgE (.var i) (.var N))]) ?_ .refreshParams_nil (by intro q h; simp at h) ?_ ?_ rfl (fun _ h => by simp at h) rfl (all2_one (.prem_IF (rgE_sub ?_ ?_))))))
  · exact .refreshTyp_TUP (.refreshTypbinds_cons (tb₁ := .mk i natT) (s₁ := { exp := [(i, .var i')] }) (s := {}) ⟨i', ⟨hi', rfl⟩, rfl⟩ rfl (fun _ h => by simp at h) .refreshTypbinds_nil)
  · exact .refreshPrems_cons (s₁ := {}) (s := {}) .refreshPrem_IF rfl (fun _ h => by simp at h) .refreshPrems_nil
  · exact .typ_TUP rfl (all2_one (.typbind .typ_optyp))
  · exact .exp_VAR_subst (by show _ ∈ [(N, nE n), (i, .var i')]; simp) ⟨[(N, nE n)], [], rfl, by simp⟩
  · exact .exp_VAR_subst (by show _ ∈ [(N, nE n), (i, .var i')]; simp) ⟨[], [(i, .var i')], rfl, by simp [hNi]⟩

/-- **`uN(n)` accepts the numbers up to `2^n - 1`.** -/
theorem rg_inj {t : Typ} {i' : Id} {m : Mixop} {n k : ℕ} (hx : Holds Fresh Bi (.expandTyp S t (.variant [.mk m (.mk (.tup [.mk i' natT]) (.mk [] [.if_ (rgE (.var i') (nE n))]))])))
    (h : k + 1 ≤ 2 ^ n) : Holds Fresh Bi (.reduceExp S (.inj t m (.tup [nE k]) none) (some (.inj t m (.tup [nE k]) (some trueqpr)))) := by
  refine .reduceExp_step (.stepExp_INJ hx (List.mem_singleton.mpr rfl) (qp' := .mk [] [.if_ (rgE (.sel (.tup [nE k]) 0) (nE n))]) ?_) (qred_lift (prems_if (rgE_red h)) _ _ _)
  refine .quantprems (s' := {}) .refreshParams_nil (by intro q h; simp at h) rfl (fun _ h => by simp at h) rfl (all2_one (.prem_IF (rgE_sub ?_ .exp_num)))
  exact .exp_VAR_subst (by show _ ∈ [(i', Exp.sel (.tup [nE k]) 0)]; simp) ⟨[], [], rfl, by simp⟩

/-- A name for `uN(n)`. -/
inductive RgT (S : Store) (m : Mixop) : ℕ → Typ → Prop
  | base {N i : Id} (hx : lookupTyp S x = some (rgD N i τ m)) (hNi : N ≠ i) : RgT S m n (.var x [.exp (nE n)])
  | name (hx : lookupTyp S y = some ⟨[], [.mk [] [] (.alias_ t)]⟩) (h : RgT S m n t) : RgT S m n (.var y [])
  | fam {N : Id} (hx : lookupTyp S y = some ⟨[.exp N τ], [.mk [.exp N τ'] [.exp (.var N)] (.alias_ (.var z [.exp (.var N)]))]⟩) (h : RgT S m n (.var z [.exp (nE n)])) : RgT S m n (.var y [.exp (nE n)])

theorem RgT.expand (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (h : RgT S m n t) :
    ∃ i', Holds Fresh Bi (.expandTyp S t (.variant [.mk m (.mk (.tup [.mk i' natT]) (.mk [] [.if_ (rgE (.var i') (nE n))]))])) := by
  induction h with
  | base hx hNi => exact rg_expand hF hx hNi _
  | name hx _ ih =>
    obtain ⟨i', h⟩ := ih
    refine ⟨i', ?_⟩
    cases h with
    | expandTyp_def h => exact .expandTyp_def (.reduceTyp_step (.stepTyp_VAR_apply hx) (.reduceTyp_step .stepTyp_MATCH_alias h))
  | @fam y τ τ' z n N hx _ ih =>
    obtain ⟨i', h⟩ := ih
    refine ⟨i', ?_⟩
    cases h with
    | expandTyp_def h =>
      refine .expandTyp_def (.reduceTyp_step (.stepTyp_VAR_apply hx) (.reduceTyp_step (.stepTyp_MATCH_match (s := { exp := [(N, nE n)] }) (qs' := []) (ams := []) rfl .stepArgmatch_EXP (.deftyp_ALIAS ?_)) (.reduceTyp_step .stepTyp_MATCH_alias h)))
      exact .typ_VAR (by simp) rfl (all2_one (.arg_EXP (.exp_VAR_subst (List.mem_append_left _ (List.mem_singleton_self _)) ⟨[], [], rfl, by simp⟩)))

/-- **A number in the range is accepted by every name of the type.** -/
theorem rg_red (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (ht : RgT S m n t) (h : k + 1 ≤ 2 ^ n) :
    Red Fresh Bi S (.inj t m (.tup [nE k]) none) (.inj t m (.tup [nE k]) (some trueqpr)) := by
  obtain ⟨i', hx⟩ := ht.expand (Bi := Bi) hF
  exact ⟨.inj _ _ _ (.tup _ (by simp only [List.mem_singleton, forall_eq]; exact .num _)), rg_inj hx h⟩

end

end RuleTr
