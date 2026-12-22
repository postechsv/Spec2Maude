import Spec2MaudeLean.RelRulesCheck
import Spec2MaudeLean.RelEv
import Spec2MaudeLean.SubstEx
import Spec2MaudeLean.Check

/-!
# Rules one by one, and rules without variables (step 13 of `PLAN.md`)

* `InstOf r e prs`: `prs` are the premises of an instance of the IL rule `r` with conclusion
  `e`. `RuleInst` is an instance of one of the rules (`ruleInst_iff`; the direction from right
  to left uses `subst_ex`).
* `RuleComplete`: the results that one IL rule gives are given by some Maude rule;
  `rulesComplete_of`: together they are `RulesComplete`.
* `closedB`: the test for a rule without variables and premises (`UNREACHABLE ~> TRAP`),
  `closed_sound`, `closed_complete`: such a rule is translated correctly.
-/

namespace Goal

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Instances of one rule -/

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

def InstOf (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (r : Rul) (e : Exp) (prs : List Prem) : Prop :=
  ∃ qs e' prs₀ s prs₁ s' prs₂ e'',
    SubstR Fresh (.rule {} r (.mk qs (.mk e' prs₀))) ∧
    Holds Fresh Bi (.okSubst (storeenv S) s qs) ∧ GuessOk s qs ∧
    SubstR Fresh (.refreshPrems prs₀ prs₁ s') ∧
    prs₁.length = prs₂.length ∧ All2 (fun a b => SubstR Fresh (.prem s a b)) prs₁ prs₂ ∧
    SubstR Fresh (.exp (s ++ s') e' e'') ∧
    prs = prs₂ ++ [.if_ (.cmp (.poly .eq) e'' e)]

/-- The size of a rule, for `subst_ex`. -/
def szRul (K : ℕ) : Rul → ℕ | .mk qs epr => szPs K qs + szEp K epr

theorem rule_ex (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {K : ℕ} {r : Rul} (h : szRul K r < K) (s : Formal.Subst) :
    ∃ r', SubstR Fresh (.rule s r r') := by
  obtain ⟨qs, epr⟩ := r
  simp only [szRul] at h
  obtain ⟨qs', s', h1, hn⟩ := subst_ex hF K _ (.rPs qs) le_rfl (by simp only [Syn.sz]; omega) (capNames s)
  have hz := (size_keep (K := K) h1).1
  obtain ⟨qs'', hl, h2⟩ := all2_ex (R := fun a b => SubstR Fresh (.param s a b)) (xs := qs') fun p hp =>
    subst_ex hF K _ (.P p) le_rfl (by have := (sPs K).mem p hp; simp only [Syn.sz]; omega) s
  obtain ⟨epr', h3⟩ := subst_ex hF K _ (.Ep epr) le_rfl (by simp only [Syn.sz]; omega) (s ++ s')
  exact ⟨_, .rule h1 (noCap_of hn) hl h2 h3⟩

theorem ruleInst_of {x : Id} {t : Typ} {ruls : List Rul} (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {K : ℕ}
    (hd : lookupRel S x = some ⟨[], t, ruls⟩) (hK : ∀ r ∈ ruls, szRul K r < K) {r : Rul} (hr : r ∈ ruls)
    (h : InstOf Fresh Bi S r e prs) : RuleInst Fresh Bi S x [] e prs := by
  obtain ⟨qs, e', prs₀, s, prs₁, s', prs₂, e'', h1, h2⟩ := h
  classical
  obtain ⟨ruls', hl, hrs⟩ := all2_ex (R := fun a b => SubstR Fresh (.rule {} a b) ∧ (a = r → b = .mk qs (.mk e' prs₀)))
    (xs := ruls) fun a ha => by
      by_cases har : a = r
      · subst har; exact ⟨_, h1, fun _ => rfl⟩
      · obtain ⟨b, hb⟩ := rule_ex hF (hK a ha) {}; exact ⟨b, hb, fun h => absurd h har⟩
  obtain ⟨b, hb, -, hb'⟩ := all2_mem' hl hrs r hr
  exact ⟨[], t, ruls, {}, ruls', qs, e', prs₀, s, prs₁, s', prs₂, e'', hd, .argsForParams_nil, hl,
    fun i a b => (hrs i a b).1, hb' rfl ▸ hb, h2⟩

theorem ruleInst_inv {x : Id} {t : Typ} {ruls : List Rul} (hd : lookupRel S x = some ⟨[], t, ruls⟩)
    (h : RuleInst Fresh Bi S x [] e prs) : ∃ r ∈ ruls, InstOf Fresh Bi S r e prs := by
  obtain ⟨ps, t', ruls₀, s₀, ruls', qs, e', prs₀, s, prs₁, s', prs₂, e'', hd', ha, hl, hrs, hm, h2⟩ := h
  rw [hd] at hd'
  cases hd'
  cases ha
  obtain ⟨r, hr, hs⟩ := all2_mem hl hrs _ hm
  exact ⟨r, hr, qs, e', prs₀, s, prs₁, s', prs₂, e'', hs, h2⟩

end

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {c : Cert} {V : Scope}

/-- Every result that the IL rule `r` gives is given by some Maude rule. -/
def RuleComplete (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert)
    (V : Scope) (x : Id) (τ τ' : Typ) (g : Name) (r : Rul) : Prop :=
  ∀ v t v' prs, V x [v] → c.enc τ v t → IsVal v' → InstOf fr bi S r (.tup [v, v']) prs →
    (∀ p ∈ prs, PremOk fr bi S p) →
    ∃ q ∈ M.rls, ∃ σ σ' tv, Match M q.lhs (.app g [t]) σ ∧ RJ M E (.cond σ q.cond σ') ∧
      c.enc τ' v' tv ∧ EqStar M E (q.rhs.subst σ') tv

theorem rulesComplete_of {x : Id} {t : Typ} {ruls : List Rul} (hS : TameStore S)
    (hd : lookupRel S x = some ⟨[], t, ruls⟩) (h : ∀ r ∈ ruls, RuleComplete S M E fr bi c V x τ τ' g r) :
    RulesComplete S M E fr bi c V x τ τ' g := by
  intro v tm v' hv ht hrel hval
  obtain ⟨prs, hi, hok⟩ := relHolds_sound hS hrel
  obtain ⟨r, hr, hi⟩ := ruleInst_inv hd hi
  exact h r hr v tm v' prs hv ht hval hi hok

/-! ## Matching a request without variables -/

theorem ReqOp.arg {g R h : Name} {e a b : Term} (hg : ReqOp M g R h e) (hx : AxEq M (.app g [a]) (.app g [b])) :
    AxEq M a b := by
  obtain ⟨a', hp, hax⟩ := (hg.axEq hx).1.2 a .here
  rcases hp.app_inv with ⟨-, h⟩ | ⟨h, -⟩
  · cases h; exact hax
  · exact absurd h hg.gh

mutual
theorem vars_noVars : ∀ t : Term, noVars t = true → t.vars = []
  | .var .., h => by simp [noVars] at h
  | .const .., _ => by simp [Term.vars]
  | .app _ as, h => by simpa [Term.vars] using varsL_noVars as (by simpa [noVars] using h)
theorem varsL_noVars : ∀ ts : List Term, noVarsL ts = true → Term.varsL ts = []
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noVarsL, Bool.and_eq_true] at h
    simp [Term.varsL, vars_noVars t h.1, varsL_noVars ts h.2]
end

theorem match_closed {p t : Term} (hp : noVars p = true) (hx : AxEq M p t) : Match M p t [] := by
  refine ⟨⟨by simp [SubstOk], fun x => ?_⟩, by rw [subst_nil]; exact hx⟩
  simp [vars_noVars p hp]

/-! ## Rules without variables and premises -/

/-- `p` and `q` have a value and are represented by `P` and `Q`. -/
structure ClosedRule (S : Store) (R : Rep) (τ τ' : Typ) (g : Name) (p q : Exp) (P Q : Term) : Prop where
  ckp : Ck S p
  ckq : Ck S q
  encp : Enc R .own τ (chk p) P
  encq : Enc R .own τ' (chk q) Q
  vp : noVars P = true
  vq : noVars Q = true

theorem ck_isData {S : Store} {e : Exp} (h : Ck S e) : isData e = true := by
  induction h with
  | tup _ ih | list _ ih => simpa [isData, isDataL_iff] using ih
  | inj _ ih | injU _ _ _ ih | some _ ih => simpa [isData] using ih
  | _ => rfl

/-- A comparison of data that holds compares equal shapes. -/
theorem evalTrue_eq {a b : Exp} (h : EvalTrue fr bi S (.cmp (.poly .eq) a b)) (ha : isData a = true)
    (hb : isData b = true) : strip a = strip b := by
  have nofalse : ∀ e, EvalTrue fr bi S e → e ≠ .bool false := by
    intro e h
    induction h with
    | tt => simp
    | step h => rintro rfl; cases h
    | ren h _ ih => rintro rfl; cases h; exact ih rfl
  generalize he : Exp.cmp (.poly .eq) a b = e at h
  induction h generalizing a b with
  | tt => cases he
  | step h h' ih =>
    subst he
    cases h with
    | stepExp_CMP_EQ_true _ _ hs => exact sameVal_strip hs
    | stepExp_CMP_EQ_false => exact absurd rfl (nofalse _ h')
    | stepExp_CMP_ctx1 h =>
      obtain ⟨h1, h2⟩ := data_step h ha
      rw [← h2]; exact ih h1 hb rfl
    | stepExp_CMP_ctx2 h =>
      obtain ⟨h1, h2⟩ := data_step h hb
      rw [← h2]; exact ih ha h1 rfl
  | ren h _ ih =>
    subst he
    cases h with
    | exp_CMP h1 h2 =>
      obtain ⟨h3, h4⟩ := data_subst h1 ha
      obtain ⟨h5, h6⟩ := data_subst h2 hb
      rw [← h4, ← h6]; exact ih h3 h5 rfl

/-- The IL relation holds for the instance of a closed rule. -/
theorem relHolds_closed {x : Id} {t : Typ} {ruls : List Rul} {p q v w : Exp}
    (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {K : ℕ}
    (hd : lookupRel S x = some ⟨[], t, ruls⟩) (hK : ∀ r ∈ ruls, szRul K r < K)
    (hr : Rul.mk [] (.mk (.tup [p, q]) []) ∈ ruls) (hp : Ck S p) (hq : Ck S q) (hv : IsVal v) (hw : IsVal w)
    (h1 : SameVal (chk p) v) (h2 : SameVal (chk q) w) : RelHolds fr bi S x [] (.tup [v, w]) := by
  have hck : Ck S (.tup [p, q]) := .tup (by simpa using ⟨hp, hq⟩)
  have hsub := subst_expprems_nil (Fresh := fr) hck
  have hsub' : SubstR fr (.exp {} (.tup [p, q]) (.tup [p, q])) := ck_subst hck
  have hi : InstOf fr bi S (.mk [] (.mk (.tup [p, q]) [])) (.tup [v, w])
      [.if_ (.cmp (.poly .eq) (.tup [p, q]) (.tup [v, w]))] :=
    ⟨[], _, [], {}, [], {}, [], _, .rule .refreshParams_nil (noCap_nil _) rfl (fun _ h => by simp at h) hsub,
      .okSubst (as' := []) (ps' := []) (ss := []) rfl rfl rfl (fun _ h => by simp at h) (fun _ h => by simp at h)
        (fun _ h => by simp at h),
      ⟨by simp, by simp, by simp, by simp, by simp⟩, .refreshPrems_nil, rfl, fun _ h => by simp at h, hsub', rfl⟩
  refine relHolds_complete (ruleInst_of hF hd hK hr hi) fun pr hpr => ?_
  obtain rfl := List.mem_singleton.mp hpr
  refine premOk₀_if ?_
  refine reduce_trans (reduce_lift (fun e => .cmp (.poly .eq) e (.tup [v, w])) (fun h => .stepExp_CMP_ctx1 h)
    (ck_reduce hck)) (reduce_one ?_)
  refine .stepExp_CMP_EQ_true (ck_val hck) (.tup _ (by simpa using ⟨hv, hw⟩)) ?_
  refine strip_sameVal (ck_val hck) (.tup _ (by simpa using ⟨hv, hw⟩)) ?_
  simp [chk, chkL, strip, stripL, sameVal_strip h1, sameVal_strip h2]

variable {R : Rep}

theorem closed_sound {x : Id} {t : Typ} {ruls : List Rul} {p q : Exp} {P Q : Term} {st : Stmt} {Rq h : Name} {e : Term}
    (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {K : ℕ} (hen : EncOk S M E c) (hc : c.enc = Enc R .own)
    (hg : ReqOp M g Rq h e) (hd : lookupRel S x = some ⟨[], t, ruls⟩) (hK : ∀ r ∈ ruls, szRul K r < K)
    (hr : Rul.mk [] (.mk (.tup [p, q]) []) ∈ ruls) (hC : ClosedRule S R τ τ' g p q P Q)
    (hl : st.lhs = .app g [P]) (hrh : st.rhs = Q) (hcd : st.cond = []) :
    RuleSound S M E fr bi c V x τ τ' g st := by
  intro v tm σ σ' _ ht hm _
  have hx := hm.2
  rw [hl, subst_noVars σ _ (by simp [noVars, noVarsL, hC.vp])] at hx
  have h1 : SameVal (chk p) v := hen.inj (by rw [hc]; exact hC.encp) ht (ReqOp.arg hg hx)
  refine ⟨chk q, Q, by rw [hc]; exact hC.encq, by rw [hrh, subst_noVars σ' _ hC.vq]; exact .ax .refl, ?_⟩
  intro w hs hw
  exact relHolds_closed hF hd hK hr hC.ckp hC.ckq (hen.val ht) hw h1 hs

theorem closed_complete {x : Id} {p q : Exp} {P Q : Term} {st : Stmt}
    (hen : EncOk S M E c) (hc : c.enc = Enc R .own) (hC : ClosedRule S R τ τ' g p q P Q) (hst : st ∈ M.rls)
    (hl : st.lhs = .app g [P]) (hrh : st.rhs = Q) (hcd : st.cond = []) :
    RuleComplete S M E fr bi c V x τ τ' g (.mk [] (.mk (.tup [p, q]) [])) := by
  intro v tm v' prs _ ht hv' hi hok
  obtain ⟨qs, e', prs₀, s, prs₁, s', prs₂, e'', h1, -, -, h3, h4, h5, h6, rfl⟩ := hi
  have hdt : isData (.tup [p, q]) = true := ck_isData (S := S) (.tup (by simpa using ⟨hC.ckp, hC.ckq⟩))
  cases h1 with
  | rule _ _ _ _ h1 => cases h1 with
    | expprems _ h1 _ _ =>
      obtain ⟨d1, s1⟩ := data_subst h1 hdt
      obtain ⟨d2, s2⟩ := data_subst h6 d1
      have hv := hen.val ht
      have hvv : IsVal (.tup [v, v']) := .tup _ (by simpa using ⟨hv, hv'⟩)
      have hs := evalTrue_eq (premOk_if (hok _ (by simp))) d2 (isVal_data hvv)
      rw [s2, s1] at hs
      simp only [strip, stripL, Exp.tup.injEq, List.cons.injEq, and_true] at hs
      have e1 : SameVal (chk p) v := strip_sameVal (ck_val hC.ckp) hv (by rw [ck_strip hC.ckp]; exact hs.1)
      have e2 : SameVal (chk q) v' := strip_sameVal (ck_val hC.ckq) hv' (by rw [ck_strip hC.ckq]; exact hs.2)
      have hP : c.enc τ (chk p) P := by rw [hc]; exact hC.encp
      refine ⟨st, hst, [], [], Q, ?_, by rw [hcd]; exact .cond_nil, by rw [hc]; exact enc_sameVal hC.encq e2,
        by rw [hrh, subst_nil]; exact .ax .refl⟩
      rw [hl]
      exact match_closed (by simp [noVars, noVarsL, hC.vp]) (.cong (xs := []) (ys := []) (hen.fn e1 hP ht))

/-! ## The test -/

/-- The IL rule `r` has no variables and no premises, and the Maude rule `st` is its translation. -/
def closedB (S : Store) (R : Rep) (τ τ' : Typ) (g : Name) (r : Rul) (st : Stmt) : Bool :=
  match r with
  | .mk [] (.mk (.tup [p, q]) []) =>
    match encOwn R 1000 τ (chk p), encOwn R 1000 τ' (chk q) with
    | some P, some Q => ckB S p && ckB S q && noVars P && noVars Q && tEq st.lhs (.app g [P]) && tEq st.rhs Q &&
        st.cond.isEmpty
    | _, _ => false
  | _ => false

theorem closedB_sound {r : Rul} {st : Stmt} (h : closedB S R τ τ' g r st = true) :
    ∃ p q P Q, r = .mk [] (.mk (.tup [p, q]) []) ∧ ClosedRule S R τ τ' g p q P Q ∧
      st.lhs = .app g [P] ∧ st.rhs = Q ∧ st.cond = [] := by
  unfold closedB at h
  split at h
  · rename_i p q
    split at h
    · rename_i P Q hP hQ
      simp only [Bool.and_eq_true, tEq_iff, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      exact ⟨p, q, P, Q, rfl, ⟨ckB_sound _ h1, ckB_sound _ h2, encOwn_sound _ hP, encOwn_sound _ hQ, h3, h4⟩, h5, h6, h7⟩
    · cases h
  · cases h

/-- **A rule that passes the test is translated correctly**, in both directions. `hK`: the rules
of the relation have no `NOT` premise (`szRul` of a `NOT` is `K`). -/
theorem closedB_correct {x : Id} {t : Typ} {ruls : List Rul} {r : Rul} {st : Stmt} {Rq h rs : Name} {e : Term}
    (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {K : ℕ} (hen : EncOk S M E c) (hc : c.enc = Enc R .own)
    (hg : reqB M g Rq h e rs = true) (hd : lookupRel S x = some ⟨[], t, ruls⟩) (hK : ∀ r ∈ ruls, szRul K r < K)
    (hr : r ∈ ruls) (hst : st ∈ M.rls) (hb : closedB S R τ τ' g r st = true) :
    RuleSound S M E fr bi c V x τ τ' g st ∧ RuleComplete S M E fr bi c V x τ τ' g r := by
  obtain ⟨p, q, P, Q, rfl, hC, h1, h2, h3⟩ := closedB_sound hb
  exact ⟨closed_sound hF hen hc (reqB_sound hg).1 hd hK hr hC h1 h2 h3, closed_complete hen hc hC hst h1 h2 h3⟩

/-- A bound for `hK`, tested on the real relations. -/
def sizeB (K : ℕ) (ruls : List Rul) : Bool := ruls.all fun r => decide (szRul K r < K)

theorem sizeB_sound {K : ℕ} {ruls : List Rul} (h : sizeB K ruls = true) : ∀ r ∈ ruls, szRul K r < K := by
  simpa [sizeB] using h

end

end Goal
