import Spec2MaudeLean.FunLf

/-!
# Selecting elements: the call has a result (step H7 of `PLAN.md`)

`lf_complete`: `f(vs)` evaluates to `LF m vs` (the clauses of `FunLf.lean`). The derivation skips the clauses that do not
match and guesses the variables of the first one that does.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

variable (Fresh Bi S) in
/-- `e` has a value of the shape `w`. -/
def HasR (w e : Exp) : Prop := ∃ r, Red Fresh Bi S e r ∧ strip r = w

theorem HasR.step (h : Holds Fresh Bi (.stepExp S e (some e'))) (h' : HasR Fresh Bi S w e') : HasR Fresh Bi S w e := by
  obtain ⟨r, h1, h2⟩ := h'; exact ⟨r, h1.of (reduce_one h), h2⟩
theorem HasR.red (h : Holds Fresh Bi (.reduceExp S e (some e'))) (h' : HasR Fresh Bi S w e') : HasR Fresh Bi S w e := by
  obtain ⟨r, h1, h2⟩ := h'; exact ⟨r, h1.of h, h2⟩

theorem all2_one {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) : All2 R [a] [b] := by
  intro i h₁ h₂; simp at h₁; subst h₁; exact h

/-! ## Lists `x*` -/

/-- The instance `x* <- a`. -/
def xsI (z : Id) (t : Typ) (a : Exp) : Exp := .iter (.var z) .star [.mk z t a]

theorem xs_red (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (z : Id) (t : Typ) (us : List Exp) : Holds Fresh Bi (.reduceExp S (xsI z t (.list us)) (some (.list us))) := by
  obtain ⟨i, hi, hz⟩ := hF [z]
  have hz : i ≠ z := by simpa using hz
  refine .reduceExp_step (.stepExp_ITER_STAR (ls := [us]) (l₀ := us) rfl (fun i a b => by simp at a; subst a; rfl) rfl rfl hi (by simpa [ExpPull.x] using hz)) ?_
  refine reduce_one (.stepExp_ITER_SUP_good (ls := [us]) (res := us) rfl (fun i a b => by simp at a; subst a; rfl) (transpose_cols us) rfl fun j a b => ?_)
  simp only [List.getElem_map]
  have hl : Last ([(z, us[j])] ++ [(i, Exp.num (.nat j))]) z us[j] := Last.append_left .single (by simpa using Ne.symm hz)
  exact .exp_VAR_subst hl.mem hl

theorem xs_sub {s : Subst} {z z₁ : Id} {t : Typ} {a a' : Exp} (hz : Fresh z₁) (ht : TyOk S t) (hs : s.typ = []) (hc : ∀ x, (x, Exp.var z₁) ∉ s.exp) (ha : SubstR Fresh (.exp s a a')) :
    SubstR Fresh (.exp s (xsI z t a) (xsI z₁ t a')) := by
  refine .exp_ITER (it' := .star) (eps' := [.mk z₁ t a]) (s' := {}) (s'' := { exp := [(z, .var z₁)] }) ⟨rfl, rfl⟩ ?_ (by simp [iterVars]) (by simpa [iterVars, ExpPull.x] using hc) ?_ .iter_STAR rfl ?_
  · exact ⟨[{ exp := [(z, .var z₁)] }], rfl, rfl, fun i a b c => by simp at a; subst a; exact ⟨z₁, ⟨hz, rfl⟩, rfl⟩, by simp [composesubsts]; rfl⟩
  · have : Last ((s ++ ({} : Subst) ++ ({ exp := [(z, .var z₁)] } : Subst)).exp) z (.var z₁) := Last.append_right (l := (s ++ ({} : Subst)).exp) .single
    exact .exp_VAR_subst this.mem this
  · intro i a b; simp at a; subst a; exact .exppull (tyOk_subst ht hs) ha

theorem call1_sub {s : Subst} {f : Id} {a a' : Exp} (hs : s.fun_ = []) (h : SubstR Fresh (.exp s a a')) : SubstR Fresh (.exp s (.call f [.exp a]) (.call f [.exp a'])) :=
  .exp_CALL (.inr ⟨by simp [hs], rfl⟩) rfl (fun i a b => by simp at a; subst a; exact .arg_EXP h)
theorem list1_sub {s : Subst} {a a' : Exp} (h : SubstR Fresh (.exp s a a')) : SubstR Fresh (.exp s (.list [a]) (.list [a'])) :=
  .exp_LIST rfl (fun i a b => by simp at a; subst a; exact h)

/-! ## Removing equal arguments -/

/-- `B` holds for the renamings of a body. -/
structure RnB (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (w : Exp) (B : Exp → Prop) : Prop where
  ex : ∀ e, B e → ∃ e', SubstR Fresh (.exp {} e e') ∧ B e'
  rd : ∀ e, B e → HasR Fresh Bi S w e

theorem epr_nil {e e' : Exp} (h : SubstR Fresh (.exp {} e e')) : SubstR Fresh (.expprems {} (.mk e []) (.mk e' [])) :=
  .expprems .refreshPrems_nil (by rw [show ({} : Subst) ++ ({} : Subst) = {} from rfl]; exact h) rfl (fun _ h => by simp at h)

theorem match_elim {B : Exp → Prop} (hB : RnB Fresh Bi S w B) : ∀ (n : ℕ) (vs qs : List Exp) (cls : List Clause) (e : Exp), vs.length = n → vs.length = qs.length →
    (∀ i (h₁ : i < vs.length) (h₂ : i < qs.length), SameVal vs[i] qs[i]) → (∀ v ∈ vs, IsVal v) → (∀ q ∈ qs, IsVal q) → B e →
    HasR Fresh Bi S w (.match_ (vs.map .exp) (.mk [] (qs.map .exp) (.mk e []) :: cls))
  | 0, vs, qs, cls, e, hn, hl, _, _, _, he => by
    obtain rfl := List.length_eq_zero_iff.mp hn
    obtain rfl := List.length_eq_zero_iff.mp (hl.symm.trans hn)
    exact .step .stepExp_MATCH_true (hB.rd e he)
  | n + 1, vs, qs, cls, e, hn, hl, hs, hv, hq, he => by
    obtain ⟨vs', v, rfl⟩ := concat_of_ne_nil (List.ne_nil_of_length_eq_add_one hn)
    obtain ⟨qs', q, rfl⟩ := concat_of_ne_nil (List.ne_nil_of_length_eq_add_one (hl.symm.trans hn))
    obtain ⟨e', h1, h2⟩ := hB.ex e he
    have hl' : vs'.length = qs'.length := by simpa using hl
    have hsv : SameVal v q := by
      have := hs vs'.length (by simp) (by simp [hl'])
      simpa [List.getElem_append_right, hl'] using this
    have hin : Holds Fresh Bi (.stepArgmatch S [] [(.exp v, .exp q)] {} [] (some [])) := by
      have := Holds.stepArgmatch_EXP_exp (Fresh := Fresh) (Bi := Bi) (S := S) (qs := []) (ems := [])
        (Holds.stepExpmatch_plain (.stepExpmatchPlain_eq (hv v (by simp)) (hq q (by simp)) hsv))
      simpa using this
    have hzip : ((vs' ++ [v]).map Arg.exp).zip ((qs' ++ [q]).map Arg.exp) = (vs'.map Arg.exp).zip (qs'.map Arg.exp) ++ [(.exp v, .exp q)] := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact zip_concat (by simpa using hl')
    have h₁ : Holds Fresh Bi (.stepArgmatch S [] (((vs' ++ [v]).map Arg.exp).zip ((qs' ++ [q]).map Arg.exp)) {} [] (some ((vs'.map Arg.exp).zip (qs'.map Arg.exp)))) := by
      rw [hzip]
      have := Holds.stepArgmatch_ctx (qs₁ := []) (qs₂ := []) (qs₂' := []) (ams₂ := []) (ams₂' := [])
        (ams₁ := (vs'.map Arg.exp).zip (qs'.map Arg.exp)) hin (fun _ h => by simp at h) rfl (fun _ h => by simp at h) rfl
        (fun _ h => by simp at h) (fun _ h => by simp at h)
      simpa using this
    have hstep := Holds.stepExp_MATCH_match (cls := cls) (epr := .mk e []) (by simpa using hl) h₁ (epr_nil h1)
    have hfst : ((vs'.map Arg.exp).zip (qs'.map Arg.exp)).map (·.1) = vs'.map Arg.exp := List.map_fst_zip (by simp [hl'])
    have hsnd : ((vs'.map Arg.exp).zip (qs'.map Arg.exp)).map (·.2) = qs'.map Arg.exp := List.map_snd_zip (by simp [hl'])
    rw [hfst, hsnd] at hstep
    refine .step hstep (match_elim hB n vs' qs' _ e' (by simpa using hn) hl' (fun i h₁ h₂ => ?_) (fun x hx => hv x (by simp [hx])) (fun x hx => hq x (by simp [hx])) h2)
    have := hs i (by simp; omega) (by simp; omega)
    simpa [List.getElem_append_left, h₁, h₂] using this

/-- One argument, and the premise `otherwise`. -/
theorem match_else {B : Exp → Prop} (hB : RnB Fresh Bi S w B) {v q e : Exp} {cls : List Clause} (hs : SameVal v q) (hv : IsVal v) (hq : IsVal q) (he : B e) :
    HasR Fresh Bi S w (.match_ [.exp v] (.mk [] [.exp q] (.mk e [.else_]) :: cls)) := by
  obtain ⟨e₁, h1, b1⟩ := hB.ex e he
  obtain ⟨e₂, h2, b2⟩ := hB.ex e₁ b1
  obtain ⟨e₃, h3, b3⟩ := hB.ex e₂ b2
  have hin : Holds Fresh Bi (.stepArgmatch S [] [(.exp v, .exp q)] {} [] (some [])) := by
    have := Holds.stepArgmatch_EXP_exp (Fresh := Fresh) (Bi := Bi) (S := S) (qs := []) (ems := []) (Holds.stepExpmatch_plain (.stepExpmatchPlain_eq hv hq hs))
    simpa using this
  have hE : SubstR Fresh (.expprems {} (.mk e [.else_]) (.mk e₁ [.else_])) :=
    .expprems (prs' := [.else_]) (s' := {} ++ {}) (.refreshPrems_cons .refreshPrem_ELSE rfl (fun _ h => by simp at h) .refreshPrems_nil) h1 rfl
      (fun i a b => by simp at a; subst a; exact .prem_ELSE)
  refine .step (Holds.stepExp_MATCH_match (as := [.exp v]) (as' := [.exp q]) rfl hin hE) ?_
  refine .step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) .stepPrems_ELSE .refreshPrems_nil rfl (fun _ h => by simp at h) h2)) ?_
  refine .step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) .stepPrems_IF_true .refreshPrems_nil rfl (fun _ h => by simp at h) h3)) ?_
  exact .step .stepExp_MATCH_true (hB.rd e₃ b3)

/-! ## The clauses -/

theorem vals_two {x₁ x₂ : Id} {t₁ t₂ : Typ} {η : Id → Exp} (hne : x₁ ≠ x₂) : Last (vals [(x₁, t₁), (x₂, t₂)] η).exp x₁ (η x₁) ∧ Last (vals [(x₁, t₁), (x₂, t₂)] η).exp x₂ (η x₂) :=
  ⟨.nodup (by simpa [vals] using hne) (by simp [vals]), .nodup (by simpa [vals] using hne) (by simp [vals])⟩

theorem red_cat {us : List Exp} {a b : Exp} (ha : Holds Fresh Bi (.reduceExp S a (some (.list [u])))) (hb : Holds Fresh Bi (.reduceExp S b (some (.list us)))) :
    Holds Fresh Bi (.reduceExp S (.cat a b) (some (.list (u :: us)))) := by
  refine reduce_trans (reduce_lift (fun e => .cat e b) (fun h => .stepExp_CAT_ctx1 h) ha) ?_
  refine reduce_trans (reduce_lift (fun e => .cat _ e) (fun h => .stepExp_CAT_ctx2 h) hb) ?_
  exact reduce_one .stepExp_CAT_list

/-- The names that a guessed value must not contain. -/
theorem not_var {v : Exp} (hv : IsVal v) (z : Id) : v ≠ .var z := by rintro rfl; cases hv

/-- Guessing the variables of the clause. -/
theorem guess_two {x₁ x₂ : Id} {t₁ t₂ : Typ} {η : Id → Exp} {v P P' q b b' w : Exp} {prs prs' : List Prem} {rest : List Clause} (hne : x₁ ≠ x₂) (ht₁ : TyOk S t₁) (ht₂ : TyOk S t₂)
    (hη₁ : VarOk Fresh Bi S t₁ (η x₁)) (hη₂ : VarOk Fresh Bi S t₂ (η x₂)) (hP : SubstR Fresh (.exp (vals [(x₁, t₁), (x₂, t₂)] η) P P'))
    (hb : SubstR Fresh (.expprems (vals [(x₁, t₁), (x₂, t₂)] η) (.mk b prs) (.mk b' prs'))) (hr : Holds Fresh Bi (.reduceExp S P' (some q))) (hv : IsVal v) (hq : IsVal q) (hs : SameVal v q)
    (hpr : Holds Fresh Bi (.reducePrems S prs' (some []))) (h : HasR Fresh Bi S w (.match_ [.exp v] [.mk [] [.exp q] (.mk b' prs')])) :
    HasR Fresh Bi S w (.match_ [.exp v] (.mk [.exp x₁ t₁, .exp x₂ t₂] [.exp P] (.mk b prs) :: rest)) := by
  have hn : ([(x₁, t₁), (x₂, t₂)].map (·.1)).Nodup := by simpa using hne
  have ht : ∀ q ∈ [(x₁, t₁), (x₂, t₂)], TyOk S q.2 := by simpa using ⟨ht₁, ht₂⟩
  have hη : ∀ q ∈ [(x₁, t₁), (x₂, t₂)], VarOk Fresh Bi S q.2 (η q.1) := by simpa using ⟨hη₁, hη₂⟩
  have hQ : ∀ {y t}, Param.exp y t ∈ [Param.exp x₁ t₁, .exp x₂ t₂] → (y, t) ∈ [(x₁, t₁), (x₂, t₂)] := by intro y t h; simpa using h
  refine .step (.stepExp_MATCH_guess (s := vals [(x₁, t₁), (x₂, t₂)] η) (as'' := [.exp P']) (bs := [.exp v]) (bs' := [.exp q]) (vals_ok hn ht hη) ?_ ?_ ?_ ⟨by simp [vals], by simp [vals], by simp [vals]⟩ rfl
    (fun i a c => by simp at a; subst a; exact .arg_EXP hP) hb ⟨rfl, rfl⟩ (fun i a c => by simp at a; subst a; exact .reduceArg_refl) (fun i a c => by simp at a; subst a; exact reduce_argE hr)
    (fun i a c => by simp at a; subst a; exact ⟨hv, hq, hs⟩) hpr (by simp)) ?_
  · intro y a h
    obtain ⟨h1, rfl⟩ := vals_mem.mp h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
    exact ⟨(hη q hq).1, q.2, List.mem_map_of_mem (f := fun q : Id × Typ => Param.exp q.1 q.2) hq⟩
  · simpa [vals, Function.comp_def] using hn
  · intro y a t h h'
    obtain ⟨-, rfl⟩ := vals_mem.mp h
    exact ⟨t, tyOk_subst (ht _ (hQ h')) rfl, (hη _ (hQ h')).2.2.1⟩
  · refine .red ?_ h
    refine reduce_lift (fun e => .match_ [.exp v] [.mk [] [.exp e] (.mk b' prs')]) (fun h => ?_) hr
    exact .stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx2 (n := 0) rfl (.stepArg_EXP_ctx h))

/-- What is asked of the elements of a list. -/
structure ElOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (τp τe : Typ) (m : Mixop) (vs : List Exp) : Prop where
  el : ∀ v ∈ vs, VarOk Fresh Bi S τe v
  cs : ∀ v ∈ vs, ∃ t m' u, v = .inj t m' u (some trueqpr)
  pay : ∀ t u q, .inj t m u q ∈ vs → VarOk Fresh Bi S τp u
  tl : ∀ us, us <:+ vs → VarOk Fresh Bi S (.iter τe .star) (.list us)

theorem ElOk.tail (h : ElOk Fresh Bi S τp τe m (v :: us)) : ElOk Fresh Bi S τp τe m us :=
  ⟨fun v hv => h.el v (.tail _ hv), fun v hv => h.cs v (.tail _ hv), fun t u q hv => h.pay t u q (.tail _ hv), fun us' hu => h.tl us' (hu.trans (List.suffix_cons _ _))⟩

section
variable (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {f : Id} {τp τe : Typ} {y : Id} {m : Mixop} {us : List Exp} {w : Exp}
include hF

/-- The call for the rest. -/
theorem rn_call (hte : TyOk S τe) (hcl : Cl Fresh (.list us)) (h : HasR Fresh Bi S w (.call f [.exp (.list us)])) :
    RnB Fresh Bi S w (fun e => ∃ z, e = .call f [.exp (xsI z τe (.list us))]) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨z₁, hz, -⟩ := hF []
    exact ⟨_, call1_sub rfl (xs_sub hz hte rfl (by simp) hcl), z₁, rfl⟩
  · rintro _ ⟨z, rfl⟩
    refine .red (reduce_lift (fun e => .call f [.exp e]) (fun h => ?_) (xs_red hF z τe us)) h
    exact .stepExp_CALL_ctx (n := 0) rfl (.stepArg_EXP_ctx h)

/-- The body of the second clause. -/
theorem rn_cat {u : Exp} {ws : List Exp} (hte : TyOk S τe) (hcl : Cl Fresh (.list us)) (hu : IsVal u) (hcu : Cl Fresh u) (h : HasR Fresh Bi S (.list ws) (.call f [.exp (.list us)])) :
    RnB Fresh Bi S (.list (strip u :: ws)) (fun e => ∃ z, e = .cat (.list [u]) (.call f [.exp (xsI z τe (.list us))])) := by
  have h0 := rn_call hF hte hcl h
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨e', h1, z', rfl⟩ := h0.ex _ ⟨z, rfl⟩
    exact ⟨_, .exp_CAT (list1_sub hcu) h1, z', rfl⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := h0.rd _ ⟨z, rfl⟩
    obtain ⟨rs, rfl, h4⟩ := strip_list_inv h3
    refine ⟨.list (u :: rs), ⟨.list _ ?_, red_cat .reduceExp_refl h2⟩, by simp [strip, stripL_eq, h4]⟩
    cases h1 with | list _ h1 => simpa using ⟨hu, h1⟩

/-- The second clause applies. -/
theorem clB_run {n : Names} {tcs : List TypCase} {t t' : Typ} {q : Option QuantPrems} {u : Exp} {ws : List Exp} {rest : List Clause} (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : .mk m (.mk t' trueqpr) ∈ tcs) (hne : n.p ≠ n.xs)
    (htp : TyOk S τp) (hte : TyOk S τe) (hE : ElOk Fresh Bi S τp τe m (.inj t m u q :: us)) (h : HasR Fresh Bi S (.list ws) (.call f [.exp (.list us)])) :
    HasR Fresh Bi S (.list (strip u :: ws)) (.match_ [.exp (.list (.inj t m u q :: us))] (clB f n.p n.xs n.z n.z' τp τe y m :: rest)) := by
  have hu := hE.pay t u q (.head _)
  have hus := hE.tl us (List.suffix_cons _ _)
  have hvs := hE.tl _ (List.suffix_refl _)
  have hq : q = some trueqpr := by obtain ⟨_, _, _, h⟩ := hE.cs _ (.head _); cases h; rfl
  subst hq
  let η : Id → Exp := fun x => if x = n.p then u else .list us
  have e1 : η n.p = u := by simp [η]
  have e2 : η n.xs = .list us := by simp [η, Ne.symm hne]
  obtain ⟨l1, l2⟩ := vals_two (t₁ := τp) (t₂ := .iter τe .star) (η := η) hne
  rw [e1] at l1; rw [e2] at l2
  obtain ⟨z₁, hz₁, -⟩ := hF []
  have hnv : ∀ x, (x, Exp.var z₁) ∉ (vals [(n.p, τp), (n.xs, .iter τe .star)] η).exp := by
    intro x h; obtain ⟨-, h⟩ := vals_mem.mp h
    simp only [η] at h; split at h
    · exact not_var hu.1 _ h.symm
    · cases h
  have hxs : SubstR Fresh (.exp (vals [(n.p, τp), (n.xs, .iter τe .star)] η) (.var n.xs) (.list us)) := .exp_VAR_subst l2.mem l2
  have hpp : SubstR Fresh (.exp (vals [(n.p, τp), (n.xs, .iter τe .star)] η) (.var n.p) u) := .exp_VAR_subst l1.mem l1
  have hvv : IsVal (.list (.inj (.var y []) m u (some trueqpr) :: us)) := by
    cases hus.1 with | list _ h => exact .list _ (by simpa using ⟨.inj _ _ _ hu.1, h⟩)
  refine guess_two (η := η) (P' := .cat (.list [.inj (.var y []) m u (some trueqpr)]) (xsI z₁ τe (.list us))) (b' := .cat (.list [u]) (.call f [.exp (xsI z₁ τe (.list us))])) (prs' := []) hne htp (.iter (by simp) hte) (by rw [e1]; exact hu) (by rw [e2]; exact hus)
    ?_ ?_ (red_cat (us := us) (u := .inj (.var y []) m u (some trueqpr)) ?_ (xs_red hF z₁ τe us)) hvs.1 hvv (strip_sameVal hvs.1 hvv (by simp [strip, stripL])) .reducePrems_refl ?_
  · refine .exp_CAT (list1_sub (.exp_INJ (subst_var_nil' _ rfl _) hpp rfl (fun a b h h' => by cases h; cases h'; exact subst_trueqpr _))) (xs_sub hz₁ hte rfl hnv hxs)
  · refine .expprems .refreshPrems_nil (by rw [subst_app_nil']; exact .exp_CAT (list1_sub hpp) (call1_sub rfl (xs_sub hz₁ hte rfl hnv hxs))) rfl (fun _ h => by simp at h)
  · exact .reduceExp_refl
  · exact match_elim (rn_cat hF hte hus.2.2.2 hu.1 hu.2.2.2 h) 1 [_] [_] [] _ rfl rfl (fun i a b => by simp at a; subst a; exact strip_sameVal hvs.1 hvv (by simp [strip, stripL])) (by simpa using hvs.1) (by simpa using hvv) ⟨z₁, rfl⟩

/-- The third clause applies. -/
theorem clC_run {e ys z z' : Id} {v : Exp} {rest : List Clause} (hne : e ≠ ys) (hte : TyOk S τe) (hE : ElOk Fresh Bi S τp τe m (v :: us)) (h : HasR Fresh Bi S w (.call f [.exp (.list us)])) :
    HasR Fresh Bi S w (.match_ [.exp (.list (v :: us))] (clC f e ys z z' τe :: rest)) := by
  have hv := hE.el v (.head _)
  have hus := hE.tl us (List.suffix_cons _ _)
  have hvs := hE.tl _ (List.suffix_refl _)
  let η : Id → Exp := fun x => if x = e then v else .list us
  have e1 : η e = v := by simp [η]
  have e2 : η ys = .list us := by simp [η, Ne.symm hne]
  obtain ⟨l1, l2⟩ := vals_two (t₁ := τe) (t₂ := .iter τe .star) (η := η) hne
  rw [e1] at l1; rw [e2] at l2
  obtain ⟨z₁, hz₁, -⟩ := hF []
  have hnv : ∀ x, (x, Exp.var z₁) ∉ (vals [(e, τe), (ys, .iter τe .star)] η).exp := by
    intro x h; obtain ⟨-, h⟩ := vals_mem.mp h
    simp only [η] at h; split at h
    · exact not_var hv.1 _ h.symm
    · cases h
  have hxs : SubstR Fresh (.exp (vals [(e, τe), (ys, .iter τe .star)] η) (.var ys) (.list us)) := .exp_VAR_subst l2.mem l2
  refine guess_two (η := η) (P' := .cat (.list [v]) (xsI z₁ τe (.list us))) (b' := .call f [.exp (xsI z₁ τe (.list us))]) (prs' := [.else_]) hne hte (.iter (by simp) hte) (by rw [e1]; exact hv) (by rw [e2]; exact hus)
    ?_ ?_ (red_cat .reduceExp_refl (xs_red hF z₁ τe us)) hvs.1 hvs.1 (strip_sameVal hvs.1 hvs.1 rfl) ?_ ?_
  · exact .exp_CAT (list1_sub (.exp_VAR_subst l1.mem l1)) (xs_sub hz₁ hte rfl hnv hxs)
  · refine .expprems (prs' := [.else_]) (s' := {} ++ {}) (.refreshPrems_cons .refreshPrem_ELSE rfl (fun _ h => by simp at h) .refreshPrems_nil) ?_ rfl (fun i a b => by simp at a; subst a; exact .prem_ELSE)
    rw [show (({} : Subst) ++ ({} : Subst)) = {} from rfl, subst_app_nil']
    exact call1_sub rfl (xs_sub hz₁ hte rfl hnv hxs)
  · exact .reducePrems_step .stepPrems_ELSE (.reducePrems_step .stepPrems_IF_true .reducePrems_refl)
  · exact match_else (rn_call hF hte hus.2.2.2 h) (strip_sameVal hvs.1 hvs.1 rfl) hvs.1 hvs.1 ⟨z₁, rfl⟩

end

/-! ## Skipping the second clause -/

section
variable (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {f : Id} {τp τe : Typ} {y : Id} {m m' : Mixop} {us : List Exp} {w u v : Exp}
include hF

theorem clC_sub {e ys z z' : Id} (hte : TyOk S τe) (hne : e ≠ ys) : ∃ e' ys' z₁ z₂, e' ≠ ys' ∧ SubstR Fresh (.clause {} (clC f e ys z z' τe) (clC f e' ys' z₁ z₂ τe)) := by
  obtain ⟨e', he, -⟩ := hF []
  obtain ⟨ys', hy, hn⟩ := hF [e']
  obtain ⟨z₁, hz, hn'⟩ := hF [e', ys']
  simp at hn hn'
  refine ⟨e', ys', z₁, z₁, Ne.symm hn, ?_⟩
  have hti : TyOk S (.iter τe .star) := .iter (by simp) hte
  let s : Subst := ({ exp := [(e, .var e')] } : Subst) ++ (({ exp := [(ys, .var ys')] } : Subst) ++ {})
  have hsx : s.exp = [(e, .var e'), (ys, .var ys')] := rfl
  have he' : SubstR Fresh (.exp s (.var e) (.var e')) := .exp_VAR_subst (by simp [hsx]) (.nodup (by simpa [hsx] using hne) (by simp [hsx]))
  have hy' : SubstR Fresh (.exp s (.var ys) (.var ys')) := .exp_VAR_subst (by simp [hsx]) (.nodup (by simpa [hsx] using hne) (by simp [hsx]))
  have hc : ∀ x, (x, Exp.var z₁) ∉ s.exp := by
    intro x h; rw [hsx] at h; simp only [List.mem_cons, Prod.mk.injEq, Exp.var.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩; exacts [hn'.1 h, hn'.2 h]
  refine .clause (qs' := [.exp e' τe, .exp ys' (.iter τe .star)]) (s' := s) ?_ (fun q _ => ⟨by simp, by simp⟩) rfl ?_ rfl ?_ ?_
  · refine .refreshParams_cons (qs := [.exp ys (.iter τe .star)]) ⟨e', ⟨he, rfl⟩, rfl⟩ (by simpa [Param.name] using Ne.symm hn) rfl ?_ (.refreshParams_cons (qs := []) ⟨ys', ⟨hy, rfl⟩, rfl⟩ (by simp) rfl (fun _ h => by simp at h) .refreshParams_nil)
    intro i a b; simp at a; subst a; exact .param_EXP (tyOk_subst hti rfl)
  · intro i a b
    match i, a with
    | 0, _ => exact .param_EXP (tyOk_subst hte rfl)
    | 1, _ => exact .param_EXP (tyOk_subst hti rfl)
  · intro i a b; simp at a; subst a
    exact .arg_EXP (.exp_CAT (list1_sub he') (xs_sub hz hte rfl hc hy'))
  · refine .expprems (prs' := [.else_]) (s' := {} ++ {}) (.refreshPrems_cons .refreshPrem_ELSE rfl (fun _ h => by simp at h) .refreshPrems_nil) ?_ rfl (fun i a b => by simp at a; subst a; exact .prem_ELSE)
    exact call1_sub rfl (xs_sub hz hte rfl hc hy')

theorem skipB {n : Names} {t : Typ} {e ys z z' : Id} (hmm : m' ≠ m) (hne : e ≠ ys) (hte : TyOk S τe) (hE : ElOk Fresh Bi S τp τe m (.inj t m' u (some trueqpr) :: us))
    (h : ∀ e ys z z', e ≠ ys → HasR Fresh Bi S w (.match_ [.exp (.list (.inj t m' u (some trueqpr) :: us))] [clC f e ys z z' τe])) :
    HasR Fresh Bi S w (.match_ [.exp (.list (.inj t m' u (some trueqpr) :: us))] [clB f n.p n.xs n.z n.z' τp τe y m, clC f e ys z z' τe]) := by
  have hv := hE.el _ (.head _)
  have hus := hE.tl us (List.suffix_cons _ _)
  have hvs := hE.tl _ (List.suffix_refl _)
  generalize hV : Exp.inj t m' u (some trueqpr) = v at *
  have hl1 : IsVal (.list [v]) := .list _ (by simpa using hv.1)
  -- the bodies of the copies
  have B0 : RnB Fresh Bi S w (fun x => ∃ e ys z z', e ≠ ys ∧ x = .match_ [.exp (.list (v :: us))] [clC f e ys z z' τe]) := by
    refine ⟨?_, fun x ⟨e, ys, z, z', h1, h2⟩ => h2 ▸ h e ys z z' h1⟩
    rintro _ ⟨e, ys, z, z', h1, rfl⟩
    obtain ⟨e', ys', z₁, z₂, h2, h3⟩ := clC_sub (S := S) hF (f := f) (z := z) (z' := z') hte h1
    exact ⟨.match_ [.exp (.list (v :: us))] [clC f e' ys' z₁ z₂ τe], .exp_MATCH rfl (fun i a b => by simp at a; subst a; exact .arg_EXP hvs.2.2.2) rfl (all2_one h3), _, _, _, _, h2, rfl⟩
  have B1 : RnB Fresh Bi S w (fun x => ∃ e₀, (∃ e ys z z', e ≠ ys ∧ e₀ = .match_ [.exp (.list (v :: us))] [clC f e ys z z' τe]) ∧
      x = .match_ [.exp (.list [v]), .exp (.list us)] [.mk [] [.exp (.list [v]), .exp (.list us)] (.mk e₀ [])]) := by
    have hA : ∀ i (h₁ : i < [Arg.exp (.list [v]), .exp (.list us)].length) (h₂ : i < [Arg.exp (.list [v]), .exp (.list us)].length), SubstR Fresh (.arg {} [Arg.exp (.list [v]), .exp (.list us)][i] [Arg.exp (.list [v]), .exp (.list us)][i]) := by
      intro i a b
      match i, a with
      | 0, _ => exact .arg_EXP (list1_sub hv.2.2.2)
      | 1, _ => exact .arg_EXP hus.2.2.2
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e₀, h1, rfl⟩
      obtain ⟨e₁, h2, h3⟩ := B0.ex e₀ h1
      refine ⟨.match_ [.exp (.list [v]), .exp (.list us)] [.mk [] [.exp (.list [v]), .exp (.list us)] (.mk e₁ [])], .exp_MATCH rfl hA rfl (all2_one (.clause .refreshParams_nil (noCap_nil _) rfl (fun _ h => by simp at h) rfl hA (epr_nil h2))), e₁, h3, rfl⟩
    · rintro _ ⟨e₀, h1, rfl⟩
      exact match_elim B0 2 [.list [v], .list us] [.list [v], .list us] [] e₀ rfl rfl (fun i a b => by
        match i, a with
        | 0, _ => exact strip_sameVal hl1 hl1 rfl
        | 1, _ => exact strip_sameVal hus.1 hus.1 rfl) (by simpa using ⟨hl1, hus.1⟩) (by simpa using ⟨hl1, hus.1⟩) h1
  obtain ⟨z₁, hz₁, -⟩ := hF []
  have hbody : ∀ z', SubstR Fresh (.exp {} (.cat (.list [.var n.p]) (.call f [.exp (xsP z' n.xs τe)])) (.cat (.list [.var n.p]) (.call f [.exp (xsP z₁ n.xs τe)]))) := fun z' =>
    .exp_CAT (list1_sub (.exp_VAR (by simp))) (call1_sub rfl (xs_sub hz₁ hte rfl (by simp) (.exp_VAR (by simp))))
  -- the first element and the rest
  have s1 : Holds Fresh Bi (.stepArgmatch S [.exp n.p τp, .exp n.xs (.iter τe .star)] [(.exp (.list (v :: us)), .exp (.cat (.list [.inj (.var y []) m (.var n.p) (some trueqpr)]) (xsP n.z n.xs τe)))] {}
      [.exp n.p τp, .exp n.xs (.iter τe .star)] (some [(.exp (.list [v]), .exp (.list [.inj (.var y []) m (.var n.p) (some trueqpr)])), (.exp (.list us), .exp (xsP n.z n.xs τe))])) :=
    .stepArgmatch_EXP_exp (.stepExpmatch_plain (.stepExpmatchPlain_CAT_left_good (es₁ := [v]) (es₂ := us) (es₁' := [.inj (.var y []) m (.var n.p) (some trueqpr)]) (e₂' := xsP n.z n.xs τe) rfl))
  refine .step (Holds.stepExp_MATCH_match (as := [.exp (.list (v :: us))]) (as' := [.exp (.cat (.list [.inj (.var y []) m (.var n.p) (some trueqpr)]) (xsP n.z n.xs τe))]) rfl s1 (epr_nil (hbody n.z'))) ?_
  -- the element
  have s2 : Holds Fresh Bi (.stepArgmatch S [.exp n.p τp, .exp n.xs (.iter τe .star)] [(.exp (.list [v]), .exp (.list [.inj (.var y []) m (.var n.p) (some trueqpr)])), (.exp (.list us), .exp (xsP n.z n.xs τe))] {}
      [.exp n.p τp, .exp n.xs (.iter τe .star)] (some [(.exp v, .exp (.inj (.var y []) m (.var n.p) (some trueqpr))), (.exp (.list us), .exp (xsP z₁ n.xs τe))])) := by
    have := Holds.stepArgmatch_ctx (S := S) (Fresh := Fresh) (Bi := Bi) (qs₁ := []) (qs₂ := []) (qs₂' := []) (ams₁ := []) (qs := [.exp n.p τp, .exp n.xs (.iter τe .star)]) (qs' := [.exp n.p τp, .exp n.xs (.iter τe .star)])
      (ams₂ := [(.exp (.list us), .exp (xsP n.z n.xs τe))]) (ams₂' := [(.exp (.list us), .exp (xsP z₁ n.xs τe))])
      (.stepArgmatch_EXP_exp (.stepExpmatch_plain (.stepExpmatchPlain_LIST_good (es := [v]) (es' := [.inj (.var y []) m (.var n.p) (some trueqpr)]) rfl)))
      (fun q hq => .inl ⟨q, hq, rfl⟩) rfl (fun _ h => by simp at h) rfl (fun i a b => by simp at a; subst a; exact .arg_EXP hus.2.2.2)
      (fun i a b => by simp at a; subst a; exact .arg_EXP (xs_sub hz₁ hte rfl (by simp) (.exp_VAR (by simp))))
    simpa using this
  refine .step (Holds.stepExp_MATCH_match (as := [.exp (.list [v]), .exp (.list us)]) (as' := [.exp (.list [.inj (.var y []) m (.var n.p) (some trueqpr)]), .exp (xsP n.z n.xs τe)]) rfl s2 (epr_nil (hbody z₁))) ?_
  have sB : Holds Fresh Bi (.stepExpmatchPlain S [(v, .inj (.var y []) m (.var n.p) (some trueqpr))] none) := by rw [← hV]; exact .stepExpmatchPlain_INJ_bad hmm
  have s3 : Holds Fresh Bi (.stepArgmatch S [.exp n.p τp, .exp n.xs (.iter τe .star)] [(.exp v, .exp (.inj (.var y []) m (.var n.p) (some trueqpr))), (.exp (.list us), .exp (xsP z₁ n.xs τe))] {} [] none) := by
    have := Holds.stepArgmatch_ctx_fail (S := S) (Fresh := Fresh) (Bi := Bi) (qs₁ := []) (qs₂ := []) (ams₁ := []) (qs := [.exp n.p τp, .exp n.xs (.iter τe .star)]) (ams₂ := [(.exp (.list us), .exp (xsP z₁ n.xs τe))])
      (.stepArgmatch_EXP_fail (.stepExpmatch_plain_fail sB))
    simpa using this
  refine .step (Holds.stepExp_MATCH_match_fail (as := [.exp v, .exp (.list us)]) (as' := [.exp (.inj (.var y []) m (.var n.p) (some trueqpr)), .exp (xsP z₁ n.xs τe)]) rfl s3) ?_
  exact match_elim B1 2 [v, .list us] [v, .list us] [] _ rfl rfl (fun i a b => by
    match i, a with
    | 0, _ => exact strip_sameVal hv.1 hv.1 rfl
    | 1, _ => exact strip_sameVal hus.1 hus.1 rfl) (by simpa using ⟨hv.1, hus.1⟩) (by simpa using ⟨hv.1, hus.1⟩) ⟨_, ⟨e, ys, z, z', hne, rfl⟩, rfl⟩

/-- **The call has the result `LF m vs`.** -/
theorem lf_complete {ps : List Param} {τ : Typ} {n : Names} {tcs : List TypCase} {t' : Typ} (h : LfOk S f ps τ τp τe y m n) (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩)
    (hm : .mk m (.mk t' trueqpr) ∈ tcs) (h1 : n.p ≠ n.xs) (h2 : n.e ≠ n.ys) (htp : TyOk S τp) (hte : TyOk S τe) :
    ∀ vs : List Exp, ElOk Fresh Bi S τp τe m vs → HasR Fresh Bi S (.list (LF m (vs.map strip))) (.call f [.exp (.list vs)])
  | [], hE => by
    have h0 : IsVal (.list []) := .list _ (by simp)
    refine .step (.stepExp_CALL_apply h.hx fun e he => by simp at he; subst he; exact .list _ (by simp)) ?_
    have hB : RnB Fresh Bi S (.list []) (fun e => e = .list []) := by
      refine ⟨fun e he => ?_, fun e he => ?_⟩ <;> subst he
      · exact ⟨.list [], .exp_LIST rfl (fun _ h => by simp at h), rfl⟩
      · exact ⟨_, .val h0, rfl⟩
    exact match_elim hB 1 [.list []] [.list []] _ _ rfl rfl (fun i a b => by simp at a; subst a; exact strip_sameVal h0 h0 rfl) (fun v hv => by rw [List.mem_singleton.mp hv]; exact h0) (fun v hv => by rw [List.mem_singleton.mp hv]; exact h0) rfl
  | v :: us, hE => by
    have ih := lf_complete h hy hm h1 h2 htp hte us hE.tail
    have hvs := hE.tl _ (List.suffix_refl _)
    have h0 : IsVal (.list []) := .list _ (by simp)
    refine .step (.stepExp_CALL_apply h.hx fun e he => by simp at he; subst he; exact hvs.1) ?_
    refine .step (match_fail_step (vs := [.list (v :: us)]) (qs := [.list []]) (r := .list []) rfl (by simpa using hvs.1) (by simpa using h0) (i := 0) (by simp) (by simp) ?_) ?_
    · intro hs; have := sameVal_strip hs; simp [strip, stripL] at this
    obtain ⟨t, m', u, rfl⟩ := hE.cs v (.head _)
    by_cases hmm : m' = m
    · subst hmm
      have := clB_run hF (rest := [clC f n.e n.ys n.w n.w' τe]) hy hm h1 htp hte hE ih
      simpa [LF, strip, payM] using this
    · have := skipB (y := y) (n := n) hF hmm h2 (z := n.w) (z' := n.w') hte hE fun e ys z z' hne => clC_run hF (rest := []) hne hte hE ih
      simpa [LF, strip, payM, hmm] using this

end

end

end RuleTr
