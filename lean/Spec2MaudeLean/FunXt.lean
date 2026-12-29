import Spec2MaudeLean.FunWb

/-!
# Bodies (step H7 of `PLAN.md`)

`XT τ e P`: `P` is the translation of the body `e : τ`: a reading (`BdT`), an update (`UpT`), or a
constructor whose Maude operator has no equations, applied to bodies. `xt_eval`: both have the same
value, or `e` has none and `P` is stuck (`StkK`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- `P` leads to a term that does not reduce and represents no value. -/
def StkK (M : Module) (E : Engine) (R : Rep) (P : Term) : Prop :=
  ∃ u, EqStar M E P u ∧ Canonical M E u ∧ Clean R u ∧ OnlyK M STs u ∧ ∃ g ∈ rdOps, 0 < cnt (ind g) u

/-- The operator of a state. -/
structure SmOk (M : Maude.Module) (R : Rep) (op : Name) (args : List Typ) : Prop where
  sm : SemiOp M STs "__" op
  arg : ∀ a ∈ args, ∀ v t, Enc R .own a v t → OnlyK M STs t
  eq : ∀ q ∈ M.eqs, topOp q.lhs ≠ some op
  spec : ∀ d ∈ M.ops, d.name = op → ¬ IsSpecial d

/-- A new value: a reading, or `?` of one. -/
inductive CvT (R : Rep) (O : List VE) : Typ → Exp → Term → Prop
  | acc (h : AccT R O τ e P) : CvT R O τ e P
  | some (h : AccT R O τ e P) : CvT R O (.iter τ .quest) (.opt (some e)) (.app "_?" [elemT R τ P])

/-- The values of `a` are represented alike as values of `b`. -/
def EncLe (R : Rep) (a b : Typ) : Prop := ∀ v t, Enc R .own a v t → Enc R .own b v t

inductive XT (S : Store) (M : Module) (R : Rep) (K : List Name) (A : List Id) (O : List VE) : Typ → Exp → Term → Prop
  | bd (h : BdT R A O τ e P) : XT S M R K A O τ e P
  | upd {v : VE} (hv : v ∈ O) (hc : CvT R O τ' e C) (hle : EncLe R τ' τ) (h : UpT M R K O (.var v.X v.s) v.τ true p τ C W) : XT S M R K A O v.τ (.upd (.var v.y) p e) W
  | semi {cs : List Case} {tcs : List TypCase} {es : List Exp} {args : List Typ} {Ps : List Term} (hx : R.shape x = some (.variant cs))
      (hc : .ctor m op srt args true ∈ cs) (hy : declV S x = some tcs) (hm : .mk m (.mk t' trueqpr) ∈ tcs) (ho : SmOk M R op args) (hn : args ≠ [])
      (hl : es.length = args.length) (hl' : es.length = Ps.length)
      (h : ∀ i (h₁ : i < args.length) (h₂ : i < es.length) (h₃ : i < Ps.length), XT S M R K A O args[i] es[i] Ps[i]) :
      XT S M R K A O (.var x []) (.inj (.var x []) m (.tup es) none) (.app op Ps)

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {M : Module} {E : Engine} {R : Rep} {K : List Name} {T : SrtT}
  {A : List Id} {O : List VE} {σ : Maude.Subst}

theorem cntL_mem {μ : Name → ℕ} : ∀ {ts : List Term} {t : Term}, t ∈ ts → cnt μ t ≤ cntL μ ts
  | u :: ts, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [cntL]; omega
    · have := cntL_mem (μ := μ) h; simp only [cntL]; omega

theorem star_all {f : Name} {as bs : List Term} (h : List.Forall₂ (EqStar M E) as bs) : EqStar M E (.app f as) (.app f bs) := by
  suffices ∀ pre : List Term, EqStar M E (.app f (pre ++ as)) (.app f (pre ++ bs)) by simpa using this []
  induction h with
  | nil => exact fun _ => .ax .refl
  | @cons a b as bs h _ ih =>
    intro pre
    refine (EqStar.cong (xs := pre) (ys := as) h).trans' ?_
    simpa using ih (pre ++ [b])

theorem stkS_K (hM : WrM M E R K T A) (h : StkS M E R K P) : StkK M E R P := by
  obtain ⟨u, h1, h2, h3, us, h4, b, h5, g, hg, a, rest, ts, rfl, -⟩ := h
  exact ⟨u, h1, h2, h3, Seq.onlyK hM.bd.sk.hN.sm h4, g, hg, lt_of_lt_of_le (pos_app_self g _) (seq_cnt h4 _ h5)⟩

theorem stk_K (hM : WrM M E R K T A) (hs : EqStar M E P u) (h : Stk M E R K u) : StkK M E R P := by
  have h1 : ∀ k, Clean R (.app "_[_]" [R.nilT, natLit k]) := fun k => .app (rd_mem (by simp [rdOps])) (by simp [nil_clean hM, nat_clean hM])
  have h2 : ∀ {as}, OnlyK M STs (.app "_[_]" as) := Seq.onlyK hM.bd.sk.hN.sm (.atom (.app (hM.st.op (g := "_[_]") (by simp [rdOps])).1))
  refine ⟨u, hs, h.canon, ?_, ?_, "_[_]", by simp [rdOps], ?_⟩
  · cases h with
    | nil => exact h1 _
    | rat h => exact .app (rd_mem (by simp [rdOps])) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨enc_clean hM h, .app (.inr (.inr rfl)) (by simpa using h1 _)⟩)
  · cases h <;> exact h2
  · cases h <;> exact pos_app_self _ _

theorem NoV.inj {es : List Exp} {i : ℕ} (hi : i < es.length) (h : NoV Fresh Bi S L η es[i]) (t : Typ) (m : Mixop) : NoV Fresh Bi S L η (.inj t m (.tup es) none) := by
  intro ρ hρ w hD
  cases hD with
  | other h => simp [known] at h
  | inj h' => cases h' with
    | other h => simp [known] at h
    | tup hl h' => exact h ρ hρ _ (h' i hi (by omega))

theorem EV.inj (hη : ∀ y ∈ L, IsVal (η y)) {x : Id} {tcs : List TypCase} {t' : Typ} {m : Mixop} {es ws : List Exp} (hy : declV S x = some tcs) (hm : .mk m (.mk t' trueqpr) ∈ tcs) (hl : es.length = ws.length)
    (h : ∀ i (h₁ : i < es.length) (h₂ : i < ws.length), EV Fresh Bi S L η es[i] ws[i]) :
    EV Fresh Bi S L η (.inj (.var x []) m (.tup es) none) (.inj dT m (.tup ws) none) := by
  refine .mk' hη (fun ρ hρ w hD => ?_) fun e' hi => ?_
  · cases hD with
    | other h => simp [known] at h
    | inj h' => cases h' with
      | other h => simp [known] at h
      | tup hl₁ h' =>
        congr 2
        exact List.ext_getElem (by omega) fun i h₁ h₂ => (h i (by omega) h₂).1 ρ hρ _ (h' i (by omega) h₁)
  · cases hi with | inj hi => cases hi with | @tup _ es' hl' hi =>
    obtain ⟨r, h1, h2⟩ := tup_red (Fresh := Fresh) (Bi := Bi) (S := S) (es := es') fun a ha => by
      obtain ⟨i, hi₁, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨r, hr, -⟩ := (h i (by omega) (by omega)).2 _ (hi i (by omega) hi₁)
      exact ⟨r, hr⟩
    refine ⟨.inj (.var x []) m r (some trueqpr), .inj _ _ _ h1, ?_⟩
    exact reduce_trans (reduce_lift (fun e => .inj (.var x []) m e none) (fun h => .stepExp_INJ_ctx2 h) h2)
      (reduce_one (.stepExp_INJ (expand_var (declV_eq hy)) hm (subst_trueqpr _)))

theorem EV.opt1 {e w : Exp} (h : EV Fresh Bi S L η e w) : EV Fresh Bi S L η (.opt (some e)) (.opt (some w)) := by
  refine ⟨fun ρ hρ w' hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | some hD => rw [h.1 ρ hρ _ hD]
  · cases hi with
    | some hi =>
      obtain ⟨r, ⟨h1, h2⟩, h3⟩ := h.2 _ hi
      exact ⟨.opt (some r), ⟨.opt _ (by simpa using h1), reduce_lift (fun e => .opt (some e)) (fun h => .stepExp_OPT_ctx h) h2⟩, by simp [strip, h3]⟩

theorem cv_eval (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (h : CvT R O τ e P) :
    ∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV Fresh Bi S L η e (strip v) := by
  cases h with
  | acc h => exact acc_eval hM.bd hη hO h
  | some h =>
    obtain ⟨v, t, h1, h2, h3⟩ := acc_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM.bd hη hO h
    refine ⟨.opt (some v), _, .some (elemT_enc h1), ?_, by simpa [strip] using h3.opt1⟩
    simp only [Term.subst, Term.substs]
    exact star1 (elemT_star h2)

theorem upd_eval (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hro : ∀ y ∈ L, RecOk Fresh Bi S (η y)) (hO : Vars M R L O η σ)
    {v : VE} (hv : v ∈ O) (hc : CvT R O τ' e C) (hle : EncLe R τ' τ) (h : UpT M R K O (.var v.X v.s) v.τ true p τ C W) :
    (∃ w t, Enc R .own v.τ w t ∧ EqStar M E (W.subst σ) t ∧ EV Fresh Bi S L η (.upd (.var v.y) p e) (strip w)) ∨
      (NoV Fresh Bi S L η (.upd (.var v.y) p e) ∧ StkK M E R (W.subst σ)) := by
  obtain ⟨hy, t₀, h1, h2⟩ := hO _ hv
  obtain ⟨c, t, h3, h4, h5⟩ := cv_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM hη hO hc
  rcases (up_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM hη hO h1 (.ax h2) h).1 _ _ (hle _ _ h3) h4 with ⟨ns, w, tw, k1, k2, k3, k4⟩ | ⟨k1, k2⟩
  · exact .inl ⟨w, tw, k3, k4, .upd hη h.ok (hro _ hy) k1 k2 h5⟩
  · exact .inr ⟨k1.upd h.ok, stkS_K hM k2⟩

/-- **The body.** -/
theorem xt_eval (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hro : ∀ y ∈ L, RecOk Fresh Bi S (η y)) (hO : Vars M R L O η σ)
    (h : XT S M R K A O τ e P) :
    (∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV Fresh Bi S L η e (strip v)) ∨ (NoV Fresh Bi S L η e ∧ StkK M E R (P.subst σ)) := by
  induction h with
  | bd h =>
    rcases bd_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM.bd hη hO h with h | ⟨h1, u, h2, h3⟩
    exacts [.inl h, .inr ⟨h1, stk_K hM h2 h3⟩]
  | upd hv hc hle h => exact upd_eval hM hη hro hO hv hc hle h
  | @semi x op m srt t' cs tcs es args Ps hx hc hy hm ho hn hl hl' h ih =>
    -- every argument has a term that does not reduce
    have hsub : Term.subst σ (.app op Ps) = .app op (Ps.map (Term.subst σ)) := by simp [Term.subst, Term.substs_eq_map]
    have hall : ∀ i, i < args.length → ∃ u, ∀ (h₁ : i < args.length) (h₂ : i < es.length) (h₃ : i < Ps.length), EqStar M E (Ps[i].subst σ) u ∧ Canonical M E u ∧ Clean R u ∧ OnlyK M STs u ∧
        ((∃ v, Enc R .own args[i] v u ∧ EV Fresh Bi S L η es[i] (strip v)) ∨ (NoV Fresh Bi S L η es[i] ∧ ∃ g ∈ rdOps, 0 < cnt (ind g) u)) := by
      intro i hi
      rcases ih i hi (by omega) (by omega) with ⟨v, t, h1, h2, h3⟩ | ⟨h1, u, h2, h3, h4, h5, h6⟩
      · exact ⟨t, fun _ _ _ => ⟨h2, hM.bd.canon h1, enc_clean hM h1, ho.arg _ (List.getElem_mem _) _ _ h1, .inl ⟨v, h1, h3⟩⟩⟩
      · exact ⟨u, fun _ _ _ => ⟨h2, h3, h4, h5, .inr ⟨h1, h6⟩⟩⟩
    obtain ⟨us, hlu, hus⟩ := Encode.choose_list (n := args.length) (P := fun i u => ∀ (h₁ : i < args.length) (h₂ : i < es.length) (h₃ : i < Ps.length), EqStar M E (Ps[i].subst σ) u ∧ Canonical M E u ∧ Clean R u ∧ OnlyK M STs u ∧
        ((∃ v, Enc R .own args[i] v u ∧ EV Fresh Bi S L η es[i] (strip v)) ∨ (NoV Fresh Bi S L η es[i] ∧ ∃ g ∈ rdOps, 0 < cnt (ind g) u))) hall
    have hus' := fun i (hi : i < us.length) => hus i hi (by omega) (by omega) (by omega)
    have hstar : EqStar M E (Term.subst σ (.app op Ps)) (.app op us) := by
      rw [hsub]
      exact star_all (List.forall₂_iff_get.mpr ⟨by simp; omega, fun i h₁ h₂ => by simpa using (hus' i h₂).1⟩)
    have hmem : ∀ {Q : Term → Prop}, (∀ i (hi : i < us.length), Q us[i]) → ∀ u ∈ us, Q u := fun h u hu => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; exact h i hi
    by_cases hs : ∃ i, ∃ (hi : i < us.length), NoV Fresh Bi S L η (es[i]'(by omega)) ∧ ∃ g ∈ rdOps, 0 < cnt (ind g) us[i]
    · obtain ⟨i, hi, h1, g, hg, h2⟩ := hs
      refine .inr ⟨NoV.inj (by omega) h1 _ _, _, hstar, ho.sm.canonical hM.bd.sk.hN.hE hM.bd.sk.hN.sm hM.bd.sk.idxF.2.2 ho.eq ho.spec (hmem fun i hi => (hus' i hi).2.2.2.1)
        (hmem fun i hi => (hus' i hi).2.1), .app (.inl ?_) (hmem fun i hi => (hus' i hi).2.2.1), ho.sm.onlyK hM.bd.sk.hN.sm (hmem fun i hi => (hus' i hi).2.2.2.1), g, hg, ?_⟩
      · have := ctorOps_mem hx hc; simp [Rep.encName, this]
      · have := cntL_mem (μ := ind g) (List.getElem_mem hi); simp only [cnt]; omega
    · left
      have hv : ∀ i, i < args.length → ∃ v, ∀ (h₁ : i < args.length) (h₂ : i < es.length) (h₃ : i < us.length), Enc R .own args[i] v us[i] ∧ EV Fresh Bi S L η es[i] (strip v) := by
        intro i hi
        rcases (hus' i (by omega)).2.2.2.2 with ⟨v, h1, h2⟩ | h1
        · exact ⟨v, fun _ _ _ => ⟨h1, h2⟩⟩
        · exact (hs ⟨i, by omega, h1⟩).elim
      obtain ⟨vs, hlv, hvs⟩ := Encode.choose_list (n := args.length) (P := fun i v => ∀ (h₁ : i < args.length) (h₂ : i < es.length) (h₃ : i < us.length), Enc R .own args[i] v us[i] ∧ EV Fresh Bi S L η es[i] (strip v)) hv
      have hne : us ≠ [] := by
        rintro rfl; simp at hlu; exact hn (List.eq_nil_of_length_eq_zero hlu.symm)
      have hct : ctorT op srt us = .app op us := by cases us with | nil => exact (hne rfl).elim | cons => rfl
      refine ⟨.inj dT m (.tup vs) (some trueqpr), .app op us, ?_, hstar, ?_⟩
      · rw [← hct]
        exact .ctor dT hx hc (.inl ⟨rfl, rfl⟩) (by omega) (by omega) fun i h₁ h₂ h₃ => (hvs i h₁ h₂ (by omega) h₃).1
      · simp only [strip, stripL_eq]
        exact .inj hη hy hm (by simp; omega) fun i h₁ h₂ => by
          simp only [List.length_map] at h₂
          rw [List.getElem_map]; exact (hvs i h₂ (by omega) h₁ (by omega)).2

end

end RuleTr
