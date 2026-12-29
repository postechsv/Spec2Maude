import Spec2MaudeLean.FunLg

/-!
# Selecting elements in Maude (step H7 of `PLAN.md`)

The translation of the clauses of `FunLf.lean`:

    eq g(nil) = nil .
    eq g(c(X) XS) = X g(XS) .
    eq g(Y XS) = g(XS) [owise] .

`lf_star`: `g` of the representation of `vs` reduces to the representation of the arguments of the elements with `c`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The equations of `g`, and the constructors of the element type. -/
structure LfM (M : Module) (R : Rep) (K : List Name) (T : SrtT) (A : List Id) (g cm : Name) (τp τe : Typ) (m : Mixop) : Prop where
  sh : ∃ x cs, τe = .var x [] ∧ x ∈ A ∧ R.shape x = some (.variant cs) ∧ ∀ c ∈ cs, ∃ m' op srt args tp, c = .ctor m' op srt args tp ∧
    (m' = m → op = cm ∧ args = [τp] ∧ tp = false) ∧ (m' ≠ m → op ≠ cm)
  cl : R.clsOf τe = .other
  fc : freeB M K "__" cm = true
  fg : freeB M K "__" g = true
  e1 : ∃ q ∈ M.eqs, ¬ IsOwise q ∧ q.lhs = .app g [R.nilT] ∧ q.rhs = R.nilT ∧ q.cond = []
  e2 : ∃ q ∈ M.eqs, ∃ X Y s, X ≠ Y ∧ ¬ IsOwise q ∧ q.lhs = .app g [.app "__" [.app cm [.var X s], .var Y STs]] ∧ q.rhs = .app "__" [elemT R τp (.var X s), .app g [.var Y STs]] ∧ q.cond = [] ∧
    isKind s = false ∧ s ≠ "Universal" ∧ SubsortStar M (T.own R τp) s
  e3 : ∃ q ∈ M.eqs, ∃ X Y, X ≠ Y ∧ IsOwise q ∧ q.lhs = .app g [.app "__" [.var X ST, .var Y STs]] ∧ q.rhs = .app g [.var Y STs] ∧ q.cond = []
  un : ∀ q ∈ M.eqs, topOp q.lhs = some g → ¬ IsOwise q → q.lhs = .app g [R.nilT] ∨ ∃ X Y s, q.lhs = .app g [.app "__" [.app cm [.var X s], .var Y STs]]
  ks : isKind ST = false ∧ isKind STs = false

section
variable {M : Module} {E : Engine} {R : Rep} {K : List Name} {T : SrtT} {A : List Id} {g cm : Name} {τp τe : Typ} {m : Mixop}

theorem payM_strip {v : Exp} : payM m (strip v) = (payM m v).map strip := by
  cases v with
  | inj t m' e q => simp only [strip, payM]; split <;> rfl
  | opt o => cases o <;> rfl
  | _ => rfl

theorem lf_strip (vs : List Exp) : LF m (vs.map strip) = (vs.filterMap (payM m)).map strip := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [LF] at ih ⊢
    simp only [List.map_cons, List.filterMap_cons, payM_strip]
    cases payM m v <;> simp [ih]

theorem elem_cases (h : LfM M R K T A g cm τp τe m) {v : Exp} {t : Term} (he : Enc R .elem τe v t) :
    (∃ u a, payM m v = some u ∧ t = .app cm [a] ∧ Enc R .own τp u a) ∨ (payM m v = none ∧ ∀ as, t ≠ .app cm as) := by
  obtain ⟨x, cs, rfl, -, hx, hc⟩ := h.sh
  have ho := elem_other h.cl he
  cases ho with
  | syn hx' | str _ hx' => rw [hx] at hx'; cases hx'
  | transp _ hx' hc' | whole _ hx' hc' | natw _ _ hx' hc' => rw [hx] at hx'; cases hx'; obtain ⟨_, _, _, _, _, h', -⟩ := hc _ hc'; cases h'
  | @ctor _ _ _ m' op srt args tp e es ts t₀ hx' hc' hes hl₁ hl₂ henc =>
    rw [hx] at hx'; cases hx'
    obtain ⟨_, _, _, _, _, h', h1, h2⟩ := hc _ hc'
    cases h'
    by_cases hm : m' = m
    · obtain ⟨rfl, rfl, rfl⟩ := h1 hm
      subst hm
      rcases hes with ⟨h, -⟩ | ⟨-, rfl⟩
      · cases h
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl₂.symm
        exact .inl ⟨e, a, by simp [payM], rfl, henc 0 (by simp) (by simp) (by simp)⟩
    · refine .inr ⟨by simp [payM, hm], fun as h => ?_⟩
      unfold ctorT at h; split at h
      · cases h
      · cases h; exact h2 hm rfl

theorem owise_star {q : Stmt} {t v : Term} {σ : Maude.Subst} (hq : q ∈ M.eqs) (ho : IsOwise q) (ht : topOp q.lhs = some g) (hr : E.red t = some v)
    (hn : ¬ OrdinaryApplies M E g (.app g [v])) (hm : Match M q.lhs (.app g [v]) σ) (hc : q.cond = []) : EqStar M E (.app g [t]) (q.rhs.subst σ) :=
  .step (.top (.owise (as := [t]) (as' := [v]) (σ' := σ) hq ho ht rfl (fun i a a' h1 h2 => by
    match i, h1, h2 with
    | 0, h1, h2 => simp at h1 h2; subst h1 h2; exact hr
    | i + 1, h1, h2 => simp at h1) hn hm (by rw [hc]; exact .nil))) (.ax .refl)

/-- **`g` selects the arguments of the elements with the constructor.** -/
theorem lf_star (hM : WrM M E R K T A) (h : LfM M R K T A g cm τp τe m) : ∀ (vs : List Exp) (ts : List Term), vs.length = ts.length →
    (∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem τe vs[i] ts[i]) →
    ∃ us : List Term, (vs.filterMap (payM m)).length = us.length ∧ (∀ i (h₁ : i < (vs.filterMap (payM m)).length) (h₂ : i < us.length), Enc R .elem τp (vs.filterMap (payM m))[i] us[i]) ∧
      EqStar M E (.app g [seqOf "__" R.nilT ts]) (seqOf "__" R.nilT us)
  | [], ts, hl, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    refine ⟨[], rfl, by simp, ?_⟩
    obtain ⟨q, hq, ho, h1, h2, h3⟩ := h.e1
    obtain ⟨c, s, hc⟩ := hM.bd.sk.hN.constE
    have := EqTop.ordinary (E := E) (t := .app g [R.nilT]) (σ := []) (σ' := []) hq ho ⟨⟨substOk_nil, fun x => by rw [h1, hc]; simp [Term.vars, Term.varsL]⟩, by rw [h1, hc]; exact .refl⟩ (by rw [h3]; exact .nil)
    rw [h2, hc] at this
    simp only [seqOf]; rw [hc]
    exact .step (.top this) (.ax .refl)
  | v :: vs, t :: ts, hl, henc => by
    have hN := hM.bd.sk.hN
    obtain ⟨us, h1, h2, h3⟩ := lf_star hM h vs ts (by simpa using hl) fun i a b => by
      have := henc (i + 1) (by simpa using a) (by simpa using b)
      rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this
    have he := henc 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at he
    have hall : ∀ u ∈ t :: ts, HasSort M u RuleTr.ST := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; exact (enc_sort hM.bd.srt (henc i (by omega) hi)).2
    have hts : ∀ u ∈ t :: ts, HasSort M u RuleTr.STs := fun u hu => (hall u hu).up hN.up
    have hrest : HasSort M (seqOf "__" R.nilT ts) RuleTr.STs := hN.sm.seqSort fun u hu => hts u (.tail _ hu)
    have hcons := hN.consAx (hts t (.head _)) fun u hu => hts u (.tail _ hu)
    rcases elem_cases h he with ⟨u, a, k1, rfl, k2⟩ | ⟨k1, k2⟩
    · -- the second equation
      obtain ⟨q, hq, X, Y, s, hne, ho, e1, e2, e3, s1, s2, s3⟩ := h.e2
      have ha : HasSort M a s := (enc_sort hM.bd.srt k2).1.up s3
      have hX : Term.subst [((X, s), a), ((Y, STs), seqOf "__" R.nilT ts)] (.var X s) = a := by simp [Term.subst, Subst.lookup]
      have hY : Term.subst [((X, s), a), ((Y, STs), seqOf "__" R.nilT ts)] (.var Y STs) = seqOf "__" R.nilT ts := by simp [Term.subst, Subst.lookup, Ne.symm hne]
      have := EqTop.ordinary (E := E) (t := .app g [seqOf "__" R.nilT (.app cm [a] :: ts)]) (σ := [((X, s), a), ((Y, STs), seqOf "__" R.nilT ts)]) (σ' := [((X, s), a), ((Y, STs), seqOf "__" R.nilT ts)]) hq ho
        ⟨⟨substOk_cons ha s1 s2 (substOk_cons hrest h.ks.2 (by decide) substOk_nil), fun x => by rw [e1]; simp [Term.vars, Term.varsL]⟩, by
          rw [e1]; simp only [Term.subst, Term.substs] at hX hY ⊢; rw [hX, hY]; exact .cong (xs := []) (ys := []) hcons⟩ (by rw [e3]; exact .nil)
      have hpay : (v :: vs).filterMap (payM m) = u :: vs.filterMap (payM m) := by simp [k1]
      have hu : Enc R .elem τp u (elemT R τp a) := elemT_enc k2
      have huS : ∀ x ∈ elemT R τp a :: us, HasSort M x RuleTr.STs := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (enc_sort hM.bd.srt hu).2.up hN.up
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (enc_sort hM.bd.srt (h2 i (by omega) hi)).2.up hN.up
      refine ⟨elemT R τp a :: us, by rw [hpay]; simpa using h1, ?_, ?_⟩
      · intro i a' b
        simp only [hpay] at a' ⊢
        cases i with
        | zero => exact hu
        | succ i => simpa using h2 i (by simpa using a') (by simpa using b)
      · refine .step (.top this) ?_
        rw [e2]
        have hE : Term.subst [((X, s), a), ((Y, STs), seqOf "__" R.nilT ts)] (.app "__" [elemT R τp (.var X s), .app g [.var Y STs]]) = .app "__" [elemT R τp a, .app g [seqOf "__" R.nilT ts]] := by
          simp only [Term.subst, Term.substs] at hX hY ⊢
          rw [hY]
          congr 2
          unfold elemT; split <;> simp only [Term.subst, Term.substs] <;> rw [hX]
        rw [hE]
        refine (EqStar.cong (xs := [elemT R τp a]) (ys := []) h3).trans' (.ax ?_)
        exact hN.consAx (huS _ (.head _)) fun x hx => huS x (.tail _ hx)
    · -- the `owise` equation
      obtain ⟨q, hq, X, Y, hne, ho, e1, e2, e3⟩ := h.e3
      have hpay : (v :: vs).filterMap (payM m) = vs.filterMap (payM m) := by simp [k1]
      rw [hpay]
      refine ⟨us, h1, h2, ?_⟩
      obtain ⟨x, cs, rfl, hxA, -⟩ := h.sh
      have hat : ∀ u ∈ t :: ts, Maude.Atom M STs R.nilT (freeB M K "__" · = true) u := fun u hu => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; exact hM.bd.ma.el _ _ _ _ hxA (henc i (by omega) hi)
      have hcan : Canonical M E (seqOf "__" R.nilT (t :: ts)) := by
        rw [← seqT_seqOf]; exact hM.bd.canon (Enc.list hl henc)
      obtain ⟨w, hr, hw⟩ := hN.hE.red_complete (.ax .refl) hcan
      have hseq := seq_seqOf (h := "__") hat
      have hX : Term.subst [((X, ST), t), ((Y, STs), seqOf "__" R.nilT ts)] (.var X ST) = t := by simp [Term.subst, Subst.lookup]
      have hY : Term.subst [((X, ST), t), ((Y, STs), seqOf "__" R.nilT ts)] (.var Y STs) = seqOf "__" R.nilT ts := by simp [Term.subst, Subst.lookup, Ne.symm hne]
      have := owise_star (g := g) (E := E) (t := seqOf "__" R.nilT (t :: ts)) (σ := [((X, ST), t), ((Y, STs), seqOf "__" R.nilT ts)]) hq ho (by rw [e1]; rfl) hr ?_
        ⟨⟨substOk_cons (hall t (.head _)) h.ks.1 (by decide) (substOk_cons hrest h.ks.2 (by decide) substOk_nil), fun x => by rw [e1]; simp [Term.vars, Term.varsL]⟩, by
          rw [e1]; simp only [Term.subst, Term.substs] at hX hY ⊢; rw [hX, hY]; exact .cong (xs := []) (ys := []) (hcons.trans hw)⟩ e3
      · rw [e2] at this
        simp only [Term.subst, Term.substs] at this hY; rw [hY] at this
        exact this.trans' h3
      · rintro ⟨q', hq', ho', ht', σ, σ', hmt, -⟩
        have key : ∀ p : Term, q'.lhs = .app g [p] → AxEq M (seqOf "__" R.nilT (t :: ts)) (p.subst σ) := by
          intro p hp
          have := hmt.2
          rw [hp] at this; simp only [Term.subst, Term.substs] at this
          obtain ⟨us', g1, g2⟩ := (hN.sm.keep this).1 _ (.atom (.app h.fg))
          rcases g1.app_inv hN.sm with ⟨-, rfl⟩ | ⟨h6, -⟩
          · cases g2 with | cons g3 _ => cases g3 with | app _ hf => cases hf with | cons x1 _ => exact hw.trans x1.symm
          · exact absurd h.fg (h6 ▸ hN.sm.fh)
        rcases h.un q' hq' ht' ho' with hl' | ⟨X', Y', s', hl'⟩
        · have := key _ hl'
          rw [subst_nilT hN.constE] at this
          obtain ⟨us', g1, g2⟩ := (hN.sm.keep this).1 _ hseq
          obtain rfl := g1.unit_inv hN.sm
          cases g2
        · have := key _ hl'
          simp only [Term.subst, Term.substs] at this
          obtain ⟨us', g1, g2⟩ := (hN.sm.keep this).1 _ hseq
          rcases g1.app_inv hN.sm with ⟨h4, -⟩ | ⟨-, -, h4⟩
          · exact hN.sm.fh h4
          · obtain ⟨t₁, t₂, rfl, h5, -⟩ := seqL_cons.mp h4
            rcases h5.app_inv hN.sm with ⟨-, rfl⟩ | ⟨h6, -⟩
            · cases g2 with | cons g3 _ => cases g3 with | app _ _ => exact k2 _ rfl
            · subst h6; exact hN.sm.fh h.fc

end

end RuleTr
