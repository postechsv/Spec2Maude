import Spec2MaudeLean.FunNu

/-!
# A definition with one clause has the same results in Maude (step H7 of `PLAN.md`)

`FnOk`: what the test of a definition establishes. `fun_correct`: the statement, in both
directions. Maude → IL needs that the arguments carry plain type names as annotations (`Cl`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The definition `$x` and the operator `f`. -/
structure FnOk (S : Store) (M : Module) (R : Rep) (K : List Name) (T : SrtT) (A : List Id) (C : Id → Name → List Typ → Typ → Prop) (inputs : List Typ) (Q : TrP) (x : Id) (f : Name × Name)
    (ps₀ : List Param) (t₀ : Typ) (qv : List (Id × Typ)) (ps : List Exp) (b : Exp) (Ps : List Term) (B : Term) (Os : List (List Occ))
    (O : List VE) (st : Stmt) : Prop where
  hx : lookupFun S x = some ⟨ps₀, t₀, [.mk (qps qv) (ps.map .exp) (.mk b [])]⟩
  hexp : ∀ p ∈ ps₀, isExpParam p = true
  hin : ∀ y τ, Param.exp y τ ∈ ps₀ → τ ∈ inputs
  ne : ps ≠ []
  l₁ : ps.length = (paramTypes ps₀).length
  l₂ : Ps.length = ps.length
  l₃ : Os.length = ps.length
  tyP : ∀ τ ∈ paramTypes ps₀, TyOk S τ ∧ gt S τ = true
  pt : ∀ i (h₁ : i < (paramTypes ps₀).length) (h₂ : i < ps.length), patT S qv (paramTypes ps₀)[i] ps[i] = true
  pp : ∀ p ∈ ps, pat p = true
  nd : (ps.flatMap evars).Nodup
  tr : ∀ i (h₁ : i < (paramTypes ps₀).length) (h₂ : i < ps.length) (h₃ : i < Ps.length) (h₄ : i < Os.length),
    Tr S R (qv.map (·.1)) Q false (paramTypes ps₀)[i] ps[i] [Ps[i]] Os[i]
  ov : Os.flatten = O.map .var
  ok : ∀ v ∈ O, v.k = .own ∧ (v.y, v.τ) ∈ qv ∧ SrtV M R T v
  oiv : (Os.flatten.flatMap Occ.iv).Nodup
  omv : (Os.flatten.flatMap Occ.mv).Nodup
  cov : ∀ q ∈ qv, q.1 ∈ ps.flatMap evars
  qok : ∀ q ∈ qv, TyOk S q.2 ∧ gt S q.2 = true ∧ nmT q.2 = true
  qnd : (qv.map (·.1)).Nodup
  ins : ∀ e ∈ b :: ps, insB (qv.map (·.1)) e = true
  fl : flat b = true
  body : BoN S M R K A O C t₀ b B
  hst : st ∈ M.eqs
  how : ¬ IsOwise st
  hl : st.lhs = .app f.1 Ps
  hr : st.rhs = B
  hc : st.cond = []
  bnd : ∀ v, v ∈ st.lhs.vars ↔ v ∈ Os.flatten.flatMap Occ.mv
  uniq : ∀ q ∈ M.eqs, topOp q.lhs = some f.1 → q.lhs = st.lhs
  free : FreeOp M f.1 (fun _ => True) ∨ (freeB M K "__" f.1 = true ∧ ∀ d ∈ M.ops, d.name = f.1 → ¬ IsSpecial d)
  rl : ¬ RlHead M f.1
  en : R.encName f.1 = false

theorem paramTup_get : ∀ {ps : List Param}, (∀ p ∈ ps, isExpParam p = true) →
    ∃ tbs, paramTup ps = .tup tbs ∧ tbs.map TypBind.t = paramTypes ps ∧ (paramTypes ps).length = ps.length
  | [], _ => ⟨[], rfl, rfl, rfl⟩
  | .exp y t :: ps, h => by
    obtain ⟨tbs, h1, h2, h3⟩ := paramTup_get fun p hp => h p (.tail _ hp)
    simp only [paramTup, Typ.tup.injEq] at h1
    exact ⟨.mk y t :: tbs, by simp [paramTup, h1], by simp [paramTypes, TypBind.t] at h2 ⊢; exact h2, by simp [paramTypes] at h3 ⊢; exact h3⟩
  | .typ _ :: _, h | .fun_ .. :: _, h | .gram .. :: _, h => by have := h _ (.head _); simp [isExpParam] at this

/-- What the module and the store satisfy (established by `check`). -/
structure EnvOk (S : Store) (M : Module) (E : Engine) (c : Cert) (R : Rep) (K : List Name) (T : SrtT) (A Ns F' : List Id) (Q : TrP)
    (fr : Id → Prop) : Prop where
  hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs
  hE : E.Sound M
  hrp : ∀ g, RlHead M g → PosOk M g
  hrr : ∀ r ∈ M.rls, topOp r.lhs ≠ none
  hp : ∀ g, EqHead M g → PosOk M g
  hrl : ∀ g, RlHead M g → R.encName g = false
  hMo : ModOk M R
  hen : EncOk S M E c
  hc : c.enc = Enc R .own
  bd : BdM M E R K T A
  wm : WrM M E R K T A
  rd : ∀ g ∈ rdOps, EqHead M g ∧ ¬ RlHead M g
  hU : UniqS S
  hFr : FrOk R F'
  hQ : Q.a = (· ∈ A)
  hQb : Q.b = (· ∈ semis M R K A)
  hQq : ∀ P, Q.q P → QOk M R STs (freeB M K "__" · = true) P
  sq : SeqEq M "__" R.nilT
  gT : GtS S
  gG : GoodS S Ns
  rdN : ∀ g ∈ rdOps, R.encName g = false
  ratN : ¬ RlHead M "#rat"

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id}
  {Q : TrP} {x : Id} {f : Name × Name} {ps₀ : List Param} {t₀ : Typ} {qv : List (Id × Typ)} {ps : List Exp} {b : Exp} {Ps : List Term} {B : Term}
  {Os : List (List Occ)} {O : List VE} {st : Stmt} {C : Id → Name → List Typ → Typ → Prop}

theorem stkK_W (hv : EnvOk S M E c R K T A Ns F' Q fr) {P : Term} (h : StkK M E R P) : StkW M E R P := by
  obtain ⟨u, h1, h2, h3, -, g, hg, h4⟩ := h
  have hn : ∀ g ∈ rdOps, R.encName g = false := hv.rdN
  exact ⟨u, h1, h2, fun g' hg' => h3 g' (hv.hrl g' hg') (fun h => (hv.rd g' h).2 hg') fun h => hv.ratN (h ▸ hg'), g, hv.hp g (hv.rd g hg).1, hn g hg, h4⟩

theorem stk_result (hv : EnvOk S M E c R K T A Ns F' Q fr) (hs : EqStar M E t P) (h : StkW M E R P) : ¬ MaudeResults M E c τ t v := by
  obtain ⟨u, h1, h2, h3, g, hg, hge, h4⟩ := h
  exact no_result hv.hE hv.hrp hv.hrr hv.hMo hv.hc (hs.trans' h1) h2 hg hge h4 h3

/-- **The definition has the same results.** `ws`: the arguments with well-typed annotations. -/
theorem fun_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (h : FnOk S M R K T A C c.inputTypes Q x f ps₀ t₀ qv ps b Ps B Os O st) {k : ℕ}
    (hK : ∀ e ∈ b :: ps, szE k e < k) {vs ws : List Exp} {ts : List Term} (henc : EncAll c (paramTypes ps₀) vs ts)
    (hsw : SameVal (.tup vs) (.tup ws)) (hw : WT fr bi S (paramTup ps₀) (.tup ws)) (v : Exp) :
    ((∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v') → MaudeResults M E c t₀ (callTerm f ts) v) ∧
    (Cl fr (.tup ws) → MaudeResults M E c t₀ (callTerm f ts) v → ∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v') := by
  classical
  obtain ⟨hτ, hvt, hall⟩ := henc
  have hN := hv.bd.sk.hN
  have hma : MaOk M R STs (freeB M K "__" · = true) Q.a Q.b := by rw [hv.hQ, hv.hQb]; exact hv.bd.ma
  have l₁ := h.l₁
  have l₂ := h.l₂
  have l₃ := h.l₃
  obtain ⟨hlw, hsi⟩ : vs.length = ws.length ∧ ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), SameVal vs[i] ws[i] := by
    cases hsw with | tup hl h => exact ⟨hl, h⟩
  have henc : ∀ i (h₁ : i < (paramTypes ps₀).length) (h₂ : i < vs.length) (h₃ : i < ts.length), Enc R .own (paramTypes ps₀)[i] vs[i] ts[i] :=
    fun i h₁ h₂ h₃ => hv.hc ▸ hall i h₁ h₂ h₃
  have hencw : ∀ i (h₁ : i < (paramTypes ps₀).length) (h₂ : i < ws.length) (h₃ : i < ts.length), Enc R .own (paramTypes ps₀)[i] ws[i] ts[i] :=
    fun i h₁ h₂ h₃ => enc_sameVal (henc i h₁ (by omega) h₃) (hsi i (by omega) h₂)
  have hvv : ∀ v ∈ vs, IsVal v := by
    intro v hm; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm; exact enc_val (henc i (by omega) hi (by omega))
  have hss : ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), strip vs[i] = strip ws[i] := fun i h₁ h₂ => sameVal_strip (hsi i h₁ h₂)
  have hwi : ∀ i (h₁ : i < ws.length) (h₂ : i < (paramTypes ps₀).length), WT fr bi S (paramTypes ps₀)[i] ws[i] := by
    obtain ⟨tbs, h1, h2, -⟩ := paramTup_get h.hexp
    rw [h1] at hw
    have h3 : ∀ i (h₁ : i < tbs.length) (h₂ : i < (paramTypes ps₀).length), tbs[i].t = (paramTypes ps₀)[i] := by
      intro i h₁ h₂; simp only [← h2, List.getElem_map]
    have h4 : tbs.length = (paramTypes ps₀).length := by rw [← h2]; simp
    obtain ⟨-, h5⟩ := wt_tup_ok (fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      rw [h3 i hi (by omega)]; exact (h.tyP _ (List.getElem_mem _)).1) hw
    intro i h₁ h₂; rw [← h3 i (by omega) h₂]; exact h5 i h₁ (by omega)
  have hpw : ∀ {η : Id → Exp}, ps.map (ist η) = vs.map strip ↔ ∀ i (h₁ : i < ws.length) (h₂ : i < ps.length), strip ws[i] = ist η ps[i] := by
    intro η
    constructor
    · intro he i h₁ h₂
      have := congrArg (·[i]?) he
      simp [h₂, show i < vs.length by omega] at this
      rw [← hss i (by omega) h₁, this]
    · intro he
      refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
      simp only [List.length_map] at h₁ h₂
      simp only [List.getElem_map]; rw [hss i h₂ (by omega), he i (by omega) h₁]
  have hcs : ∀ {v'}, CallEval fr bi S x (vs.map .exp) v' → ∃ η, ps.map (ist η) = vs.map strip ∧ Den fr bi S [] (ρv η) b (strip v') := by
    intro v' hce
    refine call_sound h.hx (by simp [ExpPs, qps, isExpParam]) (by omega) (fun v hm => isVal_data (hvv v hm)) h.pp h.nd (fun i h₁ h₂ => ?_) h.fl hce.1 hce.2
    rw [hss i h₁ (by omega)]
    exact rop_pat hv.gG hv.gT (fun q hq => (h.qok q hq).2.1) _ _ _ _ le_rfl (h.pt i (by omega) h₂)
      (wt_vx hv.gT (hwi i (by omega) (by omega)) (h.tyP _ (List.getElem_mem _)).2)
  have hcall : callTerm f ts = .app f.1 ts := by
    obtain ⟨f₁, f₂⟩ := f
    cases ts with
    | nil => have := List.length_pos_iff.mpr h.ne; have h0 : vs.length = 0 := hvt; omega
    | cons => rfl
  rw [hcall]
  have hinj : ∀ {τ v v' t t'}, Enc R .own τ v t → Enc R .own τ v' t' → AxEq M t t' → SameVal v v' := by
    intro τ v v' t t' h h'; exact hv.hen.inj (by rw [hv.hc]; exact h) (by rw [hv.hc]; exact h')
  have hfn : ∀ {τ v v' t t'}, SameVal v v' → Enc R .own τ v t → Enc R .own τ v' t' → AxEq M t t' := by
    intro τ v v' t t' hs h h'; exact hv.hen.fn hs (by rw [hv.hc]; exact h) (by rw [hv.hc]; exact h')
  by_cases hm : ∃ η, ps.map (ist η) = vs.map strip
  · -- the patterns match
    obtain ⟨η₀, hm⟩ := hm
    have hm' := hpw.mp hm
    have hA : ∀ y, ∃ a, IsVal a ∧ ∀ q ∈ qv, q.1 = y → WT fr bi S q.2 a ∧ (Cl fr (.tup ws) → Cl fr a) ∧ strip a = η₀ y := by
      intro y
      by_cases hy : ∃ q ∈ qv, q.1 = y
      · obtain ⟨q, hq, rfl⟩ := hy
        obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp (h.cov q hq)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨a, h1, h2, h3⟩ := wt_pat _ _ _ _ le_rfl (h.pt i (by omega) hi) (hwi i (by omega) (by omega)) (hm' i (by omega) hi) q hq hyp
        refine ⟨a, wt_val h1, fun q' hq' he => ?_⟩
        obtain rfl := map_nodup_inj h.qnd hq' hq he
        exact ⟨h1, fun hc => h2 (cl_tup hc _ (List.getElem_mem _)), h3⟩
      · exact ⟨.bool true, .bool _, fun q hq he => (hy ⟨q, hq, he⟩).elim⟩
    choose η hηv hη using hA
    let L := qv.map (·.1)
    let ρ : Id → Exp → Prop := fun y w => y ∈ L ∧ w = strip (η y)
    have hη0 : ∀ y ∈ L, strip (η y) = η₀ y := by
      intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact (hη _ q hq rfl).2.2
    have hLv : ∀ i (h₁ : i < ps.length), ∀ y ∈ evars ps[i], y ∈ L := fun i h₁ y hy => by
      exact evars_ins (h.pp _ (List.getElem_mem h₁)) (h.ins _ (.tail _ (List.getElem_mem h₁))) y hy
    -- the values of the variables are represented
    have hOe : ∀ v ∈ O, WT fr bi S v.τ (η v.y) ∧ ∃ t, Enc R .own v.τ (η v.y) t := by
      intro v hvO
      have h1 : Occ.var v ∈ Os.flatten := by rw [h.ov]; exact List.mem_map_of_mem hvO
      obtain ⟨Oi, h2, h3⟩ := List.mem_flatten.mp h1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
      obtain ⟨-, h4, -⟩ := h.ok v hvO
      obtain ⟨h5, -, h6⟩ := hη _ _ h4 rfl
      have h7 := ext_il (Fresh := fr) (Bi := bi) (ρ := fun y w => w = η₀ y) hv.bd.hR hv.hU hv.hFr (h.tr i (by omega) (by omega) (by omega) hi) (fun w x₁ x₂ hw => by
        have : Occ.sub w x₁ x₂ ∈ Os.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem _, hw⟩
        rw [h.ov] at this; simp at this)
      obtain ⟨u, t, -, h8, h9⟩ := h7 ws[i] ts[i] (hwi i (by omega) (by omega)) (hencw i (by omega) (by omega) (by omega)) (by
        rw [hm' i (by omega) (by omega)]; exact den_ist (h.pp _ (List.getElem_mem _)) fun _ _ => rfl) _ h3
      exact ⟨h5, t, enc_sameVal h8 (strip_sameVal (enc_val h8) (hηv _) (by rw [h9, h6]))⟩
    have memO : ∀ {v}, Occ.var v ∈ Os.flatten → v ∈ O := by
      intro v hv; rw [h.ov] at hv; simpa using hv
    obtain ⟨σ, h1, h2, h3, -⟩ := st_ex (fr := fr) (bi := bi) (A := fun _ _ => False) hN hv.bd.srt h.omv (fun v hv => hOe v (memO hv))
      (fun v m hv hk => by rw [(h.ok v (memO hv)).1] at hk; cases hk) (fun v hv => (h.ok v (memO hv)).2.2)
      (fun a ha => by rw [h.ov] at ha; simp at ha)
    have hOA : ∀ o ∈ Os.flatten, OccA fr bi S M R L ρ η σ o ∧ OccP fr bi S M L η σ o := by
      intro o ho
      have := ho; rw [h.ov] at this
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp this
      exact ⟨⟨(h3.var v ho).2, fun w hw => hw.2⟩, trivial⟩
    have hOi : ∀ i (h₁ : i < Os.length), ∀ o ∈ Os[i], OccA fr bi S M R L ρ η σ o ∧ OccP fr bi S M L η σ o := fun i h₁ o ho =>
      hOA o (List.mem_flatten.mpr ⟨_, List.getElem_mem _, ho⟩)
    -- the pattern of the equation matches
    have hP : ∀ i (h₁ : i < Ps.length) (h₂ : i < ts.length), AxEq M (Ps[i].subst σ) ts[i] ∧ ∀ w, Den fr bi S L ρ (ps[i]'(by omega)) w → w = strip (ws[i]'(by omega)) := by
      intro i h₁ h₂
      obtain ⟨P, u, t, h4, h5, h6, h7⟩ := tr_val hma.sm hma.sort (h.tr i (by omega) (by omega) h₁ (by omega)) fun o ho => (hOi i (by omega) o ho).1
      cases h4
      have h8 := h7 _ (den_ist (η := η₀) (h.pp _ (List.getElem_mem (show i < ps.length by omega))) fun y hy => ⟨hLv i _ y hy, (hη0 y (hLv i _ y hy)).symm⟩)
      rw [← hm' i (by omega) (by omega)] at h8
      have h9 := hencw i (by omega) (by omega) h₂
      exact ⟨h6.trans (hfn (strip_sameVal (enc_val h5) (enc_val h9) h8.symm) h5 h9), fun w hw => by rw [h7 w hw, h8]⟩
    have hstep : EqStar M E (.app f.1 ts) (B.subst σ) := by
      have := EqTop.ordinary (E := E) (t := .app f.1 ts) (σ := σ) (σ' := σ) h.hst h.how ⟨⟨h1, fun x => by rw [h2, h.bnd]⟩, by
        rw [h.hl]; simp only [Term.subst]
        refine axEq_app (List.forall₂_iff_get.mpr ⟨by simp [Term.substs_eq_map]; omega, fun i h₁ h₂ => ?_⟩)
        simp only [Term.substs_eq_map, List.get_eq_getElem, List.getElem_map]
        exact (hP i (by simpa [Term.substs_eq_map] using h₁) h₂).1⟩ (by rw [h.hc]; exact .nil)
      rw [h.hr] at this
      exact .step (.top this) (.ax .refl)
    have hVars : Vars M R L O η σ := fun v hvO => by
      obtain ⟨h4, h5, -⟩ := h.ok v hvO
      have h6 := (h3.var v (by rw [h.ov]; exact List.mem_map_of_mem hvO)).2
      exact ⟨List.mem_map_of_mem h5, held_own h4 h6⟩
    -- the results of the call are values of the body
    have hS : ∀ {v'}, CallEval fr bi S x (vs.map .exp) v' → Den fr bi S L ρ b (strip v') := by
      intro v' hce
      obtain ⟨η₁, h4, h5⟩ := hcs hce
      refine (den_restr h.fl (h.ins _ (.head _)) h5).mono ?_
      rintro y w ⟨hy, rfl⟩
      refine ⟨hy, ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp (h.cov q hq)
      rw [hη0 _ hy]
      exact ist_inj (h.pp p hp) (List.map_inj_left.mp (h4.trans hm.symm) p hp) _ hyp
    have hro : ∀ y ∈ L, RecOk fr bi S (η y) := fun y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      exact wt_rec hv.gT (hη _ q hq rfl).1 (h.qok q hq).2.1
    rcases bn_eval (fun hb => ⟨hN, hv.hMo, hv.hrl, hv.bd.canon, hb⟩) hv.wm (fun y _ => hηv y) hro hVars hC (stkK_W hv) h.body with ⟨w, t, h4, h5, h6⟩ | ⟨h4, u, h5, h6⟩
    · have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl (hstep.trans' h5) h4
      constructor
      · rintro ⟨v', hce, hs⟩
        refine hres.mpr (strip_sameVal (enc_val h4) (sameVal_isVal hs hce.2) ?_)
        rw [sameVal_strip hs, h6.1 ρ (fun _ _ h => h.2) _ (hS hce)]
      · intro hcl hmr
        have h7 := hres.mp hmr
        have hvl : IsVal v := by
          obtain ⟨_, _, _, _, _, he, _⟩ := hmr
          rw [hv.hc] at he; exact enc_val he
        have hVv : ∀ y a, VOf L η y a → IsVal a := by rintro y a ⟨h, rfl⟩; exact hηv y
        have hVs : ∀ y a, VOf L η y a → ρ y (strip a) := by rintro y a ⟨h, rfl⟩; exact ⟨h, rfl⟩
        obtain ⟨v', h8, h9⟩ := call_complete (Bi := bi) (η := η) (vs := vs) (w := strip w) h.hx hv.hF hK (fun q hq => (h.qok q hq).1) h.qnd h.ins h.fl
          (fun q hq => by
            obtain ⟨a, b, -⟩ := hη _ q hq rfl
            exact ⟨hηv _, wt_okExp a, (vx_valOf hv.gG hv.gT (wt_vx hv.gT a (h.qok q hq).2.1) (hηv _) (h.qok q hq).2.1).1 (h.qok q hq).2.2, b hcl⟩)
          hvv (by omega) (fun i h₁ h₂ p' hi => by
            obtain ⟨r, hr⟩ := tr_prog hma.sm hma.sort (fun h h' => hinj h h') hv.hF (fun y _ => hηv y) (h.tr i (by omega) h₂ (by omega) (by omega))
              (fun o ho => (hOi i (by omega) o ho).1) (fun o ho => (hOi i (by omega) o ho).2) p' hi
            exact ⟨r, hr, by rw [hss i h₁ (by omega)]; exact (hP i (by omega) (by omega)).2 _ (red_den hi hr hVv hVs)⟩)
          (fun b' hi => h6.2 b' hi)
        exact ⟨v', h8, strip_sameVal hvl h8.2 (by rw [h9, sameVal_strip h7])⟩
    · constructor
      · rintro ⟨v', hce, -⟩
        exact (h4 ρ (fun _ _ h => h.2) _ (hS hce)).elim
      · intro _ hmr; exact (stk_result hv hstep ⟨u, h5, h6⟩ hmr).elim
  · -- they do not match
    constructor
    · rintro ⟨v', hce, -⟩
      obtain ⟨η, h1, -⟩ := hcs hce; exact (hm ⟨η, h1⟩).elim
    · intro _ hmr
      exfalso
      have hhead : EqHead M f.1 := .inl ⟨st, h.hst, by rw [h.hl]; rfl⟩
      have hcts : ∀ g, R.encName g = false → cntL (ind g) ts = 0 := by
        intro g hg
        have : ∀ u ∈ ts, cnt (ind g) u = 0 := by
          intro u hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact enc_cnt hv.hMo (henc i (by omega) (by omega) hi) hg
        clear * - this
        induction ts with
        | nil => rfl
        | cons u ts ih =>
          simp only [cntL, this u (List.mem_cons_self ..), zero_add]
          exact ih fun u hu => this u (List.mem_cons_of_mem _ hu)
      refine no_result hv.hE hv.hrp hv.hrr hv.hMo hv.hc (.ax .refl) ?_ (hv.hp _ hhead) h.en (pos_app_self f.1 ts) (fun g hg => ?_) hmr
      · suffices hcan : (∀ a ∈ ts, Canonical M E a) ∧ NoMatch M f.1 ts by
          rcases h.free with hfr | ⟨hfr, hsp⟩
          · exact hfr.canonical hv.hE hN.hf.eqRooted (fun q hq ht => ⟨Ps, by rw [h.uniq q hq ht, h.hl]⟩) trivial hcan.1 hcan.2
          · exact hN.sm.canonicalA hv.hE hv.sq hfr hsp hcan.1 hcan.2
        refine ⟨fun a ha => ?_, ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          exact hv.bd.canon (henc i (by omega) (by omega) hi)
        · intro q hq Ps' σ hql hσ hb hfm
          have h0 := h.uniq q hq (by rw [hql]; rfl)
          rw [h0, h.hl] at hql
          simp only [Term.app.injEq, true_and] at hql; subst hql
          have hl4 := hfm.length_eq
          have h1 : ∀ i (h₁ : i < Ps.length) (h₂ : i < ts.length), AxEq M (Ps[i].subst σ) ts[i] := by
            intro i h₁ h₂
            have := (List.forall₂_iff_get.mp hfm).2 i (by simpa [Term.substs_eq_map] using h₁) h₂
            simpa [Term.substs_eq_map] using this
          have h2 : ∀ o ∈ Os.flatten, OccM fr bi S M R σ o := by
            intro o ho
            obtain ⟨Oi, h2, h3⟩ := List.mem_flatten.mp ho
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
            have hsub : ∀ o ∈ Os[i], ∃ v, o = .var v := fun o ho => by
              have : o ∈ Os.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem _, ho⟩
              rw [h.ov] at this; obtain ⟨v, -, rfl⟩ := List.mem_map.mp this; exact ⟨v, rfl⟩
            exact ext_ma (F' := F') hv.bd.hR hv.hU hma hinj hv.hQq (h.tr i (by omega) (by omega) (by omega) hi)
              (fun w x₁ x₂ hw => by obtain ⟨_, h⟩ := hsub _ hw; cases h) (fun o ho => by obtain ⟨_, rfl⟩ := hsub _ ho; trivial)
              (fun o ho => by obtain ⟨_, rfl⟩ := hsub _ ho; trivial) _ _ _ rfl (hwi i (by omega) (by omega)) (hencw i (by omega) (by omega) (by omega))
              (h1 i (by omega) (by omega)) o h3
          obtain ⟨η, h3, -⟩ := eta_ma (fun _ => .bool true) h.oiv h2
          refine hm ⟨fun y => strip (η y), hpw.mpr fun i h₁ h₂ => ?_⟩
          obtain ⟨P, u, t, h4, h5, h6, h7⟩ := tr_val (Fresh := fr) (Bi := bi) (ρ := fun y w => w = strip (η y)) hma.sm hma.sort
            (h.tr i (by omega) h₂ (by omega) (by omega)) fun o ho => by
              have ho' : o ∈ Os.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem _, ho⟩
              have := ho'; rw [h.ov] at this
              obtain ⟨v, -, rfl⟩ := List.mem_map.mp this
              exact ⟨(h3.var v ho').2, fun _ h => h⟩
          cases h4
          rw [h7 _ (den_ist (η := fun y => strip (η y)) (h.pp _ (List.getElem_mem h₂)) fun _ _ => rfl)]
          exact (sameVal_strip (hinj h5 (hencw i (by omega) h₁ (by omega)) (h6.symm.trans (h1 i (by omega) (by omega))))).symm
      · have hgf : f.1 ≠ g := fun he => h.rl (he ▸ hg)
        simp only [cnt, ind, ite_eq_right_iff.mpr (fun h => absurd h hgf), hcts g (hv.hrl g hg)]

end

end RuleTr
