import Spec2MaudeLean.FunXc
import Spec2MaudeLean.MtCl

/-!
# Calls of closed definitions in bodies (step H7 of `PLAN.md`)

`CalOk`: what the evaluation of a body needs of a called definition: for represented arguments, the call and
its Maude term have the same value, or the call has none and the term is stuck. `cal_closed`: closed definitions
(`$signif(32) = 23`) whose patterns are numbers, truth values or texts satisfy it.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- `P` leads to a term that does not reduce and represents no value. -/
def StkW (M : Module) (E : Engine) (R : Rep) (P : Term) : Prop :=
  ∃ u, EqStar M E P u ∧ Canonical M E u ∧ (∀ g, RlHead M g → cnt (ind g) u = 0) ∧ ∃ g, PosOk M g ∧ R.encName g = false ∧ 0 < cnt (ind g) u

/-- Operators that occur in no value and in no stuck number. -/
def gone : List Name := ["_/_", "_xor_", "_and_"]

/-- The called definition `$x : τs → τ` and its operator `g`. -/
def CalOk (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (E : Engine) (R : Rep) (x : Id) (g : Name) (τs : List Typ) (τ : Typ) : Prop :=
  ∀ (vs : List Exp) (ts : List Term), vs.length = τs.length → ts.length = τs.length →
    (∀ i (h₁ : i < τs.length) (h₂ : i < vs.length) (h₃ : i < ts.length), Enc R .own τs[i] vs[i] ts[i]) →
    (∃ w t, Enc R .own τ w t ∧ EqStar M E (.app g ts) t ∧ ∀ vs' : List Exp, (∀ v ∈ vs', IsVal v) → vs'.map strip = vs.map strip →
        (∀ L ρ u, Den fr bi S L ρ (.call x (vs'.map .exp)) u → u = strip w) ∧ ∃ r, CallEval fr bi S x (vs'.map .exp) r ∧ strip r = strip w) ∨
      ((∀ vs' : List Exp, (∀ v ∈ vs', IsVal v) → vs'.map strip = vs.map strip → ∀ L ρ u, ¬ Den fr bi S L ρ (.call x (vs'.map .exp)) u) ∧ ∃ u, EqStar M E (.app g ts) u ∧ StkW M E R u ∧
        Canonical M E u ∧ (∀ s, isKind s = false → ¬ HasSort M u s) ∧ (∀ h, RlHead M h → cnt (ind h) u = 0) ∧
        (g ∉ gone → ∀ h ∈ gone, R.encName h = false → cnt (ind h) u = 0))

def isAt : Exp → Bool
  | .num _ | .bool _ | .text _ => true
  | _ => false

theorem isAt_eq (h : isAt e = true) : isData e = true ∧ strip e = e ∧ pt e = true ∧ core e = true ∧ pvs e = [] ∧ ∀ η, ish η e = e := by
  cases e <;> simp [isAt] at h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {R : Rep}

/-- The results of the clauses of a closed definition. -/
theorem den_closed {vs : List Exp} (hv : ∀ v ∈ vs, isAt v = true) : ∀ {ents : List Ent}, (∀ e ∈ ents, e.ps.length = vs.length ∧ (∀ p ∈ e.ps, isAt p = true) ∧ isData e.r = true) →
    ∀ {L ρ u}, Den fr bi S L ρ (.match_ (vs.map .exp) (ents.map Ent.clause)) u → ∃ e ∈ ents, vs = e.ps ∧ u = strip e.r := by
  letI F : Flag := ⟨True⟩
  intro ents he L ρ u hD
  have hat : ∀ e : Exp, isAt e = true → wn fr bi S e := fun e h => by cases e <;> simp [isAt] at h <;> simp [wn]
  have hs : ∀ (η : Id → Exp) (ps : List Exp), (∀ p ∈ ps, isAt p = true) → ps.map (ish η) = ps := fun η ps h => by
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun p hp => (isAt_eq (h p hp)).2.2.2.2.2 η
  have key : ∀ {l : List Ent}, (∀ e ∈ l, e ∈ ents) → CsG fr bi S (fun u => ∃ e ∈ ents, vs = e.ps ∧ u = strip e.r) vs (l.map Ent.clause) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons e l ih =>
      obtain ⟨h1, h2, h3⟩ := he e (hl e (.head _))
      refine .cons (qs := []) ⟨by simp, by simp [nm], h1, fun p hp => ⟨(isAt_eq (h2 p hp)).2.2.1, hat p (h2 p hp)⟩, ?_, fun p hp x hx => ?_, noc_nom _ le_rfl (noc_data h3), by simp [IfE], .inr rfl⟩
        (fun η _ hm L ρ _ _ w hD => ⟨e, hl e (.head _), ?_, hD.data_eq h3⟩) fun _ => ih fun e he => hl e (.tail _ he)
      · have : e.ps.flatMap pvs = [] := by simpa using fun p hp => (isAt_eq (h2 p hp)).2.2.2.2.1
        rw [this]; exact .nil
      · rw [(isAt_eq (h2 p hp)).2.2.2.2.1] at hx; simp at hx
      · rw [← hm, hs η _ h2]
  exact cs_sound (Q := fun u => ∃ e ∈ ents, vs = e.ps ∧ u = strip e.r) trivial (fun v h => (isAt_eq (hv v h)).1)
    ⟨fun a h => ⟨(isAt_eq (hv a h)).2.2.2.1, hat a (hv a h), (isAt_eq (hv a h)).2.2.2.2.1⟩, hs _ _ hv⟩ (key fun _ h => h) hD

theorem strip_at {v e : Exp} (h : strip v = strip e) (he : isAt e = true) : v = e := by
  rw [(isAt_eq he).2.1] at h
  cases e <;> simp [isAt] at he
  all_goals (cases v with
    | opt o => cases o <;> simp [strip] at h
    | _ => simp_all [strip])

/-- The values of a call. -/
theorem den_call {vs' : List Exp} {ps : List Param} {t : Typ} {cls : List Clause} (hx : lookupFun S x = some ⟨ps, t, cls⟩) (hne : cls ≠ []) (hv : ∀ v ∈ vs', isAt v = true)
    (hD : Den fr bi S L ρ (.call x (vs'.map .exp)) u) : ∃ L' ρ', Den fr bi S L' ρ' (.match_ (vs'.map .exp) cls) u := by
  cases hD with
  | other h => simp [known] at h
  | callB _ _ _ _ hx' => rw [hx] at hx'; cases hx'; exact absurd rfl hne
  | @call _ _ _ _ _ _ L' ρ' _ _ vs hl ha hd hvv hx' h =>
    rw [hx] at hx'; cases hx'
    have : vs = vs'.map .exp := by
      refine List.ext_getElem hl.symm fun i a b => ?_
      obtain ⟨v, h1⟩ := hvv i b a ⟨_, by rw [List.getElem_map]⟩
      simp only [List.length_map] at b
      have h2 := ha i (by simpa using b) a _ v (by rw [List.getElem_map]) h1
      have h3 := hv _ (List.getElem_mem b)
      rw [List.getElem_map, h1]
      exact congrArg _ (strip_at (h2.data_eq (isAt_eq h3).1) h3)
    subst this; exact ⟨_, _, h⟩

theorem cntL_enc (hMo : ModOk M R) {τs : List Typ} {vs : List Exp} {ts : List Term} (h₁ : vs.length = τs.length) (h₂ : ts.length = τs.length)
    (henc : ∀ i (h₁ : i < τs.length) (h₂ : i < vs.length) (h₃ : i < ts.length), Enc R .own τs[i] vs[i] ts[i]) {g : Name} (hg : R.encName g = false) : cntL (ind g) ts = 0 := by
  have : ∀ u ∈ ts, cnt (ind g) u = 0 := by
    intro u hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact enc_cnt hMo (henc i (by omega) (by omega) hi) hg
  clear * - this
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    simp only [cntL, this u (List.mem_cons_self ..), zero_add]
    exact ih fun u hu => this u (List.mem_cons_of_mem _ hu)

/-- **A closed definition can be called.** -/
theorem cal_closed (hE : E.Sound M) (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none) (hR : RepWF R) (hMo : ModOk M R)
    (hh : ∀ g, EqHead M g → g ≠ "-_" → R.encName g = false) {inputs : List Typ} {ps : List Param} {t : Typ} {ents : List Ent} (h : ClosedOk S M R inputs x f ps t ents)
    (hat : ∀ e ∈ ents, ∀ p ∈ e.ps, isAt p = true) (hty : ∀ τ ∈ paramTypes ps, ∀ v t, Enc R .own τ v t → isAt v = true) (hpos : paramTypes ps ≠ []) (hfr : FreeOp M f.1 fun _ => True)
    (hkr : (∀ d ∈ M.ops, d.name = f.1 → isKind d.range = true) ∨ ∀ (vs : List Exp) (ts : List Term), vs.length = (paramTypes ps).length → ts.length = (paramTypes ps).length →
      (∀ i (h₁ : i < (paramTypes ps).length) (h₂ : i < vs.length) (h₃ : i < ts.length), Enc R .own (paramTypes ps)[i] vs[i] ts[i]) → ∃ e ∈ ents, vs = e.ps) :
    CalOk fr bi S M E R x f.1 (paramTypes ps) t := by
  obtain ⟨hl, hne, hexp, hin, hent, hnodup, hfeq, hplain, hneg, hspec, hrl, hrlenc⟩ := h
  intro vs ts hlv hlt henc
  have hv : ∀ w ∈ vs, isAt w = true := by
    intro w hw; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact hty _ (List.getElem_mem (by omega)) _ _ (henc i (by omega) hi (by omega))
  have hcal : ∀ {Ps : List Term}, Ps ≠ [] → callTerm f Ps = .app f.1 Ps := by
    intro Ps h; obtain ⟨f₁, f₂⟩ := f; cases Ps with
    | nil => exact absurd rfl h
    | cons => rfl
  have hts : ts ≠ [] := by rintro rfl; exact hpos (List.length_eq_zero_iff.mp hlt.symm)
  have hPs : ∀ e ∈ ents, e.Ps ≠ [] := fun e he h0 => by
    have h1 := (hent e he).2.2.2.1; have h2 := (hent e he).1
    rw [h0, List.length_nil] at h1; exact hpos (List.length_eq_zero_iff.mp (by omega))
  have hstr : ∀ {vs' : List Exp}, vs'.map strip = vs.map strip → vs' = vs := by
    intro vs' h
    obtain ⟨h1, h2⟩ := map_getElem_eq h
    exact List.ext_getElem h1 fun i a b => strip_at (h2 i a b) (hv _ (List.getElem_mem _))
  have hdat : ∀ e ∈ ents, e.ps.length = vs.length ∧ (∀ p ∈ e.ps, isAt p = true) ∧ isData e.r = true := fun e he =>
    ⟨by rw [(hent e he).1, hlv], hat e he, (ck_patE (hent e he).2.2.1).1⟩
  have hcls : ents.map Ent.clause ≠ [] := by simpa using hne
  have hden : ∀ {L ρ u}, Den fr bi S L ρ (.call x (vs.map .exp)) u → ∃ e ∈ ents, vs = e.ps ∧ u = strip e.r := by
    intro L ρ u hD
    obtain ⟨L', ρ', h⟩ := den_call hl hcls hv hD
    exact den_closed hv hdat h
  have L1 : ∀ e ∈ ents, vs = e.ps → ts = e.Ps := by
    intro e he hm
    obtain ⟨hl₁, hps, _, hl₂, hP, _⟩ := hent e he
    refine List.ext_getElem (by omega) fun i h₁ h₂ => ?_
    have hs : SameVal vs[i] (chk e.ps[i]) := by
      refine strip_sameVal (enc_val (henc i (by omega) (by omega) h₁)) (ck_val (hps _ (List.getElem_mem _))) ?_
      rw [ck_strip (hps _ (List.getElem_mem _))]; simp [hm]
    exact enc_det hR (henc i (by omega) (by omega) h₁) hs (hP i (by omega) (by omega) h₂)
  by_cases hex : ∃ e ∈ ents, vs = e.ps
  · obtain ⟨e, he, hm⟩ := hex
    obtain ⟨_, hps, hckr, _, _, hRt, hnv, q, hq, hql, hqr, hqc, hqo⟩ := hent e he
    have hu : ∀ e' ∈ ents, vs = e'.ps → e' = e := fun e' he' hm' => nodup_map_inj hnodup e' he' e he ((L1 e' he' hm').symm.trans (L1 e he hm))
    refine .inl ⟨chk e.r, e.Rt, hRt, ?_, fun vs' hv' hs => ?_⟩
    · have := EqStep.top (E := E) (EqTop.ordinary (t := callTerm f ts) (σ := []) (σ' := []) hq hqo
        ⟨⟨fun _ _ _ h => by simp at h, fun x => by simp [hql, callTerm_vars f e.Ps hnv]⟩, by rw [subst_nil, hql, L1 e he hm]; exact .refl⟩
        (by rw [hqc]; exact .nil))
      rw [subst_nil, hqr, hcal hts] at this
      exact .step this (.ax .refl)
    · obtain rfl := hstr hs
      refine ⟨fun L ρ u hD => ?_, chk e.r, ?_, rfl⟩
      · obtain ⟨e', he', h1, rfl⟩ := hden hD
        rw [hu e' he' h1, ck_strip hckr]
      · refine callEval_complete hl (fun c' hc' => ?_) (fun ps' r' hm' hmatch => ?_) hv' (List.mem_map_of_mem he) (by rw [hm])
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc'
          obtain ⟨hl₁, hps, hr, _⟩ := hent e' he'
          exact ⟨e'.ps, e'.r, rfl, by omega, hps, hr⟩
        · obtain ⟨e', he', heq⟩ := List.mem_map.mp hm'
          simp only [Ent.clause, Clause.mk.injEq, ExpPrems.mk.injEq, true_and, and_true] at heq
          obtain ⟨h1, rfl⟩ := heq
          obtain rfl := map_exp_inj h1
          obtain ⟨g1, g2⟩ := map_getElem_eq hmatch
          rw [hu e' he' (List.ext_getElem g1 fun i a b => strip_at (g2 i a b) (hat e' he' _ (List.getElem_mem _)))]
  · have hkr := hkr.resolve_right fun h => hex (h vs ts hlv hlt henc)
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, _, _, _, _, _, q₀, hq₀, hql₀, _⟩ := hent e₀ he₀
    have hfEq : EqHead M f.1 := .inl ⟨q₀, hq₀, by rw [hql₀, hcal (hPs e₀ he₀)]; rfl⟩
    have hcan : Canonical M E (.app f.1 ts) := by
      refine hfr.canonical hE hr (fun q hq ht => ?_) trivial (fun a ha => ?_) ?_
      · obtain ⟨-, e, he, h1⟩ := hfeq q hq ht; exact ⟨e.Ps, by rw [h1, hcal (hPs e he)]⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        exact enc_canonical hMo hE hp hr hh (henc i (by omega) (by omega) hi)
      · intro q hq Ps' σ hql _ _ hfm
        obtain ⟨-, e, he, h1⟩ := hfeq q hq (by rw [hql]; rfl)
        rw [hql, hcal (hPs e he)] at h1
        simp only [Term.app.injEq, true_and] at h1; subst h1
        obtain ⟨hl₁, hps, _, hl₂, hP, _, hnv, _⟩ := hent e he
        rw [substs_noVars σ _ hnv] at hfm
        refine hex ⟨e, he, List.ext_getElem (by omega) fun i a b => ?_⟩
        have h2 := (List.forall₂_iff_get.mp hfm).2 i (by omega) (by omega)
        have h3 := enc_inj hR hMo (henc i (by omega) a (by omega)) (hP i (by omega) b (by omega)) (axEq_obs hMo.obsOk h2.symm)
        exact strip_at (by rw [sameVal_strip h3, ck_strip (hps _ (List.getElem_mem _))]) (hat e he _ (List.getElem_mem _))
    have hcz : ∀ g, f.1 ≠ g → R.encName g = false → cnt (ind g) (.app f.1 ts) = 0 := fun g hgf hg => by
      simp only [cnt, ind, ite_eq_right_iff.mpr (fun h => absurd h hgf), cntL_enc hMo hlv hlt henc hg]
    have hrz : ∀ g, RlHead M g → cnt (ind g) (.app f.1 ts) = 0 := fun g hg => hcz g (fun he => hrl (he ▸ hg)) (hrlenc g hg)
    refine .inr ⟨fun vs' _ hs L ρ u hD => ?_, _, .ax .refl, ⟨_, .ax .refl, hcan, hrz, f.1, hp _ hfEq, hh _ hfEq hneg, pos_app_self _ _⟩, hcan, fun s hs h => ?_, hrz, fun h0 h hh => hcz h fun he => h0 (he ▸ hh)⟩
    · obtain rfl := hstr hs
      obtain ⟨e, he, h1, -⟩ := hden hD; exact hex ⟨e, he, h1⟩
    · exact hfr.toFreeOpN.noSort (fun _ _ d hd hn hk => by rw [hkr d hd hn] at hk; cases hk) h hs _ rfl trivial

end

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {R : Rep}

/-! ## Bodies -/

variable {L : List Id} {η : Id → Exp} {K : List Name} {T : SrtT} {A : List Id} {O : List VE} {σ : Maude.Subst} {C : Id → Name → List Typ → Typ → Prop}

/-- A body, or a call of a definition in `C` for readings of the arguments. -/
inductive BoT (S : Store) (M : Module) (R : Rep) (K : List Name) (A : List Id) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) : Typ → Exp → Term → Prop
  | xt (h : XT S M R K A O τ e P) : BoT S M R K A O C τ e P
  | call {es : List Exp} {τs : List Typ} {Ps : List Term} (hc : C x g τs τ) (hl : es.length = τs.length) (hl' : Ps.length = τs.length)
      (h : ∀ i (h₁ : i < τs.length) (h₂ : i < es.length) (h₃ : i < Ps.length), AccT R O τs[i] es[i] Ps[i]) :
      BoT S M R K A O C τ (.call x (es.map .exp)) (.app g Ps)

theorem call_args_red : ∀ {es rs : List Exp}, es.length = rs.length → All2 (fun p r => Holds fr bi (.reduceExp S p (some r))) es rs → ∀ pre : List Exp,
    Holds fr bi (.reduceExp S (.call x ((pre ++ es).map .exp)) (some (.call x ((pre ++ rs).map .exp))))
  | [], [], _, _, _ => .reduceExp_refl
  | p :: ps, r :: rs, hl, h, pre => by
    have h0 : Holds fr bi (.reduceExp S p (some r)) := h 0 (by simp) (by simp)
    refine reduce_trans (reduce_lift (fun e => .call x ((pre ++ e :: ps).map .exp)) (fun {e e'} he => ?_) h0) ?_
    · have := Holds.stepExp_CALL_ctx (Fresh := fr) (Bi := bi) (S := S) (x := x) (as := (pre ++ e :: ps).map .exp) (n := pre.length) (by simp) (.stepArg_EXP_ctx he)
      simpa [List.map_set] using this
    · have := call_args_red (x := x) (by simpa using hl) (fun i a b => h (i + 1) (by simpa using a) (by simpa using b)) (pre ++ [r])
      simpa using this

/-- A call whose arguments have values. -/
theorem call_eval' {es : List Exp} {τs : List Typ} {Ps : List Term}
    (hc : CalOk fr bi S M E R x g τs τ) (hl : es.length = τs.length) (hl' : Ps.length = τs.length)
    (hA : ∀ i, i < τs.length → ∃ v : Exp × Term, ∀ (h₁ : i < τs.length) (h₂ : i < es.length) (h₃ : i < Ps.length), Enc R .own τs[i] v.1 v.2 ∧ EqStar M E (Ps[i].subst σ) v.2 ∧ EV fr bi S L η es[i] (strip v.1)) :
    (∃ v t, Enc R .own τ v t ∧ EqStar M E (Term.subst σ (.app g Ps)) t ∧ EV fr bi S L η (.call x (es.map .exp)) (strip v)) ∨ (NoV fr bi S L η (.call x (es.map .exp)) ∧
      ∃ u, EqStar M E (Term.subst σ (.app g Ps)) u ∧ StkW M E R u ∧ Canonical M E u ∧ (∀ s, isKind s = false → ¬ HasSort M u s) ∧
        (∀ h, RlHead M h → cnt (ind h) u = 0) ∧ (g ∉ gone → ∀ h ∈ gone, R.encName h = false → cnt (ind h) u = 0)) := by
  obtain ⟨vt, hlv, hvt⟩ := Encode.choose_list hA
  have g1 : ∀ i (h₁ : i < vt.length), _ := fun i h₁ => hvt i h₁ (by omega) (by omega) (by omega)
  have hstar : EqStar M E (Term.subst σ (.app g Ps)) (.app g (vt.map (·.2))) := by
    have hsub : Term.subst σ (.app g Ps) = .app g (Ps.map (Term.subst σ)) := by simp [Term.subst, Term.substs_eq_map]
    rw [hsub]
    exact star_all (List.forall₂_iff_get.mpr ⟨by simp; omega, fun i h₁ h₂ => by simpa using (g1 i (by simpa using h₂)).2.1⟩)
  -- the argument values of a denotation, and of an instance
  have hden : ∀ ρ : Id → Exp → Prop, (∀ y w, ρ y w → w = strip (η y)) → ∀ w, Den fr bi S L ρ (.call x (es.map .exp)) w →
      ∃ vs' : List Exp, (∀ v ∈ vs', IsVal v) ∧ vs'.map strip = (vt.map (·.1)).map strip ∧ ∃ L' ρ', Den fr bi S L' ρ' (.call x (vs'.map .exp)) w := by
    intro ρ hρ w hD
    have key : ∀ (vs : List Arg), (es.map Arg.exp).length = vs.length → (∀ i (h₁ : i < (es.map Arg.exp).length) (h₂ : i < vs.length) e v, (es.map Arg.exp)[i] = .exp e → vs[i] = .exp v → Den fr bi S L ρ e (strip v)) →
        (∀ v, Arg.exp v ∈ vs → IsVal v) → (∀ i (h₁ : i < (es.map Arg.exp).length) (h₂ : i < vs.length), (∃ e, (es.map Arg.exp)[i] = .exp e) → ∃ v, vs[i] = .exp v) →
        ∃ vs' : List Exp, vs = vs'.map .exp ∧ (∀ v ∈ vs', IsVal v) ∧ vs'.map strip = (vt.map (·.1)).map strip := by
      intro vs hl₁ ha hd hvv
      have hx : ∀ i (h : i < vs.length), ∃ v, vs[i] = .exp v := fun i h => hvv i (by omega) h ⟨_, by rw [List.getElem_map]⟩
      choose f hf using hx
      have hvs : vs = (List.ofFn fun i : Fin vs.length => f i.1 i.2).map .exp := List.ext_getElem (by simp) fun i a b => by simp [hf i a]
      refine ⟨_, hvs, fun v hm => hd v (by rw [hvs]; exact List.mem_map_of_mem hm), ?_⟩
      simp only [List.length_map] at hl₁
      refine List.ext_getElem (by simp; omega) fun i a b => ?_
      simp only [List.length_map, List.length_ofFn] at a b
      have h1 := ha i (by simpa using hl₁ ▸ a) a es[i] _ (by rw [List.getElem_map]) (hf i a)
      simpa using (g1 i b).2.2.1 ρ hρ _ h1
    cases hD with
    | other h => simp [known] at h
    | call hl ha hd hvv hx h =>
      obtain ⟨vs', rfl, h1, h2⟩ := key _ hl ha hd hvv
      exact ⟨vs', h1, h2, [], fun _ _ => False, .call rfl (fun i a b e v g1 g2 => by rw [g1] at g2; cases g2; exact .data (isVal_data (hd _ (g1 ▸ List.getElem_mem _)))) hd (fun i _ _ h => h) hx h⟩
    | callB hl ha hd hvv hx hb hr =>
      obtain ⟨vs', rfl, h1, h2⟩ := key _ hl ha hd hvv
      exact ⟨vs', h1, h2, [], fun _ _ => False, .callB rfl (fun i a b e v g1 g2 => by rw [g1] at g2; cases g2; exact .data (isVal_data (hd _ (g1 ▸ List.getElem_mem _)))) hd (fun i _ _ h => h) hx hb hr⟩
  rcases hc (vt.map (·.1)) (vt.map (·.2)) (by simpa using hlv) (by simpa using hlv) (fun i a b c => by simpa using (g1 i (by simpa using b)).1) with
    ⟨w, t, h1, h2, h3⟩ | ⟨h1, u, h2, h3⟩
  · refine .inl ⟨w, t, h1, hstar.trans' h2, fun ρ hρ w' hD => ?_, fun e' hi => ?_⟩
    · obtain ⟨vs', a, b, L', ρ', hD'⟩ := hden ρ hρ w' hD
      exact (h3 vs' a b).1 _ _ _ hD'
    · generalize hE : es.map Arg.exp = as at hi
      cases hi with
      | @call _ es₀ es' hl₁ hi =>
        obtain rfl := map_exp_inj hE
        have hR : ∀ i, i < es'.length → ∃ r, ∀ (h : i < es'.length) (h' : i < vt.length), Red fr bi S es'[i] r ∧ strip r = strip vt[i].1 := by
          intro i hi'
          obtain ⟨r, a, b⟩ := (g1 i (by omega)).2.2.2 _ (hi i (by omega) hi')
          exact ⟨r, fun _ _ => ⟨a, b⟩⟩
        obtain ⟨rs, hlr, hrs⟩ := Encode.choose_list hR
        obtain ⟨r, hr, hs⟩ := (h3 rs (fun v hm => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm; exact (hrs i hi (by omega) (by omega)).1.1)
          (List.ext_getElem (by simp; omega) fun i a b => by simp only [List.length_map] at a b; simpa using (hrs i a (by omega) b).2)).2
        exact ⟨r, ⟨hr.2, reduce_trans (call_args_red hlr.symm (fun i a b => (hrs i b a (by omega)).1.2) []) hr.1⟩, hs⟩
  · refine .inr ⟨fun ρ hρ w hD => ?_, u, hstar.trans' h2, h3⟩
    obtain ⟨vs', a, b, L', ρ', hD'⟩ := hden ρ hρ w hD
    exact h1 vs' a b _ _ _ hD'

/-- A call for readings of the arguments. -/
theorem call_eval (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) {es : List Exp} {τs : List Typ} {Ps : List Term}
    (hc : CalOk fr bi S M E R x g τs τ) (hl : es.length = τs.length) (hl' : Ps.length = τs.length)
    (h : ∀ i (h₁ : i < τs.length) (h₂ : i < es.length) (h₃ : i < Ps.length), AccT R O τs[i] es[i] Ps[i]) :
    (∃ v t, Enc R .own τ v t ∧ EqStar M E (Term.subst σ (.app g Ps)) t ∧ EV fr bi S L η (.call x (es.map .exp)) (strip v)) ∨ (NoV fr bi S L η (.call x (es.map .exp)) ∧
      ∃ u, EqStar M E (Term.subst σ (.app g Ps)) u ∧ StkW M E R u ∧ Canonical M E u ∧ (∀ s, isKind s = false → ¬ HasSort M u s) ∧
        (∀ h, RlHead M h → cnt (ind h) u = 0) ∧ (g ∉ gone → ∀ h ∈ gone, R.encName h = false → cnt (ind h) u = 0)) := by
  have hA : ∀ i, i < τs.length → ∃ v : Exp × Term, ∀ (h₁ : i < τs.length) (h₂ : i < es.length) (h₃ : i < Ps.length), Enc R .own τs[i] v.1 v.2 ∧ EqStar M E (Ps[i].subst σ) v.2 ∧ EV fr bi S L η es[i] (strip v.1) := by
    intro i hi
    obtain ⟨v, t, h1, h2, h3⟩ := acc_eval (Fresh := fr) (Bi := bi) (S := S) hM.bd hη hO (h i hi (by omega) (by omega))
    exact ⟨(v, t), fun _ _ _ => ⟨h1, h2, h3⟩⟩
  exact call_eval' hc hl hl' hA

theorem bo_eval (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hro : ∀ y ∈ L, RecOk fr bi S (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (hK : ∀ {P}, StkK M E R P → StkW M E R P) (h : BoT S M R K A O C τ e P) :
    (∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV fr bi S L η e (strip v)) ∨ (NoV fr bi S L η e ∧ StkW M E R (P.subst σ)) := by
  cases h with
  | xt h => exact (xt_eval (Fresh := fr) (Bi := bi) (S := S) hM hη hro hO h).imp id fun ⟨a, b⟩ => ⟨a, hK b⟩
  | call hc hl hl' h =>
    refine (call_eval (fr := fr) (bi := bi) (S := S) hM hη hO (hC hc) hl hl' h).imp id fun ⟨h1, _, h2, ⟨u, h3, h4⟩, _⟩ => ⟨h1, u, h2.trans' h3, h4⟩

end

end RuleTr
