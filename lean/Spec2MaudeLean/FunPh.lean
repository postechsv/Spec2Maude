import Spec2MaudeLean.FunPf
import Spec2MaudeLean.FunAl

/-!
# A constructor with a condition as the result (step H7 of `PLAN.md`)

`def $f(N) = m'(m(e*))`, where the case `m` of `x(N)` has a condition: the result exists only where the condition holds.
`cc_core`: at the numbers `ns` both sides give the same value, at every other number the call has no value and the Maude term is stuck.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The definition, the type `x` of the case with the condition `c`, and what the Maude equation checks (`c₁`, `e₂`). -/
structure CcI where
  p : Id
  τ : Typ
  N : Id
  τ' : Typ
  τr : Typ
  y : Id
  m' : Mixop
  x : Id
  m : Mixop
  es : List Exp
  yτ : Typ
  yN : Id
  yτ' : Typ
  ytc : List TypCase
  y₀ : Typ
  xτ : Typ
  xN : Id
  xτ' : Typ
  xtc : List TypCase
  bv : List (Id × Typ)
  qv : List (Id × Typ)
  c : Exp
  c₁ : Exp
  ns : List ℕ

namespace CcI
variable (d : CcI)
def v : List Arg := [.exp (.var d.N)]
def body : Exp := .inj (.var d.y d.v) d.m' (.inj (.var d.x d.v) d.m (.tup d.es) none) none
def fn : FunDef := ⟨[.exp d.p d.τ], d.τr, [.mk [.exp d.N d.τ'] d.v (.mk d.body [])]⟩
/-- The result. -/
def res (n : ℕ) (l : List CV) : Exp := .inj (.var d.y (aN n)) d.m' (.inj (.var d.x (aN n)) d.m (.tup (CV.es l)) (some trueqpr)) (some trueqpr)
def ks : List Id := d.xN :: (d.bv.map (·.1) ++ d.qv.map (·.1))
end CcI

/-- The values at the numbers `ns`, and none at the others. -/
structure CcOk (fr : Id → Prop) (bi : Builtins) (S : Store) (f : Id) (d : CcI) : Prop where
  hx : lookupFun S f = some d.fn
  ty : lookupTyp S d.y = some ⟨[.exp d.yN d.yτ], [.mk [.exp d.yN d.yτ'] [.exp (.var d.yN)] (.variant d.ytc)]⟩
  yc : .mk d.m' (.mk d.y₀ (.mk [] [])) ∈ d.ytc
  yK : szTcs szK d.ytc < szK
  tx : lookupTyp S d.x = some ⟨[.exp d.xN d.xτ], [.mk [.exp d.xN d.xτ'] [.exp (.var d.xN)] (.variant d.xtc)]⟩
  xc : .mk d.m (.mk (.tup (bsOf d.bv)) (.mk (qps d.qv) [.if_ d.c])) ∈ d.xtc
  xK : szTcs szK d.xtc < szK
  bt : ∀ q ∈ d.bv, TyOk S q.2
  nd : d.ks.Nodup
  /- at `ns` -/
  yes : ∀ n ∈ d.ns, ∃ l w, evL (tabT S n) n (look [d.N] [.n n]) d.es = some l ∧ d.bv.length = l.length ∧ GvOk fr bi S d.qv w ∧
    evC (tabT S n) n (look d.ks (.n n :: (l ++ w))) d.c = some (.b true) ∧ evC (tabT S n) n (look [d.N] [.n n]) d.c₁ = some (.b true)
  /- elsewhere -/
  no : ∀ n ∉ d.ns, NoTy S n d.x d.m d.xN d.xtc ∧ ∀ p ∈ cj d.c₁, PreC S n d.N p
  cK : ∀ p ∈ cj d.c₁, szE szK p < szK ∧ insB [d.N] p = true
  fl : flat d.body = true
  il : ∀ e ∈ d.es, insB [d.N] e = true

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {f : Id} {d : CcI} {n : ℕ} {l : List CV}

theorem CcI.res_val : IsVal (d.res n l) := .inj _ _ _ (.inj _ _ _ (.tup _ (CV.vals l)))

/-- **The call has the value.** -/
theorem cc_some (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (h : CcOk fr bi S f d) (hn : n ∈ d.ns) :
    ∃ l, evL (tabT S n) n (look [d.N] [.n n]) d.es = some l ∧ Holds fr bi (.reduceExp S (.call f (aN n)) (some (d.res n l))) := by
  obtain ⟨l, w, h1, h2, h3, h4, -⟩ := h.yes n hn
  refine ⟨l, h1, ?_⟩
  let s : Formal.Subst := { exp := [(d.N, nE n)] } ++ {}
  have hL : Last s.exp d.N (nE n) := ⟨[], [], rfl, by simp⟩
  have hv : ∀ x, SubstR fr (.typ s (.var x d.v) (.var x (aN n))) := fun x => .typ_VAR (by rintro ⟨⟨t, h⟩, -⟩; exact List.not_mem_nil (show _ ∈ ([] : List (Id × Typ)) from h)) rfl (all2_one (.arg_EXP (.exp_VAR_subst (Last.mem hL) hL)))
  obtain ⟨es', hl, he⟩ := evL_ex (Fresh := fr) (s := s) rfl d.es h1
  have hs : SbC (tabT S n) n s (look [d.N] [.n n]) (fun _ => none) :=
    sbC_zip (es := [nE n]) rfl rfl (by simp) rfl fun i h₁ h₂ h₃ => by simp at h₁; subst h₁; rfl
  have he' := evL_sub hs d.es hl he h1
  have hT : ∀ f k, tabT S n f = some k → Holds fr bi (.reduceExp S (.call f (aN n)) (some (nE k))) := fun f k h => tabT_red h
  have hb : SubstR fr (.exp s d.body (.inj (.var d.y (aN n)) d.m' (.inj (.var d.x (aN n)) d.m (.tup es') none) none)) :=
    .exp_INJ (hv _) (.exp_INJ (hv _) (.exp_TUP hl he) rfl (fun _ _ h => by cases h)) rfl (fun _ _ h => by cases h)
  refine .reduceExp_step (.stepExp_CALL_apply h.hx fun e he => by simp at he; subst he; exact .num _)
    (.reduceExp_step (.stepExp_MATCH_match (s := { exp := [(d.N, nE n)] }) (qs' := []) (ams := []) rfl .stepArgmatch_EXP (.expprems .refreshPrems_nil hb rfl (fun _ h => by simp at h))) (.reduceExp_step .stepExp_MATCH_true ?_))
  have r1 : Holds fr bi (.reduceExp S (.tup es') (some (.tup (CV.es l)))) := by simpa using evL_red hT es' he' []
  refine reduce_trans (reduce_lift (fun e => .inj (.var d.y (aN n)) d.m' (.inj (.var d.x (aN n)) d.m e none) none) (fun h => .stepExp_INJ_ctx2 (.stepExp_INJ_ctx2 h)) r1) ?_
  refine reduce_trans (reduce_lift (fun e => .inj (.var d.y (aN n)) d.m' e none) (fun h => .stepExp_INJ_ctx2 h) (inj_ok hF h.tx h.xK h.xc h.bt h3 h2 h.nd hT h4)) ?_
  exact inj_tr hF h.ty h.yK h.yc

/-- The call has no value elsewhere. -/
theorem cc_none (h : CcOk fr bi S f d) (hn : n ∉ d.ns) {v : Exp} (hr : Holds fr bi (.reduceExp S (.call f (aN n)) (some v))) : ¬ IsVal v :=
  call_none (ps := [.exp d.p d.τ]) (t := d.τr) (N := d.N) (τ := d.τ') (t₁ := .var d.y d.v) (e₁ := .tup d.es) h.hx (h.no n hn).1 hr

/-- What the call denotes: the payload with the values of its parts. -/
theorem cc_den (h : CcOk fr bi S f d) (h0 : Den fr bi S L ρ (.call f (aN n)) u) : ∃ ws : List Exp, u = .inj dT d.m' (.inj dT d.m (.tup ws) none) none ∧ d.es.length = ws.length ∧
    ∀ i (h₁ : i < d.es.length) (h₂ : i < ws.length), Den fr bi S [d.N] (fun y w => w = strip ((fun _ => nE n : Id → Exp) y)) d.es[i] ws[i] := by
  obtain ⟨L, ρ, h1, hD⟩ := den1 h.hx h.fl h0
  clear h0
  have hfl : ∀ e ∈ d.es, flat e = true := (flatL_iff.mp (by simpa [CcI.body, flat] using h.fl))
  unfold CcI.body at hD
  cases hD with
  | other h => simp [known] at h
  | inj hD =>
    cases hD with
    | other h => simp [known] at h
    | inj hD =>
      cases hD with
      | other h => simp [known] at h
      | tup hl hD =>
        exact ⟨_, rfl, hl, fun i h₁ h₂ => den1_restr (hfl _ (List.getElem_mem _)) (h.il _ (List.getElem_mem _)) h1 (hD i h₁ h₂)⟩

end

/-! ## Maude -/

/-- The equation: the variable, the condition, a matching condition, the constructors and the payload. -/
structure CcE where
  X : Name
  s : Name
  Pc : Term
  mt : Option (Name × Term)
  o' : Name
  o : Name
  Ps : List Term

def CcE.cd (e : CcE) : List Cond := .eq e.Pc trueT :: match e.mt with | none => [] | some (Y, P) => [.match_ (.var Y "Int") P]

/-- A payload: the number `e` of the kind `k` is translated to `P`, and represents a value of the type `t`. -/
def PyOk (R : Rep) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) (t : Typ) (e : Exp) (P : Term) : Prop :=
  ∃ k, NuT R O C k e P ∧ ∀ z, (k = .nat → 0 ≤ z) → Enc R .own t (numE k z) (intLit z)

/-- The equation `q` is the translation of the definition. -/
structure CcM (S : Store) (M : Module) (R : Rep) (T : SrtT) (C : Id → Name → List Typ → Typ → Prop) (g : Name) (d : CcI) (q : Stmt) (e : CcE) : Prop where
  how : ¬ IsOwise q
  hl : q.lhs = .app g [.var e.X e.s]
  hr : q.rhs = .app e.o' [.app e.o e.Ps]
  hc : q.cond = e.cd
  cj : CjT R [⟨d.N, d.τ, e.X, e.s, .own⟩] C d.c₁ e.Pc
  mt : ∀ Y P, e.mt = some (Y, P) → Y ≠ e.X ∧ ∃ e₂, NuT R [⟨d.N, d.τ, e.X, e.s, .own⟩] C .int e₂ P ∧ ∀ n ∈ d.ns, ∃ z, evC (tabT S n) n (look [d.N] [.n n]) e₂ = some (.z z)
  srt : SrtV M R T ⟨d.N, d.τ, e.X, e.s, .own⟩
  en : ∃ as cs s' as' cs' s args, d.τr = .var d.y as ∧ R.shape d.y = some (.variant cs) ∧ .ctor d.m' e.o' s' [.var d.x as'] false ∈ cs ∧
    R.shape d.x = some (.variant cs') ∧ .ctor d.m e.o s args true ∈ cs' ∧ e.Ps ≠ [] ∧ args.length = d.es.length ∧ e.Ps.length = d.es.length ∧
    ∀ i (h₁ : i < args.length) (h₂ : i < d.es.length) (h₃ : i < e.Ps.length), PyOk R [⟨d.N, d.τ, e.X, e.s, .own⟩] C args[i] d.es[i] e.Ps[i]

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}
  {C : Id → Name → List Typ → Typ → Prop} {f : Id} {g : Name} {d : CcI} {n : ℕ}

/-- What the tests of the module say. -/
structure CcG (M : Module) (R : Rep) (F : Name → Prop) (g : Name) : Prop where
  nu : nuB M R = true
  pr : pairB M "_and_" = true
  pd : pairD M "_and_" = true
  fr : FreeOp M g (fun _ => True) ∨ (F g ∧ ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d)
  po : PosOk M g
  en : R.encName g = false
  rl : ¬ RlHead M g

theorem cc_vars {e : CcE} {σ : Maude.Subst} (hE : Enc R .own d.τ (nE n) (natLit n)) (h : AxEq M (Term.subst σ (.var e.X e.s)) (natLit n)) :
    Vars M R [d.N] [⟨d.N, d.τ, e.X, e.s, .own⟩] (fun _ => nE n) σ := by
  intro v hv; simp only [List.mem_singleton] at hv; subst hv
  exact ⟨by simp, _, hE, h⟩

theorem cc_kap : ∀ x v, look [d.N] [.n n] x = some v → v.e = strip ((fun _ => nE n : Id → Exp) x) := by
  intro x v h
  obtain ⟨i, h₁, h₂, -, rfl⟩ := look_some h
  simp at h₁; subst h₁; rfl

/-- **At the numbers `ns` the Maude term has the value; elsewhere it is stuck.** -/
theorem cc_core (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (hg : CcG M R (freeB M K "__" · = true) g) (h : CcOk fr bi S f d)
    {q : Stmt} {e : CcE} (hq : q ∈ M.eqs) (hm : CcM S M R T C g d q e) (un : ∀ q' ∈ M.eqs, topOp q'.lhs = some g → q' = q) (hE : Enc R .own d.τ (nE n) (natLit n)) :
    (n ∈ d.ns → ∃ l t, evL (tabT S n) n (look [d.N] [.n n]) d.es = some l ∧ Enc R .own d.τr (d.res n l) t ∧ EqStar M E (.app g [natLit n]) t ∧
      ∀ ws : List Exp, d.es.length = ws.length → (∀ i (h₁ : i < d.es.length) (h₂ : i < ws.length), Den fr bi S [d.N] (fun y w => w = strip ((fun _ => nE n : Id → Exp) y)) d.es[i] ws[i]) → ws = CV.es l) ∧
    (n ∉ d.ns → StkW M E R (.app g [natLit n])) := by
  have hN := hv.bd.sk.hN
  have hU : NuM M E R _ := ⟨hN, hv.hMo, hv.hrl, hv.bd.canon, hg.nu⟩
  have hη : ∀ y ∈ [d.N], IsVal ((fun _ => nE n : Id → Exp) y) := fun _ _ => .num _
  obtain ⟨a1, a2, a3⟩ := hm.srt
  have srt := (enc_sort hv.bd.srt hE).1.up a3
  constructor
  · intro hn
    obtain ⟨l, w, h1, h2, h3, h4, h5⟩ := h.yes n hn
    let σ : Maude.Subst := [((e.X, e.s), natLit n)]
    have hX : Term.subst σ (.var e.X e.s) = natLit n := by simp [σ, Term.subst, Maude.Subst.lookup]
    have hO := cc_vars (M := M) (e := e) (σ := σ) hE (by rw [hX]; exact .refl)
    obtain ⟨b, hb, k1⟩ := cj_pos (n := n) hU hv.wm hη hO hC cc_kap hm.cj h5
    cases hb
    -- the condition
    have hcd : ∃ σ', CondE M E σ q.cond σ' ∧ Term.subst σ' (.var e.X e.s) = natLit n := by
      obtain ⟨v₁, r1, r2⟩ := hN.hE.red_complete k1 (hN.boolCan _)
      obtain ⟨v₂, r3, r4⟩ := hN.hE.red_complete (E := E) (t := Term.subst σ trueT) (.ax .refl) (hN.boolCan true)
      rw [hm.hc]
      unfold CcE.cd
      rcases hmt : e.mt with _ | ⟨Y, P⟩
      · exact ⟨σ, .eq r1 r3 (r2.symm.trans r4) .nil, hX⟩
      · obtain ⟨hY, e₂, g1, g2⟩ := hm.mt Y P hmt
        obtain ⟨z, g3⟩ := g2 n hn
        have hD : Den fr bi S [d.N] (fun y w => w = strip ((fun _ => nE n : Id → Exp) y)) _ _ := evC_den (fun f k h => tabT_den h) cc_kap _ g3
        rcases nu_eval' hU hv.wm hη hO hC g1 with ⟨z', -, g4, -⟩ | ⟨⟨h, hh, hn⟩, -⟩
        swap; · exact (hz_nov hn hh _ (fun _ _ h => h) _ hD).elim
        obtain ⟨v₃, r5, r6⟩ := hN.hE.red_complete g4 (hv.bd.canon (.int z'))
        refine ⟨σ ++ [((Y, "Int"), v₃)], .eq r1 r3 (r2.symm.trans r4) (.match_ r5 (θ := [((Y, "Int"), v₃)]) ?_ .nil), ?_⟩
        · have hY' : Term.subst σ (.var Y "Int") = .var Y "Int" := by simp [σ, Term.subst, Maude.Subst.lookup, hY]
          rw [hY']
          refine ⟨⟨substOk_cons (.ax r6.symm (enc_sort hv.bd.srt (.int z')).1) hU.rest.2.2.2.2.2.1 (by decide) substOk_nil, fun x => by simp [Term.vars]⟩, by simp [Term.subst, Maude.Subst.lookup]; exact .refl⟩
        · simp [σ, Term.subst, Maude.Subst.lookup]
    obtain ⟨σ', hcd, hX'⟩ := hcd
    have hO' := cc_vars (M := M) (e := e) (σ := σ') hE (by rw [hX']; exact .refl)
    have hstep : EqStar M E (.app g [natLit n]) (q.rhs.subst σ') := by
      have := EqTop.ordinary (E := E) (t := .app g [natLit n]) (σ := σ) (σ' := σ') hq hm.how
        ⟨⟨substOk_cons srt a1 a2 substOk_nil, fun x => by rw [hm.hl]; simp [σ, Term.vars, Term.varsL]⟩, by
          rw [hm.hl]; simp only [Term.subst, Term.substs] at hX ⊢; rw [hX]; exact .refl⟩ hcd
      exact .step (.top this) (.ax .refl)
    -- the payload
    obtain ⟨as, cs, s', as', cs', s, args, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hm.en
    obtain ⟨b1, b2⟩ := evL_den (Fresh := fr) (Bi := bi) (S := S) (L := [d.N]) (ρ := fun y w => w = strip ((fun _ => nE n : Id → Exp) y)) (fun f k h => tabT_den h) cc_kap d.es h1
    have key : ∀ i, i < d.es.length → ∃ t : Term, ∀ (h₁ : i < args.length) (h₂ : i < d.es.length) (h₃ : i < e.Ps.length) (h₄ : i < (CV.es l).length),
        Enc R .own args[i] (CV.es l)[i] t ∧ EqStar M E (e.Ps[i].subst σ') t ∧ EV fr bi S [d.N] (fun _ => nE n) d.es[i] (CV.es l)[i] := by
      intro i hi
      obtain ⟨k, p1, p2⟩ := e9 i (by omega) hi (by omega)
      rcases nu_eval' (S := S) (fr := fr) (bi := bi) hU hv.wm hη hO' hC p1 with ⟨z, q1, q2, q3⟩ | ⟨⟨h, hh, hn⟩, -⟩
      · have := q3.1 _ (fun _ _ h => h) _ (b2 i hi (by omega))
        exact ⟨intLit z, fun _ _ _ _ => ⟨this ▸ p2 z q1, q2, this ▸ q3⟩⟩
      · exact (hz_nov hn hh _ (fun _ _ h => h) _ (b2 i hi (by omega))).elim
    obtain ⟨ts, t1, t2⟩ := Encode.choose_list key
    have hs2 : EqStar M E (q.rhs.subst σ') (.app e.o' [.app e.o ts]) := by
      rw [hm.hr]; simp only [Term.subst, Term.substs]
      refine star1 ?_
      rw [Term.substs_eq_map]
      refine star_all (List.forall₂_iff_get.mpr ⟨by simp; omega, fun i h₁ h₂ => ?_⟩)
      simp only [List.length_map] at h₁
      simpa using (t2 i h₂ (by omega) (by omega) h₁ (by omega)).2.1
    have hts : ts ≠ [] := by rintro rfl; simp at t1; exact e6 (List.length_eq_zero_iff.mp (by omega))
    refine ⟨l, _, h1, ?_, hstep.trans' hs2, fun ws hw hd => ?_⟩
    · rw [e1]
      refine .ctor (es := [_]) (ts := [_]) _ e2 e3 (.inr ⟨rfl, rfl⟩) rfl rfl fun i h₁ h₂ h₃ => ?_
      simp at h₁; subst h₁
      have hct : ctorT e.o s ts = .app e.o ts := by cases ts with | nil => exact absurd rfl hts | cons => rfl
      simp only [List.getElem_cons_zero]
      rw [← hct]
      exact .ctor _ e4 e5 (.inl ⟨rfl, rfl⟩) (by omega) (by omega) fun i h₁ h₂ h₃ => (t2 i h₃ h₂ (by omega) (by omega) h₁).1
    · refine List.ext_getElem (by omega) fun i h₁ h₂ => ?_
      exact (t2 i (by omega) (by omega) (by omega) (by omega) h₂).2.2.1 _ (fun _ _ h => h) _ (hd i (by omega) h₁)
  · intro hn
    have hca : ∀ a ∈ [natLit n], Canonical M E a := by simpa using hv.bd.canon hE
    have hnm : ∀ st ∈ M.eqs, ∀ ps σ σ', st.lhs = .app g ps → SubstOk M σ → Binds σ st.lhs → List.Forall₂ (AxEq M) (Term.substs σ ps) [natLit n] → CondE M E σ st.cond σ' → False := by
      intro q' hq' ps σ σ' hql _ _ hfm hcd
      obtain rfl := un q' hq' (by rw [hql]; rfl)
      have h0 := hm.hl
      rw [hql] at h0; simp only [Term.app.injEq, true_and] at h0; subst h0
      simp only [Term.substs] at hfm
      cases hfm with | cons x1 _ =>
      have hO := cc_vars (M := M) (e := e) (σ := σ) hE x1
      rw [hm.hc] at hcd
      exact cj_neg hg.pr hg.pd hU hv.wm hη hO hC hm.cj (fun p hp w => pre_noEV hv.hF (h.cK p hp).1 (h.cK p hp).2 ((h.no n hn).2 p hp) rfl) _ hcd
    have hcan : Canonical M E (.app g [natLit n]) := by
      rcases hg.fr with hfr | ⟨hfr, hsp⟩
      · refine hfr.toFreeOpN.canonical hv.hE hN.hf.eqRooted (fun q' hq' ht => ?_) trivial hca hnm fun bs u _ hbi => ?_
        · obtain rfl := un q' hq' ht; exact ⟨_, hm.hl⟩
        · obtain ⟨g', cs, d, h1, hd, hn, hs, -⟩ := hv.hE.builtin_special hbi
          cases h1; exact hfr.special d hd hn hs
      · exact hN.sm.canonicalAC hv.hE hv.sq hfr hsp hca hnm
    refine ⟨_, .ax .refl, hcan, fun g' hg' => ?_, g, hg.po, hg.en, pos_app_self _ _⟩
    have : g ≠ g' := by rintro rfl; exact hg.rl hg'
    simp [cnt, cntL, ind, this, enc_cnt hv.hMo hE (hv.hrl g' hg')]

/-- **The definition has the same results.** -/
theorem cc_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) {f : Id} {g : Name × Name} (hg : CcG M R (freeB M K "__" · = true) g.1) (h : CcOk fr bi S f d)
    {q : Stmt} {e : CcE} (hq : q ∈ M.eqs) (hm : CcM S M R T C g.1 d q e) (un : ∀ q' ∈ M.eqs, topOp q'.lhs = some g.1 → q' = q) (hn : AlNat R d.τ)
    (hin : d.τ ∈ c.inputTypes ∨ ∀ v, ValOf S d.τ v → ∃ u, c.enc d.τ v u) : DefSameD S M E fr bi c f g := by
  refine ⟨_, h.hx, by simp [CcI.fn, isExpParam], fun y t ht => by simp [CcI.fn] at ht; rw [ht.2]; exact hin, fun vs ts hl henc v => ?_⟩
  obtain ⟨-, hlt, hall⟩ := henc
  match vs, ts, hl, hlt with
  | [v₀], [t₀], _, _ =>
    have h₀ : Enc R .own d.τ v₀ t₀ := hv.hc ▸ hall 0 (by simp [CcI.fn, paramTypes]) (by simp) (by simp)
    obtain ⟨n, rfl, rfl⟩ := hn _ _ h₀
    have hcall : callTerm g [natLit n] = .app g.1 [natLit n] := rfl
    rw [hcall]
    suffices h' : (∃ v', CallEval fr bi S f ([nE n].map .exp) v' ∧ SameVal v v') ↔ MaudeResults M E c d.τr (.app g.1 [natLit n]) v from ⟨fun _ => h'.1, fun _ => h'.2⟩
    obtain ⟨k1, k2⟩ := cc_core hv hC hg h hq hm un h₀
    by_cases hns : n ∈ d.ns
    · obtain ⟨l, t, h1, h2, h3, h4⟩ := k1 hns
      obtain ⟨l', h1', h5⟩ := cc_some (bi := bi) hv.hF h hns
      rw [h1] at h1'; cases h1'
      have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl h3 h2
      constructor
      · rintro ⟨v', hce, hs⟩
        refine hres.mpr (strip_sameVal CcI.res_val (sameVal_isVal hs hce.2) ?_)
        obtain ⟨ws, h6, hl, hD⟩ := cc_den h (den_reduce (L := []) (ρ := fun _ _ => False) hce.1 _ _ rfl (.data (isVal_data hce.2)))
        rw [sameVal_strip hs, h6, h4 _ hl hD]; simp only [CcI.res, strip, CV.nfs]
      · intro hmr
        have hvl : IsVal v := by obtain ⟨_, _, _, _, _, he, _⟩ := hmr; rw [hv.hc] at he; exact enc_val he
        exact ⟨_, ⟨h5, CcI.res_val⟩, strip_sameVal hvl CcI.res_val (sameVal_strip (hres.mp hmr)).symm⟩
    · constructor
      · rintro ⟨v', hce, -⟩; exact (cc_none h hns hce.1 hce.2).elim
      · intro hmr; exact (stk_result hv (.ax .refl) (k2 hns) hmr).elim

end

end RuleTr
