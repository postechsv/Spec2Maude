import Spec2MaudeLean.FunBo
import Spec2MaudeLean.FunRc

/-!
# Clauses that are chosen by a constant: the IL side (step H7 of `PLAN.md`)

    f(N, U, i, j) = (e)
    f(N, S, i, j) = (e')

A pattern is a variable or a constant (`Pc`); a clause (`Cs`) has no premises, and its body is a number with a range.

`cs_res`: a result of the call is a value of the body of a clause that matches.
`cs_call`: if a clause matches, the clauses before it do not, and its body has a value in the range, the call has that value.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- A pattern and its translation. `τp`: the type of the parameter. -/
inductive Pc where
  | v (x : Id) (τ τp : Typ) (X s : Name)
  | c (t : Typ) (m : Mixop) (τp : Typ) (P : Term)

def Pc.q : Pc → List (Id × Typ) | .v x τ _ _ _ => [(x, τ)] | .c .. => []
def Pc.p : Pc → Exp | .v x .. => .var x | .c t m .. => .inj t m (.tup []) (some trueqpr)
def Pc.tm : Pc → Term | .v _ _ _ X s => .var X s | .c _ _ _ P => P
def Pc.ty : Pc → Typ | .v _ _ τp .. => τp | .c _ _ τp _ => τp
def Pc.ve : Pc → List VE | .v x _ τp X s => [⟨x, τp, X, s, .own⟩] | .c .. => []

/-- A clause and its equation: body `(e)` of type `t`, `P` the translation of `e`, `B` of the bound `eB`. -/
structure Cs where
  l : List Pc
  t : Typ
  m : Mixop
  e : Exp
  P : Term
  eB : Exp
  B : Term
  Q : List Term

def Cs.qv (c : Cs) : List (Id × Typ) := c.l.flatMap Pc.q
def Cs.nm (c : Cs) : List Id := c.qv.map (·.1)
def Cs.b (c : Cs) : Exp := .inj c.t c.m (.tup [c.e]) none
def Cs.cl (c : Cs) : Clause := .mk (qps c.qv) ((c.l.map Pc.p).map .exp) (.mk c.b [])

/-- The arguments `ws` match with the values `η`. -/
inductive MtV (η : Id → Exp) : List Pc → List Exp → Prop
  | nil : MtV η [] []
  | v (h : η x = w) (r : MtV η l ws) : MtV η (.v x τ τp X s :: l) (w :: ws)
  | c (h : strip w = .inj dT m (.tup []) none) (r : MtV η l ws) : MtV η (.c t m τp P :: l) (w :: ws)

/-- Only the constants. -/
inductive CM : List Pc → List Exp → Prop
  | nil : CM [] []
  | v (r : CM l ws) : CM (.v x τ τp X s :: l) (w :: ws)
  | c (h : strip w = .inj dT m (.tup []) none) (r : CM l ws) : CM (.c t m τp P :: l) (w :: ws)

theorem MtV.cm (h : MtV η l ws) : CM l ws := by
  induction h with
  | nil => exact .nil
  | v _ _ ih => exact .v ih
  | c h _ ih => exact .c h ih

theorem MtV.len (h : MtV η l ws) : l.length = ws.length := by induction h <;> simp_all

theorem MtV.congr (h : MtV η l ws) (hη : ∀ y ∈ (l.flatMap Pc.q).map (·.1), η' y = η y) : MtV η' l ws := by
  induction h with
  | nil => exact .nil
  | v h _ ih => exact .v (by rw [hη _ (by simp [Pc.q]), h]) (ih fun y hy => hη y (by simp only [List.flatMap_cons, List.map_append, List.mem_append]; exact .inr hy))
  | c h _ ih => exact .c h (ih fun y hy => hη y (by simpa [Pc.q] using hy))

theorem CM.ex (h : CM l ws) (hn : ((l.flatMap Pc.q).map (·.1)).Nodup) : ∃ η, MtV η l ws := by
  classical
  induction h with
  | nil => exact ⟨fun _ => .bool true, .nil⟩
  | @v l ws x τ τp X s w _ ih =>
    simp only [List.flatMap_cons, Pc.q, List.singleton_append, List.map_cons, List.nodup_cons] at hn
    obtain ⟨η, h⟩ := ih hn.2
    refine ⟨fun y => if y = x then w else η y, .v (by simp) (h.congr fun y hy => if_neg fun he : y = x => hn.1 (by rw [← he]; exact hy))⟩
  | c h _ ih =>
    obtain ⟨η, h'⟩ := ih (by simpa [Pc.q] using hn)
    exact ⟨η, .c h h'⟩

/-- The values of the variables are arguments. -/
theorem MtV.val (h : MtV η l ws) : ∀ y ∈ (l.flatMap Pc.q).map (·.1), η y ∈ ws := by
  induction h with
  | nil => simp
  | v h _ ih =>
    intro y hy
    simp only [List.flatMap_cons, Pc.q, List.singleton_append, List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    exacts [h ▸ .head _, .tail _ (ih y hy)]
  | c _ _ ih => intro y hy; exact .tail _ (ih y (by simpa [Pc.q] using hy))

theorem MtV.get (h : MtV η l ws) : ∀ i (a : i < l.length) (d : i < ws.length), (∃ x τ τp X s, l[i] = .v x τ τp X s ∧ η x = ws[i]) ∨ ∃ t m τp P, l[i] = .c t m τp P ∧ strip ws[i] = .inj dT m (.tup []) none := by
  induction h with
  | nil => intro i a; simp at a
  | v h _ ih => intro i a d; cases i with
    | zero => exact .inl ⟨_, _, _, _, _, rfl, h⟩
    | succ i => simpa using ih i (by simpa using a) (by simpa using d)
  | c h _ ih => intro i a d; cases i with
    | zero => exact .inr ⟨_, _, _, _, rfl, h⟩
    | succ i => simpa using ih i (by simpa using a) (by simpa using d)

/-- Two clauses with a different constant do not match the same arguments. -/
def dfC : List Pc → List Pc → Bool
  | .c _ m _ _ :: l, .c _ m' _ _ :: l' => !decide (m = m') || dfC l l'
  | _ :: l, _ :: l' => dfC l l'
  | _, _ => false

theorem dfC_no (h : CM l ws) : ∀ {l'}, dfC l l' = true → CM l' ws → False := by
  induction h with
  | nil => intro l' h; simp [dfC] at h
  | v _ ih => intro l' hd h'; cases h' with
    | v h' => exact ih (by simpa [dfC] using hd) h'
    | c _ h' => exact ih (by simpa [dfC] using hd) h'
  | c h _ ih => intro l' hd h'; cases h' with
    | v h' => exact ih (by simpa [dfC] using hd) h'
    | c h1 h' =>
      simp only [dfC, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hd
      rcases hd with hd | hd
      · rw [h] at h1; simp at h1; exact hd h1
      · exact ih hd h'

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {x : Id} {ps₀ : List Param} {t₀ : Typ}

/-! ## A result comes from a clause -/

theorem mt_ish {l : List Pc} {ws : List Exp} {η' : Id → Exp} (h : l.map (fun p => ish η' (Pc.p p)) = ws.map strip) : CM l ws ∧ ∀ η, MtV η l ws → ∀ y ∈ (l.flatMap Pc.q).map (·.1), η' y = strip (η y) := by
  induction l generalizing ws with
  | nil => simp only [List.map_nil] at h; obtain rfl := List.map_eq_nil_iff.mp h.symm; exact ⟨.nil, by simp⟩
  | cons p l ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih h.2
      cases p with
      | v x τ τp X s =>
        refine ⟨.v h1, fun η hm y hy => ?_⟩
        cases hm with | v h3 h4 =>
        simp only [List.flatMap_cons, Pc.q, List.singleton_append, List.map_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [h3]; simpa [Pc.p, ish] using h.1
        · exact h2 η h4 y hy
      | c t m τp P =>
        refine ⟨.c (by simpa [Pc.p, ish, ishL] using h.1.symm) h1, fun η hm y hy => ?_⟩
        cases hm with | c h3 h4 =>
        exact h2 η h4 y (by simpa [Pc.q] using hy)

/-- What is asked of a clause. -/
structure CsI (S : Store) (k : ℕ) (c : Cs) : Prop where
  nd : c.nm.Nodup
  ne : c.qv ≠ []
  fl : flat c.e = true
  ins : insB c.nm c.e = true
  sz : szE k c.e < k
  tc : ∀ t m τp P, Pc.c t m τp P ∈ c.l → ∃ y, t = .var y []

theorem pvs_pc {l : List Pc} : (l.map Pc.p).flatMap pvs = (l.flatMap Pc.q).map (·.1) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append]; rw [ih]
    cases p <;> simp [Pc.p, Pc.q, pvs, pvsL]

theorem nm_qps {qv : List (Id × Typ)} : nm (qps qv) = qv.map (·.1) := by simp [nm, qps, Param.name, Function.comp_def]

/-- **A result of the call is a value of the body of a clause that matches.** -/
theorem cs_res {k : ℕ} {cs : List Cs} (hx : lookupFun S x = some ⟨ps₀, t₀, cs.map Cs.cl⟩) (hne : cs ≠ []) (hI : ∀ c ∈ cs, CsI S k c) {vs ws : List Exp} (hv : ∀ v ∈ vs, IsVal v)
    (hs : vs.map strip = ws.map strip) (hl : ∀ c ∈ cs, c.l.length = ws.length) (hce : CallEval fr bi S x (vs.map .exp) v') :
    ∃ c ∈ cs, ∃ η, MtV η c.l ws ∧ ∃ w, strip v' = .inj dT c.m (.tup [w]) none ∧ Den fr bi S c.nm (fun y w => y ∈ c.nm ∧ w = strip (η y)) c.e w := by
  letI F : Flag := ⟨True⟩
  have hD : Den fr bi S [] (fun _ _ => False) (.call x (vs.map .exp)) (strip v') := den_reduce hce.1 _ _ rfl (.data (isVal_data hce.2))
  have hcl : cs.map Cs.cl ≠ [] := by simpa using hne
  -- the arguments after evaluation
  obtain ⟨as, L, ρ, ha, has, hD⟩ : ∃ (as : List Exp) (L : List Id) (ρ : Id → Exp → Prop), (∀ v ∈ as, IsVal v) ∧ as.map strip = ws.map strip ∧ Den fr bi S L ρ (.match_ (as.map .exp) (cs.map Cs.cl)) (strip v') := by
    generalize hw : strip v' = u at hD
    cases hD with
    | other h => simp [known] at h
    | callB _ _ _ _ hx' => rw [hx] at hx'; injection hx' with h; injection h with _ _ h; exact absurd h hcl
    | @call _ _ _ _ _ _ L' ρ' _ _ as' hl' ha hd hvv hx' h =>
      rw [hx] at hx'; cases hx'
      have hx1 : ∀ i (h : i < as'.length), ∃ v, as'[i] = .exp v := fun i h => hvv i (by omega) h ⟨_, by rw [List.getElem_map]⟩
      choose f hf using hx1
      have e1 : as' = (List.ofFn fun i : Fin as'.length => f i.1 i.2).map .exp := List.ext_getElem (by simp) fun i a b => by simp [hf i a]
      refine ⟨_, L', ρ', fun v hm => hd v (by rw [e1]; exact List.mem_map_of_mem hm), ?_, e1 ▸ h⟩
      rw [← hs]
      simp only [List.length_map] at hl'
      refine List.ext_getElem (by simp; omega) fun i a b => ?_
      simp only [List.length_map, List.length_ofFn] at a b
      have h1 := ha i (by simpa using b) a vs[i] _ (by rw [List.getElem_map]) (hf i a)
      simpa using h1.data_eq (isVal_data (hv _ (List.getElem_mem _)))
  have hdw : ∀ w ∈ ws.map strip, isData w = true := by
    rw [← has]; intro w hw; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw; have := isVal_data (ha v hv); exact (data_ish shT this).1 ▸ ish_core sh_shT (core_of_data this)
  refine cs_sound (F := F) (ws := ws.map strip) (Q := fun u => ∃ c ∈ cs, ∃ η, MtV η c.l ws ∧ ∃ w, u = .inj dT c.m (.tup [w]) none ∧ Den fr bi S c.nm (fun y w => y ∈ c.nm ∧ w = strip (η y)) c.e w) trivial hdw
    ⟨fun a h => ⟨core_of_data (isVal_data (ha a h)), wn_val _ a le_rfl (ha a h), (data_ish shT (isVal_data (ha a h))).2⟩, by
      rw [← has]; exact List.map_congr_left fun a h => (data_ish shT (isVal_data (ha a h))).1⟩ ?_ hD
  have key : ∀ {l : List Cs}, (∀ c ∈ l, c ∈ cs) → CsG fr bi S (fun u => ∃ c ∈ cs, ∃ η, MtV η c.l ws ∧ ∃ w, u = .inj dT c.m (.tup [w]) none ∧
      Den fr bi S c.nm (fun y w => y ∈ c.nm ∧ w = strip (η y)) c.e w) (ws.map strip) (l.map Cs.cl) := by
    intro l hl0
    induction l with
    | nil => exact .nil
    | cons c l ih =>
      have hc := hl0 c (.head _)
      have h := hI c hc
      refine .cons (qs := qps c.qv) (ps := c.l.map Pc.p) (b := c.b) (prs := []) ⟨by simp [qps, isExpParam], by rw [nm_qps]; exact h.nd, by simp [hl c hc], ?_, by rw [pvs_pc]; exact h.nd, ?_,
        flat_nom (by simpa [Cs.b, flat, flatL] using h.fl), by simp [IfE], .inr rfl⟩ ?_ fun _ => ih fun c' h' => hl0 c' (.tail _ h')
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        cases q with
        | v => simp [Pc.p, pt, wn]
        | c t m τp P =>
          obtain ⟨y, rfl⟩ := h.tc _ _ _ _ hq
          exact ⟨by simp [Pc.p, pt, ptL], wn_val _ _ le_rfl (.inj _ _ _ (.tup _ (by simp)))⟩
      · intro p hp y hy
        rw [nm_qps]; have := pvs_pc (l := c.l); rw [show c.qv = c.l.flatMap Pc.q from rfl, ← this]
        exact List.mem_flatMap.mpr ⟨p, hp, hy⟩
      · intro η' _ hM L ρ hr _ u hD
        obtain ⟨h1, h2⟩ := mt_ish (η' := η') (by simpa [MtW, Function.comp_def] using hM)
        obtain ⟨η, h3⟩ := h1.ex h.nd
        refine ⟨c, hc, η, h3, ?_⟩
        generalize hb : c.b = b at hD
        cases hD with
        | other hk => rw [← hb] at hk; simp [known, Cs.b] at hk
        | inj hD =>
          simp only [Cs.b, Exp.inj.injEq] at hb; obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
          cases hD with
          | other hk => simp [known] at hk
          | tup hl' hD =>
            rename_i us
            match us, hl' with
            | [w], _ =>
              have hD := hD 0 (by simp) (by simp)
              refine ⟨w, rfl, (den_restr h.fl h.ins (hD.anyL [])).mono ?_⟩
              rintro y u ⟨hy, hu⟩
              rw [nm_qps] at hr
              exact ⟨hy, by rw [hr y hy u hu, h2 η h3 y hy]⟩
        | _ => simp [Cs.b] at hb
  exact key fun _ h => h

/-! ## A clause that matches gives its result -/

/-- A clause with another constant is left out. -/
theorem cs_skip {c : Cs} {vs ws : List Exp} (hsv : vs.map strip = ws.map strip) (hv : ∀ v ∈ vs, IsVal v) (hm : CM l ws) (hd : dfC c.l l = true) (hlen : c.l.length = vs.length) {rest : List Clause} :
    Holds fr bi (.stepExp S (.match_ (vs.map .exp) (c.cl :: rest)) (some (.match_ (vs.map .exp) rest))) := by
  have key : ∀ {l' l : List Pc} {vs ws : List Exp}, vs.map strip = ws.map strip → (∀ v ∈ vs, IsVal v) → CM l ws → dfC l' l = true → l'.length = vs.length →
      ∃ ams₁ t m m' t' e, ∃ ams₂, (vs.map Arg.exp).zip ((l'.map Pc.p).map .exp) = ams₁ ++ (Arg.exp (.inj t m e (some trueqpr)), Arg.exp (.inj t' m' (.tup []) (some trueqpr))) :: ams₂ ∧ m ≠ m' := by
    intro l' l vs ws h1 h2 h3 h4 h5
    induction h3 generalizing l' vs with
    | nil => cases l' with | nil => simp [dfC] at h4 | cons a b => cases a <;> simp [dfC] at h4
    | v _ ih =>
      match vs, l', h5, h4 with
      | v :: vs, p :: l', h5, h4 =>
        simp only [List.map_cons, List.cons.injEq] at h1
        obtain ⟨ams₁, t, m, m', t', e, ams₂, h, hn⟩ := ih h1.2 (fun v hv => h2 v (.tail _ hv)) (l' := l') (by cases p <;> simpa [dfC] using h4) (by simpa using h5)
        exact ⟨(_, _) :: ams₁, t, m, m', t', e, ams₂, by simp only [List.map_cons, List.zip_cons_cons, h]; rfl, hn⟩
    | @c w m l ws t τp P hw _ ih =>
      match vs, l', h5, h4 with
      | v :: vs, .v .. :: l', h5, h4 =>
        simp only [List.map_cons, List.cons.injEq] at h1
        obtain ⟨ams₁, t, m, m', t', e, ams₂, h, hn⟩ := ih h1.2 (fun v hv => h2 v (.tail _ hv)) (l' := l') (by simpa [dfC] using h4) (by simpa using h5)
        exact ⟨(_, _) :: ams₁, t, m, m', t', e, ams₂, by simp only [List.map_cons, List.zip_cons_cons, h]; rfl, hn⟩
      | v :: vs, .c t₁ m₁ τ₁ P₁ :: l', h5, h4 =>
        simp only [List.map_cons, List.cons.injEq] at h1
        by_cases hmm : m₁ = m
        · subst hmm
          obtain ⟨ams₁, t, m, m', t', e, ams₂, h, hn⟩ := ih h1.2 (fun v hv => h2 v (.tail _ hv)) (l' := l') (by simpa [dfC] using h4) (by simpa using h5)
          exact ⟨(_, _) :: ams₁, t, m, m', t', e, ams₂, by simp only [List.map_cons, List.zip_cons_cons, h]; rfl, hn⟩
        · have hv0 := h2 v (.head _)
          have h6 : strip v = .inj dT m (.tup []) none := h1.1.trans hw
          cases hv0 with
          | inj t' m' u hu =>
            simp only [strip, Exp.inj.injEq] at h6
            obtain ⟨-, rfl, -⟩ := h6
            exact ⟨[], t', _, m₁, t₁, u, _, rfl, fun h => hmm h.symm⟩
          | opt o => cases o <;> simp [strip] at h6
          | _ => simp [strip] at h6
  obtain ⟨ams₁, t, m, m', t', e, ams₂, h, hn⟩ := key hsv hv hm hd hlen
  refine .stepExp_MATCH_match_fail (s := {}) (by simp [hlen]) ?_
  rw [h]
  have := Holds.stepArgmatch_ctx_fail (Fresh := fr) (Bi := bi) (S := S) (qs := qps c.qv) (qs₁ := []) (qs₂ := []) (ams₁ := ams₁) (ams₂ := ams₂) (s := {})
    (.stepArgmatch_EXP_fail (.stepExpmatch_plain_fail (.stepExpmatchPlain_INJ_bad (t := t) (e := e) (t' := t') (e' := .tup []) (qp := some trueqpr) hn)))
  simpa using this

/-- The value `η y` is allowed for the variable `y : t`; `t` may speak about the other values. -/
def QvOk (fr : Id → Prop) (bi : Builtins) (S : Store) (qv : List (Id × Typ)) (η : Id → Exp) : Prop :=
  ∀ q ∈ qv, IsVal (η q.1) ∧ Cl fr (η q.1) ∧ ∃ t, SubstR fr (.typ (vals qv η) q.2 t) ∧ Holds fr bi (.okExp (storeenv S) (η q.1) t) ∧ ValOf S t (η q.1)

theorem vals_okD {qv : List (Id × Typ)} (hn : (qv.map (·.1)).Nodup) (hη : QvOk fr bi S qv η) : Holds fr bi (.okSubst (storeenv S) (vals qv η) (qps qv)) := by
  have hm : ∀ i (h : i < qv.length), (qps qv)[i]'(by simpa [qps] using h) = .exp qv[i].1 qv[i].2 := by intro i h; simp [qps]
  obtain ⟨tl, hlt, htl⟩ := Encode.choose_list (n := qv.length) (P := fun i t => ∀ h : i < qv.length, SubstR fr (.typ (vals qv η) qv[i].2 t) ∧ Holds fr bi (.okExp (storeenv S) (η qv[i].1) t)) fun i hi => by
    obtain ⟨-, -, t, h1, h2, -⟩ := hη _ (List.getElem_mem hi); exact ⟨t, fun _ => ⟨h1, h2⟩⟩
  refine .okSubst (as' := qv.map fun q => .exp (η q.1)) (ps' := (qv.zip tl).map fun q => .exp q.1.1 q.2)
    (ss := qv.map fun q => { exp := [(q.1, η q.1)] }) (by simp [qps]) (by simp [qps]; omega) (by simp [qps]) ?_ ?_ ?_
  · intro i a b
    simp only [List.length_map] at b
    rw [hm i b]; simp only [List.getElem_map]
    have h : (qv[i].1, η qv[i].1) ∈ (vals qv η).exp := vals_mem.mpr ⟨List.mem_map_of_mem (List.getElem_mem _), rfl⟩
    exact .arg_EXP (.exp_VAR_subst h (.nodup (by simpa [vals, Function.comp_def] using hn) h))
  · intro i a b
    have a' : i < qv.length := by simpa [qps] using a
    rw [hm i a']; simp only [List.getElem_map, List.getElem_zip]
    exact .param_EXP (htl i (by omega) a').1
  · intro i a b c
    simp only [List.length_map] at a
    simp only [List.getElem_map, List.getElem_zip]
    exact .okArg_EXP (htl i (by omega) a).2

/-- **The clause that matches gives its result.** -/
theorem cs_call (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {K n k : ℕ} {pre post : List Cs} {c : Cs} (hx : lookupFun S x = some ⟨ps₀, t₀, (pre ++ c :: post).map Cs.cl⟩) (hI : CsI S K c)
    {vs ws : List Exp} (hv : ∀ v ∈ vs, IsVal v) (hw : ∀ v ∈ ws, IsVal v) (hs : vs.map strip = ws.map strip) (hm : MtV η c.l ws) (hpre : ∀ c' ∈ pre, dfC c'.l c.l = true ∧ c'.l.length = ws.length)
    (hq : QvOk fr bi S c.qv η) {t' : Typ} (h1 : SubstR fr (.typ (vals c.qv η) c.t t')) (h2 : SubstR fr (.typ {} t' t')) (hr : RgT S c.m n t') (hk : k + 1 ≤ 2 ^ n)
    (he : EV fr bi S c.nm η c.e (nE k)) : ∃ r, CallEval fr bi S x (vs.map .exp) r ∧ strip r = .inj dT c.m (.tup [nE k]) none := by
  have hlv : vs.length = ws.length := by simpa using congrArg List.length hs
  refine ⟨.inj t' c.m (.tup [nE k]) (some trueqpr), ⟨.reduceExp_step (.stepExp_CALL_apply hx fun e he => by obtain ⟨v, hv', h⟩ := List.mem_map.mp he; cases h; exact hv _ hv') ?_, .inj _ _ _ (.tup _ (by simp only [List.mem_singleton, forall_eq]; exact .num _))⟩, by simp [strip, stripL]⟩
  -- the clauses before it
  have skip : ∀ {pre : List Cs}, (∀ c' ∈ pre, dfC c'.l c.l = true ∧ c'.l.length = ws.length) → ∀ {r}, Holds fr bi (.reduceExp S (.match_ (vs.map .exp) ((c :: post).map Cs.cl)) r) →
      Holds fr bi (.reduceExp S (.match_ (vs.map .exp) ((pre ++ c :: post).map Cs.cl)) r) := by
    intro pre hp r h
    induction pre with
    | nil => exact h
    | cons c' pre ih => exact .reduceExp_step (cs_skip hs hv hm.cm (hp c' (.head _)).1 (by rw [hlv]; exact (hp c' (.head _)).2)) (ih fun c'' h' => hp c'' (.tail _ h'))
  refine skip hpre ?_
  -- the values of the variables
  have hηv : ∀ y ∈ c.nm, IsVal (η y) := by intro y hy; obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hy; exact (hq q hq').1
  have hηc : ∀ y ∈ c.nm, Cl fr (η y) := by intro y hy; obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hy; exact (hq q hq').2.1
  obtain ⟨e', he'⟩ := subst_ex hF K _ (.E c.e) le_rfl hI.sz (vals c.qv η)
  have hei := vals_ins hηv hI.ins he'
  obtain ⟨r, hr1, hr2⟩ := he.2 e' hei
  obtain rfl : r = nE k := by
    cases hr1.1 with
    | num => simpa [strip] using hr2
    | opt ov => cases ov <;> simp [strip] at hr2
    | _ => simp [strip] at hr2
  have hb' : SubstR fr (.exp (vals c.qv η) c.b (.inj t' c.m (.tup [e']) none)) := .exp_INJ h1 (.exp_TUP rfl (all2_one he')) rfl (fun a b h => by cases h)
  have hcl : SubstR fr (.exp {} (.inj t' c.m (.tup [e']) none) (.inj t' c.m (.tup [e']) none)) := .exp_INJ h2 (.exp_TUP rfl (all2_one (ins_cl hei hI.fl hηc))) rfl (fun a b h => by cases h)
  have hred : Holds fr bi (.reduceExp S (.inj t' c.m (.tup [e']) none) (some (.inj t' c.m (.tup [nE k]) (some trueqpr)))) := by
    refine reduce_trans (reduce_lift (fun a => .inj t' c.m (.tup [a]) none) (fun h => .stepExp_INJ_ctx2 ?_) hr1.2) (rg_red hF hr hk).2
    have := Holds.stepExp_TUP_ctx (Fresh := fr) (Bi := bi) (S := S) (es := [_]) (n := 0) rfl h
    simpa using this
  -- the patterns
  obtain ⟨qs, hql, hqs⟩ : ∃ qs : List Exp, qs.length = c.l.length ∧ ∀ i (a : i < c.l.length) (b : i < qs.length) (d : i < ws.length), SubstR fr (.exp (vals c.qv η) c.l[i].p qs[i]) ∧ IsVal qs[i] ∧ strip qs[i] = strip ws[i] := by
    have h0 := fun i a d => hm.get i a d
    have hml := hm.len
    obtain ⟨qs, h3, h4⟩ := Encode.choose_list (n := c.l.length) (P := fun i q => ∀ (a : i < c.l.length) (d : i < ws.length), SubstR fr (.exp (vals c.qv η) c.l[i].p q) ∧ IsVal q ∧ strip q = strip ws[i]) fun i hi => by
      rcases h0 i hi (by omega) with ⟨y, τ, τp, X, s, h5, h6⟩ | ⟨t, m, τp, P, h5, h6⟩
      · refine ⟨ws[i], fun _ _ => ⟨?_, hw _ (List.getElem_mem _), rfl⟩⟩
        rw [h5, ← h6]
        have hy : (y, η y) ∈ (vals c.qv η).exp := vals_mem.mpr ⟨List.mem_map.mpr ⟨(y, τ), List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, by rw [h5]; simp [Pc.q]⟩, rfl⟩, rfl⟩
        exact .exp_VAR_subst hy (.nodup (by simpa [vals, Function.comp_def, Cs.nm] using hI.nd) hy)
      · obtain ⟨y, rfl⟩ := hI.tc _ _ _ _ (h5 ▸ List.getElem_mem hi)
        refine ⟨.inj (.var y []) m (.tup []) (some trueqpr), fun _ _ => ⟨?_, .inj _ _ _ (.tup _ (by simp)), by rw [h6]; simp [strip, stripL]⟩⟩
        rw [h5]
        exact .exp_INJ (subst_var_nil' _ rfl _) (.exp_TUP rfl (fun _ h => by simp at h)) rfl (fun a b h h' => by cases h; cases h'; exact .quantprems (s' := {}) .refreshParams_nil (by intro q h; simp at h) rfl (fun _ h => by simp at h) rfl (fun _ h => by simp at h))
    exact ⟨qs, h3, fun i a b d => h4 i b a d⟩
  have hml := hm.len
  have hqv : ∀ q ∈ qs, IsVal q := by intro q hq; obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hq; exact (hqs i (by omega) h (by omega)).2.1
  have hsv : ∀ i (a : i < vs.length) (b : i < qs.length), SameVal vs[i] qs[i] := fun i a b => by
    refine strip_sameVal (hv _ (List.getElem_mem _)) (hqv _ (List.getElem_mem _)) ?_
    rw [(hqs i (by omega) b (by omega)).2.2]
    have := congrArg (·[i]?) hs
    simpa [a, show i < ws.length by omega] using this
  have hqm : ∀ {y t}, Param.exp y t ∈ qps c.qv → (y, t) ∈ c.qv := by
    intro y t h; obtain ⟨q, hq, he⟩ := List.mem_map.mp h; cases he; exact hq
  refine .reduceExp_step ?_ (reduce_trans (match_eq_all hcl _ vs qs [] rfl (by omega) hsv hv hqv) hred)
  refine .stepExp_MATCH_guess (s := vals c.qv η) (as'' := qs.map .exp) (vals_okD hI.nd hq) ?_ ?_ ?_ ⟨by simp [vals], by simp [vals], by simp [vals]⟩ (by simp [hql])
    (fun i a d => ?_) (.expprems .refreshPrems_nil (by rw [subst_app_nil']; exact hb') rfl (fun _ h => by simp at h))
    (bs := vs.map .exp) (bs' := qs.map .exp) ⟨rfl, rfl⟩ (fun i a d => .reduceArg_refl) (fun i a d => .reduceArg_refl) (fun i a d => ?_) .reducePrems_refl (by simpa [qps] using hI.ne)
  · intro y a h
    obtain ⟨h1, rfl⟩ := vals_mem.mp h
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp h1
    exact ⟨(hq q hq').1, q.2, List.mem_map_of_mem (f := fun q : Id × Typ => Param.exp q.1 q.2) hq'⟩
  · simpa [vals, Function.comp_def, Cs.nm] using hI.nd
  · intro y a t h h'
    obtain ⟨-, rfl⟩ := vals_mem.mp h
    obtain ⟨-, -, t', h3, -, h4⟩ := hq _ (hqm h')
    exact ⟨t', h3, h4⟩
  · simp only [List.length_map] at a d
    simp only [List.getElem_map]; exact .arg_EXP (hqs i a d (by omega)).1
  · simp only [List.length_map] at a d
    simp only [List.getElem_map]
    exact ⟨hv _ (List.getElem_mem _), hqv _ (List.getElem_mem _), hsv i a d⟩

end

end RuleTr
