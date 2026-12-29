import Spec2MaudeLean.FunLm

/-!
# Selecting elements: both sides (step H7 of `PLAN.md`)

`lf_correct`: a definition with the clauses of `FunLf.lean` has the same results in Maude. `lfC`: the test,
`checked_lf`: a definition that passes it has the same results (`DefSameP`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The arguments are well-typed values, and their annotations are plain type names. -/
def ArgsPl (S : Store) (fr : Id → Prop) (bi : Builtins) (ps : List Param) (vs : List Exp) : Prop :=
  WT fr bi S (paramTup ps) (.tup vs) ∧ Cl fr (.tup vs)

/-- `DefSame`, where Maude → IL is stated for the arguments of `ArgsPl`. -/
def DefSameP (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert) (x : Id) (f : Name × Name) : Prop :=
  ∃ d, lookupFun S x = some d ∧ (∀ p ∈ d.ps, isExpParam p = true) ∧ (∀ y t, .exp y t ∈ d.ps → t ∈ c.inputTypes) ∧
    ∀ vs ts, vs.length = d.ps.length → EncAll c (paramTypes d.ps) vs ts → ∀ v,
      (ArgsWT S fr bi d.ps vs → (∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v') → MaudeResults M E c d.t (callTerm f ts) v) ∧
      (ArgsPl S fr bi d.ps vs → MaudeResults M E c d.t (callTerm f ts) v → ∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v')

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}

theorem cl_list {vs : List Exp} (h : Cl fr (.list vs)) : ∀ v ∈ vs, Cl fr v := by
  unfold Cl at h
  cases h with
  | exp_LIST _ h => intro v hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact h i hi hi

theorem cl_mk {vs : List Exp} (h : ∀ v ∈ vs, Cl fr v) : Cl fr (.list vs) := .exp_LIST rfl (all2_refl h)

/-- The elements of a well-typed list. -/
theorem elOk_wt (hG : GoodS S Ns) (hT : GtS S) {y : Id} {m : Mixop} {τp : Typ} {tcs : List TypCase} (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩)
    (hm : ∀ t' qp, .mk m (.mk t' qp) ∈ tcs → t' = τp ∧ qp = trueqpr) (hte : TyOk S (.var y [])) (htp : TyOk S τp) (g1 : gt S (.var y []) = true) (g2 : gt S τp = true)
    (n1 : nmT (.var y []) = true) (n2 : nmT τp = true) (n3 : nmT (.iter (.var y []) .star) = true) (g3 : gt S (.iter (.var y []) .star) = true) {vs : List Exp}
    (h : WT fr bi S (.iter (.var y []) .star) (.list vs)) (hc : Cl fr (.list vs)) : ElOk fr bi S τp (.var y []) m vs := by
  obtain ⟨vs', h0, h1⟩ := wt_list h
  cases h0
  have mk : ∀ {τ v}, WT fr bi S τ v → gt S τ = true → nmT τ = true → Cl fr v → VarOk fr bi S τ v := fun h g n c =>
    ⟨wt_val h, wt_okExp h, (vx_valOf hG hT (wt_vx hT h g) (wt_val h) g).1 n, c⟩
  refine ⟨fun v hv => mk (h1 v hv) g1 n1 (cl_list hc v hv), fun v hv => ?_, fun t u q hv => ?_, fun us hu => ?_⟩
  · obtain ⟨t₀, m', e, _, _, _, rfl, -⟩ := wt_case' hy (h1 v hv); exact ⟨_, _, _, rfl⟩
  · obtain ⟨t₀, m', e, t', qp, _, he, hm', hw, -⟩ := wt_case' hy (h1 _ hv)
    cases he
    obtain ⟨rfl, -⟩ := hm _ _ hm'
    exact mk hw g2 n2 (cl_inj (cl_list hc _ hv))
  · have hw : WT fr bi S (.iter (.var y []) .star) (.list us) := .list (tyOk_okTyp hte) fun v hv => h1 v (hu.subset hv)
    exact mk hw g3 n3 (cl_mk fun v hv => cl_list hc v (hu.subset hv))

theorem lf_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) {x p₀ y : Id} {f : Name × Name} {τp : Typ} {m : Mixop} {n : Names} {cm : Name} {tcs : List TypCase} {t' : Typ}
    (h : LfOk S x [.exp p₀ (.iter (.var y []) .star)] (.iter τp .star) τp (.var y []) y m n) (hin : Typ.iter (.var y []) .star ∈ c.inputTypes)
    (hL : LfM M R K T A f.1 cm τp (.var y []) m) (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hmem : .mk m (.mk t' trueqpr) ∈ tcs)
    (hm : ∀ t' qp, .mk m (.mk t' qp) ∈ tcs → t' = τp ∧ qp = trueqpr) (h1 : n.p ≠ n.xs) (h2 : n.e ≠ n.ys) (h3 : n.z ≠ n.xs)
    (hte : TyOk S (.var y [])) (htp : TyOk S τp) (g1 : gt S (.var y []) = true) (g2 : gt S τp = true)
    (n1 : nmT (.var y []) = true) (n2 : nmT τp = true) (n3 : nmT (.iter (.var y []) .star) = true) (g3 : gt S (.iter (.var y []) .star) = true) : DefSameP S M E fr bi c x f := by
  refine ⟨_, h.hx, by simp [isExpParam], fun y' t ht => by simp at ht; rw [ht.2]; exact hin, fun vs ts hl henc v => ?_⟩
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨-, hlt, hall⟩ := henc
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlt.symm
  have h0 : Enc R .own (.iter (.var y []) .star) l t := hv.hc ▸ hall 0 (by simp [paramTypes]) (by simp) (by simp)
  obtain ⟨es, ts, rfl, rfl, hle, he⟩ := enc_list_inv h0
  obtain ⟨us, k1, k2, k3⟩ := lf_star hv.wm hL es ts hle he
  have hcall : callTerm f [seqT R ts] = .app f.1 [seqOf "__" R.nilT ts] := by rw [seqT_seqOf]; rfl
  have hout : Enc R .own (.iter τp .star) (.list (es.filterMap (payM m))) (seqOf "__" R.nilT us) := by rw [← seqT_seqOf]; exact .list k1 k2
  have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl k3 hout
  have hval : ∀ e ∈ es, IsVal e := by cases enc_val h0 with | list _ h => exact h
  have hstr : strip (.list (es.filterMap (payM m))) = .list (LF m (es.map strip)) := by simp [strip, stripL_eq, lf_strip]
  simp only [List.map_cons, List.map_nil, hcall]
  constructor
  · rintro - ⟨v', ⟨hr, hv'⟩, hs⟩
    rw [hres]
    have hD : Den fr bi S [] (fun _ _ => False) (.call x [.exp (.list es)]) (strip v') := den_reduce hr _ _ rfl (.data (isVal_data hv'))
    obtain ⟨vs', q1, q2, _, _, q3⟩ := den_call1 h.hx (by simp) (us := es.map strip) (fun w hw => by rw [hw.data_eq (isVal_data (.list _ hval))]; simp [strip, stripL_eq]) hD
    have := lf_sound h hy (fun t' qp hq => (hm t' qp hq).2) h1 h2 h3 _ vs' le_rfl q1 q3
    refine strip_sameVal (enc_val hout) (sameVal_isVal hs hv') ?_
    rw [hstr, sameVal_strip hs, this, q2]
  · rintro ⟨hw, hc⟩ hmr
    have hs := hres.mp hmr
    have hvl : IsVal v := by
      obtain ⟨_, _, _, _, _, he, _⟩ := hmr
      rw [hv.hc] at he; exact enc_val he
    obtain ⟨-, hw⟩ := wt_tup_ok (tbs := [.mk p₀ (.iter (.var y []) .star)]) (by simpa [TypBind.t] using TyOk.iter (by simp) hte) hw
    have hE := elOk_wt hv.gG hv.gT hy hm hte htp g1 g2 n1 n2 n3 g3 (hw 0 (by simp) (by simp)) (cl_tup hc _ (.head _))
    obtain ⟨r, hr, hsr⟩ := lf_complete hv.hF h hy hmem h1 h2 htp hte es hE
    exact ⟨r, ⟨hr.2, hr.1⟩, strip_sameVal hvl hr.1 (by rw [← sameVal_strip hs, hstr, hsr])⟩

end

/-! ## The test -/

structure LfD where
  p₀ : Id
  y : Id
  τp : Typ
  m : Mixop
  n : Names

/-- The clauses of `FunLf.lean`. -/
def lfIL (S : Store) (x : Id) : Option LfD :=
  match lookupFun S x with
  | some ⟨[.exp p₀ (.iter (.var y []) .star)], .iter τp .star, [
      .mk [] [.exp (.list [])] (.mk (.list []) []),
      .mk [.exp p t₁, .exp xs (.iter (.var y₁ []) .star)] [.exp (.cat (.list [.inj (.var y₂ []) m (.var p₁) (some (.mk [] []))]) (.iter (.var z₁) .star [.mk z₂ (.var y₃ []) (.var xs₁)]))]
        (.mk (.cat (.list [.var p₂]) (.call f₁ [.exp (.iter (.var z₃) .star [.mk z₄ (.var y₄ []) (.var xs₂)])])) []),
      .mk [.exp e (.var y₅ []), .exp ys (.iter (.var y₆ []) .star)] [.exp (.cat (.list [.var e₁]) (.iter (.var z₅) .star [.mk z₆ (.var y₇ []) (.var ys₁)]))]
        (.mk (.call f₂ [.exp (.iter (.var z₇) .star [.mk z₈ (.var y₈ []) (.var ys₂)])]) [.else_])]⟩ =>
    if tyB t₁ τp && (y₁ == y && y₂ == y && y₃ == y && y₄ == y && y₅ == y && y₆ == y && y₇ == y && y₈ == y) && (p₁ == p && p₂ == p && xs₁ == xs && xs₂ == xs && e₁ == e && ys₁ == ys && ys₂ == ys) &&
      (z₂ == z₁ && z₄ == z₃ && z₆ == z₅ && z₈ == z₇) && (f₁ == x && f₂ == x) then some ⟨p₀, y, τp, m, ⟨p, xs, z₁, z₃, e, ys, z₅, z₇⟩⟩ else none
  | _ => none

theorem lfIL_sound {S : Store} {x : Id} {d : LfD} (h : lfIL S x = some d) : LfOk S x [.exp d.p₀ (.iter (.var d.y []) .star)] (.iter d.τp .star) d.τp (.var d.y []) d.y d.m d.n := by
  unfold lfIL at h; split at h
  · rename_i h1
    split_ifs at h with h2
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨⟨⟨a, ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩ := h2
    obtain rfl := tyB_eq a
    exact ⟨h1⟩
  · cases h

/-- The Maude constructor of the case `m`. -/
def ctorNm (cs : List Case) (m : Mixop) : Name :=
  (cs.findSome? fun | .ctor m' op _ _ _ => if m' = m then some op else none | _ => none).getD ""

def lfE1 (R : Rep) (g : Name) (q : Stmt) : Bool := tEq q.lhs (.app g [R.nilT]) && tEq q.rhs R.nilT && q.cond.isEmpty && !q.attrs.any Check.isOwiseB
/-- `g(c(X) XS)`. -/
def lfL2 (g cm : Name) : Term → Option (Name × Name × Name)
  | .app g' [.app h [.app c [.var X s], .var Y s']] => if g' == g && h == "__" && c == cm && s' == STs then some (X, s, Y) else none
  | _ => none
def lfE2 (v : Ev) (τp : Typ) (g cm : Name) (q : Stmt) : Bool := match lfL2 g cm q.lhs with
  | some (X, s, Y) => X != Y && tEq q.rhs (.app "__" [elemT v.R τp (.var X s), .app g [.var Y STs]]) && q.cond.isEmpty && !q.attrs.any Check.isOwiseB &&
      !isKind s && s != "Universal" && Maude.subB v.M 8 (v.T.own v.R τp) s
  | none => false
def lfE3 (g : Name) (q : Stmt) : Bool := match q.lhs with
  | .app g' [.app h [.var X s, .var Y s']] => g' == g && h == "__" && s == ST && s' == STs && X != Y && tEq q.rhs (.app g [.var Y STs]) && q.cond.isEmpty && q.attrs.any Check.isOwiseB
  | _ => false

def lfMTests (v : Ev) (g cm : Name) (τp : Typ) (y : Id) (m : Mixop) : List (String × Bool) :=
  [("cases", match v.R.shape y with
      | some (.variant cs) => v.A.contains y && cs.all fun
        | .ctor m' op _ args tp => if m' = m then op == cm && (match args with | [a] => tyB a τp | _ => false) && !tp else op != cm
        | _ => false
      | _ => false),
   ("class", isOther v.R (.var y [])), ("op", freeB v.M v.K "__" cm && freeB v.M v.K "__" g),
   ("eqs", v.M.eqs.any (lfE1 v.R g) && v.M.eqs.any (lfE2 v τp g cm) && v.M.eqs.any (lfE3 g)),
   ("no other", v.M.eqs.all fun q => decide (topOp q.lhs ≠ some g) || q.attrs.any Check.isOwiseB || tEq q.lhs (.app g [v.R.nilT]) || (lfL2 g cm q.lhs).isSome),
   ("sorts", !isKind ST && !isKind STs)]

theorem not_owise {q : Stmt} (h : q.attrs.any Check.isOwiseB = false) : ¬ IsOwise q := fun ho => by
  have : q.attrs.any Check.isOwiseB = true := List.any_eq_true.mpr ⟨_, ho, rfl⟩
  rw [this] at h; cases h
theorem is_owise {q : Stmt} (h : q.attrs.any Check.isOwiseB = true) : IsOwise q := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  cases a <;> simp [Check.isOwiseB] at h; exact ha

theorem lfL2_eq {g cm X s Y : Name} {t : Term} (h : lfL2 g cm t = some (X, s, Y)) : t = .app g [.app "__" [.app cm [.var X s], .var Y STs]] := by
  unfold lfL2 at h; split at h
  · split_ifs at h with h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
    cases h; rfl
  · cases h

theorem lfM_sound {v : Ev} {g cm : Name} {τp : Typ} {y : Id} {m : Mixop} (h : (lfMTests v g cm τp y m).all (·.2) = true) : LfM v.M v.R v.K v.T v.A g cm τp (.var y []) m := by
  simp only [lfMTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, ⟨h3, h4⟩, ⟨⟨h5, h6⟩, h7⟩, h8, h9, h10⟩ := h
  refine ⟨?_, isOther_eq h2, h3, h4, ?_, ?_, ?_, fun q hq ht ho => ?_, h9, h10⟩
  · split at h1
    · rename_i cs hx
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true] at h1
      refine ⟨y, cs, rfl, h1.1, hx, fun c hc => ?_⟩
      have := h1.2 c hc
      split at this
      · rename_i m' op srt args tp
        refine ⟨m', op, srt, args, tp, rfl, fun hm => ?_, fun hm => ?_⟩
        · rw [if_pos hm] at this
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
          obtain ⟨⟨h1, h2⟩, h3⟩ := this
          split at h2
          · exact ⟨h1, by rw [tyB_eq h2], h3⟩
          · cases h2
        · rw [if_neg hm] at this; simpa using this
      · cases this
    · cases h1
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h5
    simp only [lfE1, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
    exact ⟨q, hq, not_owise h.2, (tEq_iff _ _).mp h.1.1.1, (tEq_iff _ _).mp h.1.1.2, h.1.2⟩
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h6
    unfold lfE2 at h; split at h
    · rename_i X s Y hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, i⟩ := h
      exact ⟨q, hq, X, Y, s, a, not_owise d, lfL2_eq hl, (tEq_iff _ _).mp b, c, e, f, Maude.subB_sound i⟩
    · cases h
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h7
    unfold lfE3 at h; split at h
    · rename_i g' h' X s Y s' hl
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, a⟩, b⟩, c⟩, d⟩ := h
      exact ⟨q, hq, X, Y, a, is_owise d, hl, (tEq_iff _ _).mp b, c⟩
    · cases h
  · have := List.all_eq_true.mp h8 q hq
    simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.or_eq_true] at this
    rcases this with (h | h) | h
    · exact (ho (is_owise h)).elim
    · exact .inl ((tEq_iff _ _).mp h)
    · obtain ⟨⟨X, s, Y⟩, h⟩ := Option.isSome_iff_exists.mp h
      exact .inr ⟨X, Y, s, lfL2_eq h⟩

def lfCm (v : Ev) (d : LfD) : Name := match v.R.shape d.y with | some (.variant cs) => ctorNm cs d.m | _ => ""

def lfTests (v : Ev) (inputs : List Typ) (f : Name) (d : LfD) : List (String × Bool) :=
  [("params", inputs.any (tyB · (.iter (.var d.y []) .star))), ("names", d.n.p != d.n.xs && d.n.e != d.n.ys && d.n.z != d.n.xs),
   ("case", match declV v.S d.y with
      | some tcs => (tcs.any fun | .mk m' (.mk _ (.mk [] [])) => decide (m' = d.m) | _ => false) &&
          tcs.all fun | .mk m' (.mk t' qp) => decide (m' ≠ d.m) || (tyB t' d.τp && match qp with | .mk [] [] => true | _ => false)
      | none => false),
   ("types", tyOkB v.S 8 (.var d.y []) && tyOkB v.S 8 d.τp && gt v.S (.var d.y []) && gt v.S d.τp && gt v.S (.iter (.var d.y []) .star)),
   ("names of types", nmT (.var d.y []) && nmT d.τp && nmT (.iter (.var d.y []) .star))] ++ lfMTests v f (lfCm v d) d.τp d.y d.m

def lfC (v : Ev) (inputs : List Typ) (x : Id) (f : Name) : Option LfD :=
  (lfIL v.S x).bind fun d => if (lfTests v inputs f d).all (·.2) then some d else none

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_lf {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : LfD} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : lfC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) :
    DefSameP (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, -, -⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  simp only [lfTests, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
  obtain ⟨⟨a, ⟨⟨b1, b2⟩, b3⟩, c1, ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, ⟨e1, e2⟩, e3⟩, hM⟩ := h3
  obtain ⟨τ', h4, h5⟩ := List.any_eq_true.mp a
  split at c1
  · rename_i tcs hy
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at c1
    obtain ⟨⟨tc, i1, i2⟩, i3⟩ := c1
    have hmem : ∃ t', .mk d.m (.mk t' trueqpr) ∈ tcs := by
      split at i2
      · rename_i m' t'; exact ⟨t', by rw [← of_decide_eq_true i2]; exact i1⟩
      · cases i2
    obtain ⟨t', hmem⟩ := hmem
    refine lf_correct henv (lfIL_sound h1) (by rw [← tyB_eq h5]; exact h4) (lfM_sound hM) (declV_eq hy) hmem (fun t' qp hq => ?_) b1 b2 b3
      (tyOkB_sound d1) (tyOkB_sound d2) d3 d4 e1 e2 e3 d5
    have := i3 _ hq
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, ne_eq, not_true_eq_false, false_or] at this
    refine ⟨tyB_eq this.1, ?_⟩
    have h6 := this.2
    split at h6
    · rfl
    · cases h6
  · cases c1

end RuleTr
