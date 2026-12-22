import Spec2MaudeLean.FunFn

/-!
# The test for a definition with one clause (step H7 of `PLAN.md`)

`fnC`: the test for the definition `$x` and the operator `f`. `checked_fun`: a definition that
passes the test has the same results in Maude (`DefSame`), for the modules that `check` accepts.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Bodies -/

def isNative (R : Rep) (τ : Typ) : Bool := match R.clsOf τ with | .native => true | _ => false
theorem isNative_iff : isNative R τ = true ↔ R.clsOf τ = .native := by unfold isNative; split <;> simp_all
def isOther (R : Rep) (τ : Typ) : Bool := match R.clsOf τ with | .other => true | _ => false
theorem isOther_eq (h : isOther R τ = true) : R.clsOf τ = .other := by unfold isOther at h; split at h <;> simp_all

def findO (O : List VE) (y : Id) (X s : Name) : Option VE := O.find? fun v => v.y == y && v.X == X && v.s == s
theorem findO_mem (h : findO O y X s = some v) : v ∈ O ∧ v.y = y ∧ v.X = X ∧ v.s = s := by
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨List.mem_of_find?_eq_some h, h1.1.1, h1.1.2, h1.2⟩

def structS (R : Rep) (x : Id) : Option (List (Formal.Atom × Typ)) := match R.shape x with | some (.struct fs) => some fs | _ => none
theorem structS_eq (h : structS R x = some fs) : R.shape x = some (.struct fs) := by unfold structS at h; split at h <;> simp_all

def accC (R : Rep) (O : List VE) : Exp → Term → Option Typ
  | .var y, .var X s => (findO O y X s).map (·.τ)
  | .acc e (.dot .root a), .app "_._" [P, K] => match accC R O e P with
    | some (.var x _) => match structS R x with
      | some fs => match fs.find? fun p => decide (p.1 = a) with
        | some p => if tEq K (qid a) && !isNative R p.2 then some p.2 else none
        | none => none
      | none => none
    | _ => none
  | _, _ => none

theorem accC_sound : ∀ {e P τ}, accC R O e P = some τ → AccT R O τ e P := by
  intro e P
  fun_induction accC R O e P with
  | case1 y X s =>
    intro τ h
    obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h2, rfl, rfl, rfl⟩ := findO_mem h1
    exact .var h2
  | case2 e a P K x as h1 fs h2 p h3 h4 ih =>
    intro τ h; cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
    obtain rfl := (tEq_iff _ _).mp h4.1
    obtain ⟨i, hi, h5⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some h3)
    have h6 := List.find?_some h3
    simp only [decide_eq_true_eq] at h6; subst h6
    refine .dot (i := i) (ih h1) (structS_eq h2) (by rw [List.getElem?_eq_getElem hi, h5]) fun hn => ?_
    rw [isNative_iff.mpr hn] at h4; cases h4.2
  | _ => intro τ h; cases h

/-- The variable of an index. -/
def ixV (R : Rep) (O : List VE) : Exp → Term → Bool
  | .sel (.acc (.var y) (.proj .root m)) 0, .var X s => match findO O y X s with
    | some v => match v.τ with | .var z _ => (match natTyB R 8 z with | some m' => decide (m' = m) | none => false) | _ => false
    | none => false
  | _, _ => false

theorem ixV_sound (h : ixV R O e P = true) : ∃ v ∈ O, ∃ m, IxV R v.τ m ∧ e = .sel (.acc (.var v.y) (.proj .root m)) 0 ∧ P = .var v.X v.s := by
  unfold ixV at h; split at h
  · split at h
    · rename_i v h1
      obtain ⟨h2, rfl, rfl, rfl⟩ := findO_mem h1
      split at h
      · rename_i z as h3
        split at h
        · rename_i m' h4
          simp only [decide_eq_true_eq] at h; subst h
          refine ⟨v, h2, _, fun w t he => ?_, rfl, rfl⟩
          rw [h3] at he
          obtain ⟨t₀, n, h5, h6⟩ := (natTyB_sound h4 _ _ _).mp he
          exact ⟨n, t₀, h5, h6⟩
        · cases h
      · cases h
    · cases h
  · cases h

def ixC (R : Rep) (O : List VE) (i : Exp) (I : Term) : Bool :=
  ixV R O i I || match i, I with
  | .acc e (.idx .root j), .app "#rat" [.app "_[_]" [P, J]] => ixV R O j J && match accC R O e P with
    | some (.iter τ .star) => isNative R τ && alNatB R 8 τ
    | _ => false
  | _, _ => false

theorem ixC_sound (h : ixC R O i I = true) : IxT R O i I := by
  unfold ixC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨v, h1, m, h2, rfl, rfl⟩ := ixV_sound h; exact .var h1 h2
  · split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h0, m, h3, rfl, rfl⟩ := ixV_sound h1
      split at h2
      · rename_i h4
        rw [Bool.and_eq_true] at h2
        exact .rat h0 h3 (accC_sound h4) (isNative_iff.mp h2.1) (alNatB_sound h2.2)
      · cases h2
    · cases h

def bdC (R : Rep) (A : List Id) (O : List VE) (τ : Typ) (e : Exp) (P : Term) : Bool :=
  (match accC R O e P with | some τ' => tyB τ' τ | none => false) || match e, P with
  | .acc e (.idx .root i), .app "_[_]" [P, I] => ixC R O i I && isOther R τ && (match τ with | .var x _ => A.contains x | _ => false) &&
    match accC R O e P with | some (.iter τ' .star) => tyB τ' τ | _ => false
  | _, _ => false

theorem bdC_sound (h : bdC R A O τ e P = true) : BdT R A O τ e P := by
  unfold bdC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · rename_i h1; rw [tyB_eq h] at h1; exact .acc (accC_sound h1)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      split at h4
      · rename_i h5
        obtain rfl := tyB_eq h4
        refine .idx (accC_sound h5) (isOther_eq h2) ?_ (ixC_sound h1)
        split at h3
        · exact ⟨_, _, rfl, by simpa using h3⟩
        · cases h3
      · cases h4
    · cases h

/-! ## The module -/

def envTests (v : Ev) (Ns : List Id) : List (String × Bool) :=
  [("gt", gtSB v.S), ("good", goodB v.S Ns), ("sk", skB v.M v.K v.R.nilT), ("dot", dotB v.M v.R.emptyT),
   ("rl", (Check.rlHeads v.M).all fun g => !v.R.encName g && g != "_[_]" && g != "#rat"), ("idx", !v.R.encName "_[_]"), ("seq", seqEqB v.M "__" v.R.nilT)]

def envB (v : Ev) (Ns : List Id) : Bool := (envTests v Ns).all (·.2)

/-! ## The definition -/

structure FnD where
  ps₀ : List Param
  t₀ : Typ
  qv : List (Id × Typ)
  ps : List Exp
  b : Exp
  Ps : List Term
  Os : List (List Occ)
  st : Stmt

def isVarO : Occ → Bool | .var _ => true | _ => false
theorem varsOf_map {O : List Occ} (h : O.all isVarO = true) : O = (varsOf O).map .var := by
  induction O with
  | nil => rfl
  | cons o O ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h, h'⟩ := h
    cases o <;> simp [isVarO] at h
    simp only [varsOf, List.filterMap_cons, List.map_cons, List.cons.injEq, true_and]; exact ih h'

/-- The parts of the definition `$x` and its equation. -/
def fnParts (v : Ev) (x : Id) (f : Name) : Option FnD :=
  match lookupFun v.S x with
  | some ⟨ps₀, t₀, [.mk qs as (.mk b [])]⟩ => match expPs qs, as.mapM Check.expArg?, v.M.eqs.find? fun q => topOp q.lhs == some f with
    | some qv, some ps, some st => match st.lhs with
      | .app _ Ps =>
        let c : CkE := ⟨v.S, v.R, qv, qv.map (·.1), v.q, v.A.contains, v.B.contains⟩
        (((paramTypes ps₀).zip (ps.zip Ps)).mapM fun p => ckT c 60 p.1 p.2.1 p.2.2).map fun Os => ⟨ps₀, t₀, qv, ps, b, Ps, Os, st⟩
      | _ => none
    | _, _, _ => none
  | _ => none

def szK : ℕ := 100000

def fnTests (v : Ev) (inputs : List Typ) (f : Name) (d : FnD) : List (String × Bool) :=
  let O := varsOf d.Os.flatten
  let τs := paramTypes d.ps₀
  [("params", d.ps₀.all isExpParam && d.ps₀.all fun | .exp _ τ => inputs.any (tyB · τ) | _ => false),
   ("arity", !d.ps.isEmpty && d.ps.length == τs.length && d.Ps.length == d.ps.length),
   ("param types", τs.all fun τ => tyOkB v.S 8 τ && gt v.S τ),
   ("patterns", (τs.zip d.ps).all (fun p => patT v.S d.qv p.1 p.2) && d.ps.all pat && decide (d.ps.flatMap evars).Nodup),
   ("occurrences", d.Os.flatten.all isVarO && O.all fun w => w.k == .own && d.qv.any (fun q => q.1 == w.y && tyB q.2 w.τ) && srtVB v w),
   ("linear", decide (d.Os.flatten.flatMap Occ.iv).Nodup && decide (d.Os.flatten.flatMap Occ.mv).Nodup),
   ("variables", decide (d.qv.map (·.1)).Nodup && d.qv.all fun q => (d.ps.flatMap evars).contains q.1 && tyOkB v.S 8 q.2 && gt v.S q.2 && nmT q.2),
   ("covered", (d.b :: d.ps).all (insB (d.qv.map (·.1))) && flat d.b),
   ("body", bdC v.R v.A O d.t₀ d.b d.st.rhs),
   ("equation", !d.st.attrs.any Check.isOwiseB && tEq d.st.lhs (.app f d.Ps) && d.st.cond.isEmpty && eqSet d.st.lhs.vars (d.Os.flatten.flatMap Occ.mv)),
   ("one equation", v.M.eqs.all fun q => topOp q.lhs != some f || tEq q.lhs d.st.lhs),
   ("operator", (freeOpB v.M f (fun _ => false) || freeB v.M v.K "__" f && v.M.ops.all fun d => d.name != f || !d.attrs.any Attr.isSpecial) && !(Check.rlHeads v.M).contains f && !v.R.encName f),
   ("size", (d.b :: d.ps).all fun e => decide (szE szK e < szK))]

def fnC (v : Ev) (inputs : List Typ) (x : Id) (f : Name) : Option FnD :=
  (fnParts v x f).bind fun d => if (fnTests v inputs f d).all (·.2) then some d else none

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {v : Ev} {c : Cert}

theorem fnC_sound {inputs : List Typ} {x : Id} {f : Name × Name} {d : FnD} (h : fnC v inputs x f.1 = some d) :
    (∀ e ∈ d.b :: d.ps, szE szK e < szK) ∧
    FnOk v.S v.M v.R v.K v.T v.A inputs ⟨fun P => v.q P = true, (· ∈ v.A), (· ∈ v.B)⟩ x f d.ps₀ d.t₀ d.qv d.ps d.b d.Ps d.st.rhs d.Os (varsOf d.Os.flatten) d.st := by
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h2 with h3
  cases h2
  unfold fnParts at h1
  split at h1
  · rename_i ps₀ t₀ qs as b hx
    split at h1
    · rename_i qv ps st g1 g2 g3
      split at h1
      · rename_i f' Ps g4
        obtain ⟨Os, g5, rfl⟩ := Option.map_eq_some_iff.mp h1
        simp only [fnTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          beq_iff_eq, List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq, Bool.or_eq_true, List.isEmpty_iff] at h3
        obtain ⟨⟨a1, a2⟩, ⟨⟨b1, b2⟩, b3⟩, c1, ⟨⟨d1, d2⟩, d3⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨i1, i2⟩, ⟨j1, j2⟩, k1, ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, m1, ⟨⟨n1, n2⟩, n3⟩, o1⟩ := h3
        have l2 := (tEq_iff _ _).mp l2
        have k0 := expPs_eq g1
        have k1' := Check.mapM_expArg g2
        subst k0 k1'
        obtain ⟨g6, g7⟩ := mapM_idx g5
        simp only [List.length_zip] at g6
        have hQ : (⟨v.S, v.R, qv, qv.map (·.1), v.q, v.A.contains, v.B.contains⟩ : CkE).Q = ⟨fun P => v.q P = true, (· ∈ v.A), (· ∈ v.B)⟩ := by
          simp only [CkE.Q, TrP.mk.injEq, true_and]; constructor <;> funext x <;> simp
        have hz : (paramTypes ps₀).length = ps.length := b2.symm
        have hy : Os.length = ps.length := by rw [← g6, hz, b3]; simp
        refine ⟨List.forall_mem_cons.mpr o1, ?_⟩
        refine
          { hx := hx
            hexp := a1
            hin := fun y τ hp => ?_
            ne := b1
            l₁ := b2
            l₂ := b3
            l₃ := hy
            tyP := fun τ hτ => ⟨tyOkB_sound (c1 τ hτ).1, (c1 τ hτ).2⟩
            pt := fun i h₁ h₂ => d1 (_, _) (List.mem_iff_getElem.mpr ⟨i, by simpa using ⟨h₁, h₂⟩, by simp⟩)
            pp := d2
            nd := d3
            tr := fun i h₁ h₂ h₃ h₄ => ?_
            ov := varsOf_map (List.all_eq_true.mpr e1)
            ok := fun w hw => ?_
            oiv := f1
            omv := f2
            cov := fun q hq => by simpa using (i2 q hq).1.1.1
            qok := fun q hq => ⟨tyOkB_sound (i2 q hq).1.1.2, (i2 q hq).1.2, (i2 q hq).2⟩
            qnd := i1
            ins := List.forall_mem_cons.mpr j1
            fl := j2
            body := bdC_sound k1
            hst := List.mem_of_find?_eq_some g3
            how := fun ho => ?_
            hl := l2
            hr := rfl
            hc := l3
            bnd := fun w => eqSet_iff l4 w
            uniq := fun q hq ht => (tEq_iff _ _).mp ((m1 q hq).resolve_left fun h => h ht)
            free := n1.imp (fun n1 => freeOpB_sound n1 (fun _ _ _ _ => trivial) (fun _ _ h => by cases h))
              fun n1 => ⟨n1.1, fun d hd hn => notSpecial ((n1.2 d hd).resolve_left fun h => h hn)⟩
            rl := fun h => ?_
            en := n3 }
        · have := a2 _ hp
          obtain ⟨τ', h4, h5⟩ := List.any_eq_true.mp this
          rw [← tyB_eq h5]; exact h4
        · have := g7 i (by simpa using ⟨h₁, h₂, h₃⟩) h₄
          simp only [List.getElem_zip] at this
          rw [← hQ]
          exact (ck_sound _ _).1 _ _ _ _ this
        · obtain ⟨⟨h4, h5⟩, h6⟩ := e2 w hw
          obtain ⟨q, h7, h8⟩ := List.any_eq_true.mp h5
          simp only [Bool.and_eq_true, beq_iff_eq] at h8
          refine ⟨h4, ?_, srtVB_sound h6⟩
          rw [← h8.1, ← tyB_eq h8.2]; exact h7
        · have : st.attrs.any Check.isOwiseB = true := List.any_eq_true.mpr ⟨_, ho, rfl⟩
          simp [this] at l1
        · have := Check.rlHead_mem h
          simp [this] at n2
      · cases h1
    · cases h1
  · cases h1

/-! ## The statement -/

/-- The arguments are values of the parameter types whose annotations are plain type names. -/
def ArgsCl (S : Store) (fr : Id → Prop) (bi : Builtins) (ps : List Param) (vs : List Exp) : Prop :=
  ∃ ws, SameVal (.tup vs) (.tup ws) ∧ WT fr bi S (paramTup ps) (.tup ws) ∧ Cl fr (.tup ws)

/-- `Goal.DefCorrect`, where Maude → IL is stated for the arguments of `ArgsCl`. -/
def DefSame (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert) (x : Id) (f : Name × Name) : Prop :=
  ∃ d, lookupFun S x = some d ∧ (∀ p ∈ d.ps, isExpParam p = true) ∧ (∀ y t, .exp y t ∈ d.ps → t ∈ c.inputTypes) ∧
    ∀ vs ts, vs.length = d.ps.length → EncAll c (paramTypes d.ps) vs ts → ∀ v,
      (ArgsWT S fr bi d.ps vs → (∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v') → MaudeResults M E c d.t (callTerm f ts) v) ∧
      (ArgsCl S fr bi d.ps vs → MaudeResults M E c d.t (callTerm f ts) v → ∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v')

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_fun {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : FnD} {Ns : List Id}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : fnC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) :
    DefSame (FromIL.storeOf F) M E fr bi c x f := by
  unfold Check.check at hck
  rw [hFl] at hck
  simp only [hR] at hck
  split at hck
  · rename_i hok
    split at hck
    · rename_i henc
      cases hck
      have hM := Check.moduleOk_sound hok
      obtain ⟨h1, he, hs, hsh⟩ := Check.table_spec hR
      have hwf := Check.table_wf hs (Check.encOkB_class henc)
      have hmo := Check.table_mod hs h1 he henc
      have hen : EncOk (FromIL.storeOf F) M E (Check.cert (FromIL.storeOf F) M R) := by
        refine encOk rfl hwf hmo (Check.table_repOk hsh henc) ?_ hE hM.eqPos hM.eqRooted (Check.table_names henc)
        intro τ hτ
        simp only [Check.cert, Check.inputs, List.mem_cons, List.mem_map] at hτ
        rcases hτ with rfl | rfl | ⟨x, hx, rfl⟩
        · exact .nat
        · exact .bool
        · exact .var hx
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, -, -⟩ := ev_sound hv
      obtain ⟨hm, hT⟩ := maOkB_sound (R := R) hwf mkEv_kind g2 g1
      simp only [envB, envTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hn
      obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hn
      have hN : Na M E R (freeB M (mkEv (FromIL.storeOf F) M R).K "__" · = true) := ⟨hE, hk, hM, hm.sm, g3, g4, g5⟩
      obtain ⟨hsz, hfn⟩ := fnC_sound (f := f) hb
      have henv : EnvOk (FromIL.storeOf F) M E (Check.cert (FromIL.storeOf F) M R) R (mkEv (FromIL.storeOf F) M R).K (mkEv (FromIL.storeOf F) M R).T
          (mkEv (FromIL.storeOf F) M R).A Ns (mkEv (FromIL.storeOf F) M R).F
          ⟨fun P => (mkEv (FromIL.storeOf F) M R).q P = true, (· ∈ (mkEv (FromIL.storeOf F) M R).A), (· ∈ (mkEv (FromIL.storeOf F) M R).B)⟩ fr :=
        { hF := hF
          hE := hE
          hrp := hM.rlPos
          hrr := hM.rlRooted
          hp := hM.eqPos
          hrl := fun g hg => (n5 g (Check.rlHead_mem hg)).1.1
          hMo := hmo
          hen := hen
          hc := rfl
          bd := ⟨hm, ⟨hN, n3⟩, hwf, hT, n4, fun h => hen.canon h⟩
          hU := g6
          hFr := g7
          hQ := rfl
          hQb := rfl
          hQq := fun P h => q_ok mkEv_kind h
          sq := seqEqB_sound n7
          gT := gtSB_sound n1
          gG := goodB_sound n2
          idxN := ⟨n6, fun h => (n5 _ (Check.rlHead_mem h)).1.2 rfl, fun h => (n5 _ (Check.rlHead_mem h)).2 rfl⟩ }
      refine ⟨_, hfn.hx, hfn.hexp, hfn.hin, fun vs ts _ henc v => ⟨?_, ?_⟩⟩
      · rintro ⟨ws, hsw, hw⟩; exact (fun_correct henv hfn hsz henc hsw hw v).1
      · rintro ⟨ws, hsw, hw, hcl⟩; exact (fun_correct henv hfn hsz henc hsw hw v).2 hcl
    · cases hck
  · cases hck

end

end RuleTr
