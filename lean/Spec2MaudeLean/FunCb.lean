import Spec2MaudeLean.FunFn
import Spec2MaudeLean.FunXc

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

/-! ## The module -/

def envTests (v : Ev) (Ns : List Id) : List (String × Bool) :=
  [("gt", gtSB v.S), ("good", goodB v.S Ns), ("sk", skB v.M v.K v.R.nilT), ("dot", dotB v.M v.R.emptyT),
   ("rl", (Check.rlHeads v.M).all fun g => !v.R.encName g && g != "#rat"), ("rd", rdOps.all fun g => !v.R.encName g && !(Check.rlHeads v.M).contains g && v.M.eqs.any fun q => topOp q.lhs == some g),
   ("st", stB v.M v.K v.R.nilT), ("wr", wrB v.M), ("seq", seqEqB v.M "__" v.R.nilT)]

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

def natBool : Typ → Bool
  | .op (.num .nat) | .op .bool => true
  | _ => false

def clAt : Clause → Bool
  | .mk _ as _ => as.all fun | .exp e => isAt e | _ => false

/-- Both truth values have a clause. -/
def totC (d : FunDef) : Bool := (match Goal.paramTypes d.ps with | [τ] => tyB τ boolT | _ => false) && [true, false].all fun b => d.cls.any fun
  | .mk _ [.exp (.bool b')] _ => b' == b
  | _ => false

/-- The closed definition `$x` with the operator `g`, called from another definition. -/
def calC (v : Ev) (x : Id) (g : Name) : Option (List Typ × Typ) :=
  match Check.closedEntry v.S v.M v.R x, lookupFun v.S x with
  | some f, some d => if f.1 == g && freeOpB v.M g (fun _ => false) && d.cls.all clAt && (paramTypes d.ps).all (fun τ => natBool τ || alNatB v.R 8 τ) && !(paramTypes d.ps).isEmpty && ((v.M.ops.all fun o => o.name != g || isKind o.range) || totC d) then
      some (paramTypes d.ps, d.t) else none
  | _, _ => none

/-- The test for a body. -/
def boC (v : Ev) (O : List VE) (τ : Typ) (e : Exp) (P : Term) : Bool :=
  xtC v O 6 τ e P || match e, P with
  | .call x as, .app g Ps => (match calC v x g, as.mapM Check.expArg? with
    | some (τs, τ'), some es => tyB τ' τ && es.length == τs.length && Ps.length == τs.length &&
        (τs.zip (es.zip Ps)).all fun p => match accC v.R O p.2.1 p.2.2 with | some τ₁ => tyB τ₁ p.1 | none => false
    | _, _ => false)
  | _, _ => false

/-- `P` is `i.0` for a variable `i` of `O`. -/
def ixnC (R : Rep) (O : List VE) (y : Id) (m : Mixop) (X s : Name) : Bool := ixV R O (ixE y m) (.var X s)

/-- The test for a number that always has a value. -/
def toC (R : Rep) (O : List VE) : ℕ → Exp → Term → Bool
  | 0, _, _ => false
  | n + 1, e, P => (match accC R O e P with | some τ => alNatB R 8 τ | none => false) || match e, P with
      | .num (.nat m), P => tEq P (natLit m)
      | .sel (.acc (.var y) (.proj .root m)) 0, .var X s => ixnC R O y m X s
      | .bin (.num .pow) e₁ e₂, .app f [P₁, P₂] => f == "_^_" && toC R O n e₁ P₁ && toC R O n e₂ P₂
      | .bin (.num .add) e₁ e₂, .app f [P₁, P₂] => f == "_+_" && ((toC R O n e₁ P₁ && toC R O n e₂ P₂) || (toC R O n e₁ P₂ && toC R O n e₂ P₁))
      | .bin (.num .mul) e₁ e₂, .app f [P₁, P₂] => f == "_*_" && ((toC R O n e₁ P₁ && toC R O n e₂ P₂) || (toC R O n e₁ P₂ && toC R O n e₂ P₁))
      | _, _ => false

/-- The test for an argument of a call. -/
def arC (R : Rep) (O : List VE) (τ : Typ) (e : Exp) (P : Term) : Bool :=
  (match accC R O e P with | some τ₁ => tyB τ₁ τ | none => false) || (alNatB R 8 τ && toC R O 12 e P)

/-- An integer that is read, and the integer of a number that always has a value. -/
def iaC (R : Rep) (O : List VE) (e : Exp) (P : Term) : Bool := match accC R O e P with | some τ => tyB τ intT | none => false
def itC (R : Rep) (O : List VE) (e : Exp) : Term → Bool
  | .app f [P, a, b] => f == convN && tEq a (tyT .nat) && tEq b (tyT .int) && toC R O 12 e P
  | _ => false

/-- The test for a number: an integer (`i`) or a natural number. -/
def nuD (v : Ev) (cc : Id → Name → Option (List Typ × Typ)) (O : List VE) : ℕ → Bool → Exp → Term → Bool
  | 0, _, _, _ => false
  | n + 1, i, e, P => (!i && (match e with | .num (.nat m) => tEq P (natLit m) | _ => false)) ||
      (i && (match e with | .cvt (.num (.nat m)) .nat .int => tEq P (natLit m) | _ => false)) || (!i && toC v.R O 12 e P) ||
      (match accC v.R O e P with | some τ => if i then tyB τ intT else alNatB v.R 8 τ | none => false) ||
      match e, P with
      | .call x as, .app g Ps => !gone.contains g && (match cc x g, as.mapM Check.expArg? with
        | some (τs, τ), some es => (if i then tyB τ intT else alNatB v.R 8 τ) && es.length == τs.length && Ps.length == τs.length &&
            (τs.zip (es.zip Ps)).all fun p => arC v.R O p.1 p.2.1 p.2.2
        | _, _ => false)
      | .cvt e .nat .int, .app f [P, a, b] => i && f == convN && tEq a (tyT .nat) && tEq b (tyT .int) && nuD v cc O n false e P
      | .cvt e .int .nat, .app f [P, a, b] => !i && f == convN && tEq a (tyT .int) && tEq b (tyT .nat) && nuD v cc O n true e P
      | .bin (.num .sub) e₁ e₂, .app f [P₁, P₂] => i && f == "_-_" && nuD v cc O n true e₁ P₁ && nuD v cc O n true e₂ P₂
      | .un (.num .minus) e, .app f [P] => i && f == "-_" && nuD v cc O n true e P
      | .bin (.num .add) e₁ (.cvt e₂ .nat .int), .app f [P₁, P₂] => i && f == "_+_" && ((iaC v.R O e₁ P₁ && itC v.R O e₂ P₂) || (iaC v.R O e₁ P₂ && itC v.R O e₂ P₁))
      | .bin (.num .pow) e₁ e₂, .app f [P₁, P₂] => !i && f == "_^_" && nuD v cc O n false e₁ P₁ && nuD v cc O n false e₂ P₂
      | .bin (.num .mod) e₁ (.bin (.num .pow) (.num (.nat (m + 1))) e₂), .app f [P₁, .app f' [K, P₂]] =>
        !i && f == "_rem_" && f' == "_^_" && tEq K (natLit (m + 1)) && nuD v cc O n false e₁ P₁ && nuD v cc O n false e₂ P₂
      | .bin (.num .mod) e₁ (.cvt (.bin (.num .pow) (.num (.nat (m + 1))) e₂) .nat .int), .app f [P₁, .app f'' [.app f' [K, P₂], a, b]] =>
        i && f == "_rem_" && f' == "_^_" && f'' == convN && tEq K (natLit (m + 1)) && tEq a (tyT .nat) && tEq b (tyT .int) && nuD v cc O n true e₁ P₁ && nuD v cc O n false e₂ P₂
      | _, _ => false

/-- Only closed definitions are called. -/
abbrev nuC (v : Ev) := nuD v (calC v)

def bnC (v : Ev) (O : List VE) (τ : Typ) (e : Exp) (P : Term) : Bool :=
  boC v O τ e P || (nuB v.M v.R && alNatB v.R 8 τ && nuC v O 12 false e P)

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
   ("body", bnC v O d.t₀ d.b d.st.rhs),
   ("equation", !d.st.attrs.any Check.isOwiseB && tEq d.st.lhs (.app f d.Ps) && d.st.cond.isEmpty && eqSet d.st.lhs.vars (d.Os.flatten.flatMap Occ.mv)),
   ("one equation", v.M.eqs.all fun q => topOp q.lhs != some f || tEq q.lhs d.st.lhs),
   ("operator", (freeOpB v.M f (fun _ => false) || freeB v.M v.K "__" f && v.M.ops.all fun d => d.name != f || !d.attrs.any Attr.isSpecial) && !(Check.rlHeads v.M).contains f && !v.R.encName f),
   ("size", (d.b :: d.ps).all fun e => decide (szE szK e < szK))]

def fnC (v : Ev) (inputs : List Typ) (x : Id) (f : Name) : Option FnD :=
  (fnParts v x f).bind fun d => if (fnTests v inputs f d).all (·.2) then some d else none

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {v : Ev} {c : Cert}

theorem boC_sound (hel : ∀ x as w t, x ∈ v.A → Enc v.R .elem (.var x as) w t → Maude.Atom v.M STs v.R.nilT (freeB v.M v.K "__" · = true) t)
    (hsem : ∀ x cs, x ∈ v.B → v.R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → SemiOp v.M STs "__" op ∧
      ∀ a ∈ args, ∀ w t, Enc v.R .own a w t → OnlyK v.M STs t) (h : boC v O τ e P = true) :
    BoT v.S v.M v.R v.K v.A O (fun x g τs τ => calC v x g = some (τs, τ)) τ e P := by
  unfold boC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .xt (xtC_sound hel hsem h)
  · split at h
    · split at h
      · rename_i x as g Ps _ _ τs τ' es h1 h2
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
        obtain rfl := Check.mapM_expArg h2
        rw [← tyB_eq h3]
        refine .call h1 h4 h5 fun i a b c => ?_
        have := h6 (τs[i], es[i], Ps[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
        simp only at this
        split at this
        · rename_i τ₁ h7
          rw [← tyB_eq this]; exact accC_sound h7
        · cases this
      · cases h
    · cases h

theorem alNat_enc {R : Rep} : ∀ {n τ}, alNatB R n τ = true → ∀ m, Enc R .own τ (.num (.nat m)) (natLit m) := by
  intro n
  induction n with
  | zero =>
    intro τ h m; unfold alNatB at h; split at h
    · exact .nat m
    · rename_i h'; cases h'
    · cases h
  | succ n ih =>
    intro τ h m; unfold alNatB at h; split at h
    · exact .nat m
    · rename_i x as h'; cases h'
      split at h
      · rename_i t ht
        refine .syn ?_ (ih h m)
        unfold shapeS at ht; split at ht <;> simp_all
      · cases h
    · cases h

theorem alNatB_enc {R : Rep} {τ : Typ} (h : alNatB R 8 τ = true) : ∀ n, Enc R .own τ (.num (.nat n)) (natLit n) := alNat_enc h

theorem toC_sound {R : Rep} {O : List VE} : ∀ {n e P}, toC R O n e P = true → ToT R O e P := by
  intro n
  induction n with
  | zero => intro e P h; cases h
  | succ n ih =>
    intro e P h
    unfold toC at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i τ h1; exact .acc (accC_sound h1) (alNatB_sound h)
      · cases h
    · split at h
      · rw [(tEq_iff _ _).mp h]; exact .lit _
      · obtain ⟨v, h1, m', h2, h3, h4⟩ := ixV_sound h
        simp only [ixE, Exp.sel.injEq, Exp.acc.injEq, Exp.var.injEq, Path.proj.injEq, true_and, and_true] at h3
        simp only [Term.var.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h3; obtain ⟨rfl, rfl⟩ := h4
        exact .ix h1 h2
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h; exact .pow (ih h1) (ih h2)
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
        exacts [.add (ih h1) (ih h2) (.inl rfl), .add (ih h1) (ih h2) (.inr rfl)]
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
        exacts [.mul (ih h1) (ih h2) (.inl rfl), .mul (ih h1) (ih h2) (.inr rfl)]
      · cases h

theorem arC_sound {R : Rep} {O : List VE} (h : arC R O τ e P = true) : ArT R O τ e P := by
  unfold arC at h; rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · split at h
    · rename_i τ₁ h1; exact .inl (tyB_eq h ▸ accC_sound h1)
    · cases h
  · exact .inr ⟨alNat_enc h.1, toC_sound h.2⟩

theorem iaC_sound {R : Rep} {O : List VE} (h : iaC R O e P = true) : AccT R O intT e P := by
  unfold iaC at h; split at h
  · rename_i τ h1; exact tyB_eq h ▸ accC_sound h1
  · cases h
theorem itC_sound {R : Rep} {O : List VE} (h : itC R O e P = true) : ∃ P', P = .app convN [P', tyT .nat, tyT .int] ∧ ToT R O e P' := by
  unfold itC at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    exact ⟨_, by rw [(tEq_iff _ _).mp h1, (tEq_iff _ _).mp h2], toC_sound h3⟩
  · cases h

theorem nuD_sound {cc : Id → Name → Option (List Typ × Typ)} {O : List VE} : ∀ {n i e P}, nuD v cc O n i e P = true → NuT v.R O (fun x g τs τ => cc x g = some (τs, τ)) (if i then .int else .nat) e P := by
  intro n
  induction n with
  | zero => intro i e P h; cases h
  | succ n ih =>
    intro i e P h
    unfold nuD at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · rw [(tEq_iff _ _).mp h]; exact .lit _
      · cases h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · rw [(tEq_iff _ _).mp h]; exact .liti _
      · cases h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨rfl, h⟩ := h; exact .tot (toC_sound h)
    · split at h
      · rename_i τ h1
        cases i with
        | true => simp only [if_true] at h ⊢; exact .acci (tyB_eq h ▸ accC_sound h1)
        | false => simp only [Bool.false_eq_true, if_false] at h ⊢; exact .acc (accC_sound h1) (alNatB_sound h)
      · cases h
    · split at h
      · rename_i x as g Ps
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
        obtain ⟨h0, h⟩ := h
        split at h
        · rename_i _ _ τs τ' es h1 h2
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
          obtain rfl := Check.mapM_expArg h2
          have hA : ∀ i (h₁ : i < τs.length) (h₂ : i < es.length) (h₃ : i < Ps.length), ArT v.R O τs[i] es[i] Ps[i] := fun i a b c =>
            arC_sound (h6 (τs[i], es[i], Ps[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))
          cases i with
          | true => simp only [if_true] at h3 ⊢; exact .calli (tyB_eq h3 ▸ h1) h0 h4 h5 hA
          | false => simp only [Bool.false_eq_true, if_false] at h3 ⊢; exact .call h1 h0 (alNatB_sound h3) h4 h5 hA
        · cases h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩ := h
        rw [(tEq_iff _ _).mp h1, (tEq_iff _ _).mp h2]; exact .n2i (ih h3)
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩ := h
        rw [(tEq_iff _ _).mp h1, (tEq_iff _ _).mp h2]; exact .i2n (ih h3)
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
        exact .sub (ih h1) (ih h2)
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h1⟩ := h
        exact .neg (ih h1)
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h <;> obtain ⟨P', rfl, h3⟩ := itC_sound h2
        exacts [.addT (iaC_sound h1) h3 (.inl rfl), .addT (iaC_sound h1) h3 (.inr rfl)]
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
        exact .pow (ih h1) (ih h2)
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h0⟩, h1⟩, h2⟩ := h
        rw [(tEq_iff _ _).mp h0]; exact .remP (ih h1) (ih h2)
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h0⟩, h3⟩, h4⟩, h1⟩, h2⟩ := h
        rw [(tEq_iff _ _).mp h0, (tEq_iff _ _).mp h3, (tEq_iff _ _).mp h4]; exact .remI (ih h1) (ih h2)
      · cases h

theorem nuC_sound {O : List VE} {n i e P} (h : nuC v O n i e P = true) : NuT v.R O (fun x g τs τ => calC v x g = some (τs, τ)) (if i then .int else .nat) e P := nuD_sound h

theorem bnC_sound (hel : ∀ x as w t, x ∈ v.A → Enc v.R .elem (.var x as) w t → Maude.Atom v.M STs v.R.nilT (freeB v.M v.K "__" · = true) t)
    (hsem : ∀ x cs, x ∈ v.B → v.R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → SemiOp v.M STs "__" op ∧
      ∀ a ∈ args, ∀ w t, Enc v.R .own a w t → OnlyK v.M STs t) (h : bnC v O τ e P = true) :
    BoN v.S v.M v.R v.K v.A O (fun x g τs τ => calC v x g = some (τs, τ)) τ e P := by
  unfold bnC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .bo (boC_sound hel hsem h)
  · simp only [Bool.and_eq_true] at h
    exact .nu h.1.1 (alNat_enc h.1.2) (nuC_sound h.2)

theorem calC_sound (hE : E.Sound v.M) (hf : Check.ModuleFacts v.M) (hR : RepWF v.R) (hMo : ModOk v.M v.R)
    (hh : ∀ g, EqHead v.M g → g ≠ "-_" → v.R.encName g = false) (h : calC v x g = some (τs, τ)) : CalOk fr bi v.S v.M E v.R x g τs τ := by
  unfold calC at h
  split at h
  · rename_i f d h1 h2
    split_ifs at h with h3
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h3
    obtain ⟨⟨⟨⟨⟨rfl, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩ := h3
    obtain ⟨ps, t, ents, hok⟩ := Check.closedEntry_sound h1
    have h8 := hok.hl
    rw [h2] at h8; cases h8
    rw [Bool.or_eq_true] at h9
    have hkr : (∀ d ∈ v.M.ops, d.name = f.1 → isKind d.range = true) ∨ ∀ (vs : List Exp) (ts : List Term), vs.length = (paramTypes ps).length → ts.length = (paramTypes ps).length →
        (∀ i (h₁ : i < (paramTypes ps).length) (h₂ : i < vs.length) (h₃ : i < ts.length), Enc v.R .own (paramTypes ps)[i] vs[i] ts[i]) → ∃ e ∈ ents, vs = e.ps := by
      refine h9.imp (fun h9 d hd hn => by have := List.all_eq_true.mp h9 d hd; simpa [hn] using this) fun h9 vs ts hl₁ hl₂ henc => ?_
      simp only [totC, Bool.and_eq_true, List.all_eq_true] at h9
      obtain ⟨h10, h11⟩ := h9
      split at h10
      · rename_i τ hτ
        simp only [hτ, tyB_eq h10, List.length_singleton] at hl₁ hl₂ henc
        match vs, ts, hl₁, hl₂ with
        | [w], [t], _, _ =>
          have h12 := henc 0 (by simp) (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h12
          cases h12 with | bool b =>
          obtain ⟨cl, hcl, h13⟩ := List.any_eq_true.mp (h11 b (by cases b <;> simp))
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcl
          refine ⟨e, he, ?_⟩
          unfold Ent.clause at h13; split at h13
          · rename_i h14
            simp only [Clause.mk.injEq] at h14
            obtain rfl := beq_iff_eq.mp h13
            exact (map_exp_inj (as := e.ps) (by simpa using h14.2.1)).symm
          · cases h13
      · cases h10
    refine cal_closed hE hf.eqPos hf.eqRooted hR hMo hh hok (fun e he p hp => ?_) (fun τ hτ w t he => ?_) h7 (freeOpB_sound h4 (fun _ _ _ _ => trivial) (fun _ _ h => by cases h))
      hkr
    · have := h5 _ (List.mem_map_of_mem he)
      simp only [Ent.clause, clAt, List.all_eq_true] at this
      exact this _ (List.mem_map_of_mem hp)
    · have := h6 τ hτ
      rw [Bool.or_eq_true] at this
      rcases this with this | this
      · unfold natBool at this; split at this
        · cases he; rfl
        · cases he; rfl
        · cases this
      · obtain ⟨n, rfl, -⟩ := alNatB_sound this _ _ he; rfl
  · cases h

theorem fnC_sound (hel : ∀ x as w t, x ∈ v.A → Enc v.R .elem (.var x as) w t → Maude.Atom v.M STs v.R.nilT (freeB v.M v.K "__" · = true) t)
    (hsem : ∀ x cs, x ∈ v.B → v.R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → SemiOp v.M STs "__" op ∧
      ∀ a ∈ args, ∀ w t, Enc v.R .own a w t → OnlyK v.M STs t) {inputs : List Typ} {x : Id} {f : Name × Name} {d : FnD} (h : fnC v inputs x f.1 = some d) :
    (∀ e ∈ d.b :: d.ps, szE szK e < szK) ∧
    FnOk v.S v.M v.R v.K v.T v.A (fun x g τs τ => calC v x g = some (τs, τ)) inputs ⟨fun P => v.q P = true, (· ∈ v.A), (· ∈ v.B)⟩ x f d.ps₀ d.t₀ d.qv d.ps d.b d.Ps d.st.rhs d.Os (varsOf d.Os.flatten) d.st := by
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
            body := bnC_sound hel hsem k1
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

/-- `DefSame` for parameters whose type depends on an earlier one (`iN(N)`): every value of the type has a representation. -/
def DefSameD (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert) (x : Id) (f : Name × Name) : Prop :=
  ∃ d, lookupFun S x = some d ∧ (∀ p ∈ d.ps, isExpParam p = true) ∧ (∀ y t, .exp y t ∈ d.ps → t ∈ c.inputTypes ∨ ∀ v, ValOf S t v → ∃ u, c.enc t v u) ∧
    ∀ vs ts, vs.length = d.ps.length → EncAll c (paramTypes d.ps) vs ts → ∀ v,
      (ArgsWT S fr bi d.ps vs → (∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v') → MaudeResults M E c d.t (callTerm f ts) v) ∧
      (ArgsCl S fr bi d.ps vs → MaudeResults M E c d.t (callTerm f ts) v → ∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v')

theorem DefSame.d {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {c : Cert} {x : Id} {f : Name × Name} (h : DefSame S M E fr bi c x f) : DefSameD S M E fr bi c x f := by
  obtain ⟨d, h1, h2, h3, h4⟩ := h; exact ⟨d, h1, h2, fun y t h => .inl (h3 y t h), h4⟩

/-- What `check` and the module tests establish. -/
theorem env_ok {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {Ns : List Id}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true) (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) :
    c = Check.cert (FromIL.storeOf F) M R ∧
      EnvOk (FromIL.storeOf F) M E (Check.cert (FromIL.storeOf F) M R) R (mkEv (FromIL.storeOf F) M R).K (mkEv (FromIL.storeOf F) M R).T (mkEv (FromIL.storeOf F) M R).A Ns (mkEv (FromIL.storeOf F) M R).F
        ⟨fun P => (mkEv (FromIL.storeOf F) M R).q P = true, (· ∈ (mkEv (FromIL.storeOf F) M R).A), (· ∈ (mkEv (FromIL.storeOf F) M R).B)⟩ fr ∧
      (∀ {x g τs τ}, calC (mkEv (FromIL.storeOf F) M R) x g = some (τs, τ) → CalOk fr bi (FromIL.storeOf F) M E R x g τs τ) ∧
      ∀ x cs, x ∈ (mkEv (FromIL.storeOf F) M R).B → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → SemiOp M STs "__" op ∧
        ∀ a ∈ args, ∀ w t, Enc R .own a w t → OnlyK M STs t := by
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
        exact Check.inputs_ok hτ
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, -, -⟩ := ev_sound hv
      obtain ⟨hm, hT⟩ := maOkB_sound (R := R) hwf mkEv_kind g2 g1
      simp only [envB, envTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hn
      obtain ⟨n1, n2, n3, n4, n5, n6, n8, n9, n7⟩ := hn
      have hN : Na M E R (freeB M (mkEv (FromIL.storeOf F) M R).K "__" · = true) := ⟨hE, hk, hM, hm.sm, g3, g4, g5⟩
      have hbd : BdM M E R (mkEv (FromIL.storeOf F) M R).K (mkEv (FromIL.storeOf F) M R).T (mkEv (FromIL.storeOf F) M R).A := ⟨hm, ⟨hN, n3⟩, hwf, hT, n4, fun h => hen.canon h⟩
      have henv : EnvOk (FromIL.storeOf F) M E (Check.cert (FromIL.storeOf F) M R) R (mkEv (FromIL.storeOf F) M R).K (mkEv (FromIL.storeOf F) M R).T
          (mkEv (FromIL.storeOf F) M R).A Ns (mkEv (FromIL.storeOf F) M R).F
          ⟨fun P => (mkEv (FromIL.storeOf F) M R).q P = true, (· ∈ (mkEv (FromIL.storeOf F) M R).A), (· ∈ (mkEv (FromIL.storeOf F) M R).B)⟩ fr :=
        { hF := hF
          hE := hE
          hrp := hM.rlPos
          hrr := hM.rlRooted
          hp := hM.eqPos
          hrl := fun g hg => (n5 g (Check.rlHead_mem hg)).1
          hMo := hmo
          hen := hen
          hc := rfl
          bd := hbd
          wm := ⟨hbd, hmo, ⟨hbd.sk, n8⟩, n9, qid_canon hE hM.eqPos hM.eqRooted (Check.table_names henc)⟩
          rd := fun g hg => ⟨by obtain ⟨q, hq, h⟩ := List.any_eq_true.mp (n6 g hg).2; exact .inl ⟨q, hq, by simpa using h⟩, fun h => by
            have h2 : (Check.rlHeads M).contains g = true := by simpa using Check.rlHead_mem h
            exact absurd ((n6 g hg).1.2.symm.trans h2) (by decide)⟩
          rdN := fun g hg => (n6 g hg).1.1
          hU := g6
          hFr := g7
          hQ := rfl
          hQb := rfl
          hQq := fun P h => q_ok mkEv_kind h
          sq := seqEqB_sound n7
          gT := gtSB_sound n1
          gG := goodB_sound n2
          ratN := fun h => (n5 _ (Check.rlHead_mem h)).2 rfl }
      exact ⟨rfl, henv, fun h => calC_sound (v := mkEv (FromIL.storeOf F) M R) hE hM hwf hmo (Check.table_names henc) h, maOkB_sem hm mkEv_kind g2 g1⟩
    · cases hck
  · cases hck

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_fun {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : FnD} {Ns : List Id}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : fnC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) :
    DefSame (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, hcal, hsem⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨hsz, hfn⟩ := fnC_sound (f := f) henv.bd.ma.el hsem hb
  refine ⟨_, hfn.hx, hfn.hexp, hfn.hin, fun vs ts _ henc v => ⟨?_, ?_⟩⟩
  · rintro ⟨ws, hsw, hw⟩; exact (fun_correct henv hcal hfn hsz henc hsw hw v).1
  · rintro ⟨ws, hsw, hw, hcl⟩; exact (fun_correct henv hcal hfn hsz henc hsw hw v).2 hcl

end

end RuleTr
