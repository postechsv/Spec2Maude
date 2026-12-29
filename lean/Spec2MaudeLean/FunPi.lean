import Spec2MaudeLean.FunPh

/-!
# The test for a constructor with a condition as the result (step H7 of `PLAN.md`)

`ccIL` reads the definition and the type of the case; `ccTests`: the test; `checked_cc`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Reading the definition -/

mutual
/-- Replaces variables; only a guess, the tests check the result. -/
def sbE (s : List (Id × Exp)) : Exp → Exp
  | .var x => (s.lookup x).getD (.var x)
  | .bin o a b => .bin o (sbE s a) (sbE s b)
  | .cmp o a b => .cmp o (sbE s a) (sbE s b)
  | .cvt a t t' => .cvt (sbE s a) t t'
  | .sel a i => .sel (sbE s a) i
  | .tup es => .tup (sbL s es)
  | .call f [.exp a] => .call f [.exp (sbE s a)]
  | e => e
def sbL (s : List (Id × Exp)) : List Exp → List Exp
  | [] => []
  | e :: es => sbE s e :: sbL s es
end

/-- The numbers with a value of the first call. -/
def keysE (S : Store) : Exp → Option (List ℕ)
  | .call f _ => (tabB S 4 f).map (·.map (·.1))
  | .bin _ a b | .cmp _ a b => match keysE S a with | some l => some l | none => keysE S b
  | .cvt a _ _ => keysE S a
  | _ => none

/-- The only definition of a type with one parameter. -/
def ty1 (S : Store) (x : Id) : Option (Id × Typ × Typ × List TypCase) := match lookupTyp S x with
  | some ⟨[.exp N τ], [.mk [.exp N₁ τ'] [.exp (.var N₂)] (.variant tcs)]⟩ => if N₁ == N && N₂ == N then some (N, τ, τ', tcs) else none
  | _ => none

theorem ty1_sound {S : Store} {x : Id} (h : ty1 S x = some (N, τ, τ', tcs)) : lookupTyp S x = some ⟨[.exp N τ], [.mk [.exp N τ'] [.exp (.var N)] (.variant tcs)]⟩ := by
  unfold ty1 at h; split at h
  · rename_i h1
    split_ifs at h with h2
    cases h; simp only [Bool.and_eq_true, beq_iff_eq] at h2; rw [h1, h2.1, h2.2]
  · cases h

def isVarN (N : Id) : List Arg → Bool | [.exp (.var x)] => x == N | _ => false
theorem isVarN_eq {as : List Arg} (h : isVarN N as = true) : as = [.exp (.var N)] := by
  unfold isVarN at h; split at h
  · rw [beq_iff_eq.mp h]
  · cases h

def pairs : List Param → List (Id × Typ)
  | .exp x t :: l => (x, t) :: pairs l
  | _ => []
def bpairs : List TypBind → List (Id × Typ) := List.map fun | .mk x t => (x, t)

/-- The case `m`, with a premise that is a condition. -/
def caseC (m : Mixop) : TypCase → Option (List (Id × Typ) × List (Id × Typ) × Exp)
  | .mk m' (.mk (.tup bs) (.mk qs [.if_ c])) => if m' = m ∧ qs.all isExpParam then some (bpairs bs, pairs qs, c) else none
  | _ => none
def caseT (m : Mixop) : TypCase → Option Typ
  | .mk m' (.mk t (.mk [] [])) => if m' = m then some t else none
  | _ => none

/-- The condition for the payload, with the guessed value of the last variable: `c /\ e = z`. -/
def spl (qv : List (Id × Typ)) (c : Exp) : Exp × Option Exp := match qv, c with
  | [(z, _)], .bin (.bool .and) a (.cmp (.poly .eq) e (.var z')) => if z' == z then (a, some e) else (c, none)
  | _, _ => (c, none)

def ccIL (S : Store) (f : Id) : Option (CcI × Option Exp) := match lookupFun S f with
  | some ⟨[.exp p τ], τr, [.mk [.exp N τ'] as (.mk (.inj (.var y as₁) m' (.inj (.var x as₂) m (.tup es) none) none) [])]⟩ =>
    if isVarN N as && isVarN N as₁ && isVarN N as₂ then do
      let (yN, yτ, yτ', ytc) ← ty1 S y
      let (xN, xτ, xτ', xtc) ← ty1 S x
      let y₀ ← ytc.findSome? (caseT m')
      let (bv, qv, c) ← xtc.findSome? (caseC m)
      let c' := sbE ((xN, .var N) :: (bv.map (·.1)).zip es) c
      let (c₁, e₂) := spl qv c'
      let ns ← keysE S c₁
      return (⟨p, τ, N, τ', τr, y, m', x, m, es, yτ, yN, yτ', ytc, y₀, xτ, xN, xτ', xtc, bv, qv, c, c₁, ns⟩, e₂)
    else none
  | _ => none

/-! ## The test -/

/-- A call without a value at the numbers that are not in `ns`. -/
def preB (S : Store) (ns : List ℕ) (N : Id) : Exp → Bool
  | .call f as => isVarN N as && match tabB S 4 f with | some l => l.all fun p => ns.contains p.1 | none => false
  | .bin _ a b | .cmp _ a b => preB S ns N a || preB S ns N b
  | .cvt a _ _ => preB S ns N a
  | _ => false

theorem preB_sound {S : Store} {ns : List ℕ} {N : Id} {n : ℕ} (hn : n ∉ ns) : ∀ {e : Exp}, preB S ns N e = true → PreC S n N e := by
  intro e
  fun_induction preB S ns N e with
  | case1 f as =>
    intro h; rw [Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i l h1
      rw [isVarN_eq h0]
      refine .st ((tab_sound (Fresh := fun _ => True) (Bi := fun _ _ _ => False) h1).2 ?_)
      rw [List.lookup_eq_none_iff]
      intro p hp; have := List.all_eq_true.mp h p hp
      simp only [List.contains_eq_mem, decide_eq_true_eq] at this
      exact bne_iff_ne.mpr fun (h : n = p.1) => hn (by rw [h]; exact this)
    · cases h
  | case2 _ a b ih₁ ih₂ => intro h; rw [Bool.or_eq_true] at h; exact h.elim (fun h => .binl (by first | exact ih₁ h | exact ih₂ h)) fun h => .binr (by first | exact ih₂ h | exact ih₁ h)
  | case3 _ a b ih₁ ih₂ => intro h; rw [Bool.or_eq_true] at h; exact h.elim (fun h => .cmpl (by first | exact ih₁ h | exact ih₂ h)) fun h => .cmpr (by first | exact ih₂ h | exact ih₁ h)
  | case4 a _ _ ih => exact fun h => .cvt (ih h)
  | case5 => intro h; cases h

/-- Every case `m` has a condition that is stuck. -/
def noTyB (S : Store) (ns : List ℕ) (N : Id) (m : Mixop) (tcs : List TypCase) : Bool := tcs.all fun
  | .mk m' (.mk t (.mk qs prs)) => !decide (m' = m) || match t, prs with
    | .tup bs, [.if_ c] => !(bs.map (·.x)).contains N && !(nm qs).contains N && qs.all isExpParam && preB S ns N c
    | _, _ => false

theorem noTyB_sound {S : Store} {ns : List ℕ} {x : Id} (hx : ty1 S x = some (N, τ, τ', tcs)) (h : noTyB S ns N m tcs = true) {n : ℕ} (hn : n ∉ ns) : NoTy S n x m N tcs := by
  refine ⟨⟨_, _, ty1_sound hx⟩, fun tp hm => ?_⟩
  have := List.all_eq_true.mp h _ hm
  obtain ⟨t, qs, prs⟩ := tp
  simp only [decide_true, Bool.not_true, Bool.false_or] at this
  split at this
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true] at this
    exact ⟨_, _, _, rfl, this.1.1.1, this.1.1.2, this.1.2, preB_sound hn this.2⟩
  · cases this

/-- The guessed values. -/
def gsB (S : Store) : List (Id × Typ) → List CV → Bool
  | [], [] => true
  | (_, t) :: qv, .z _ :: w => tyOkB S 8 t && alToB S 8 t intT && gsB S qv w
  | (_, t) :: qv, .n _ :: w => tyOkB S 8 t && alToB S 8 t natT && gsB S qv w
  | _, _ => false

theorem gsB_sound {Fresh : Id → Prop} {Bi : Builtins} {S : Store} : ∀ {qv : List (Id × Typ)} {w : List CV}, gsB S qv w = true → GvOk Fresh Bi S qv w := by
  intro qv w
  have st : ∀ {q : Id × Typ} {v : CV} {qv w}, (TyOk S q.2 ∧ Holds Fresh Bi (.okExp (storeenv S) v.e q.2)) → GvOk Fresh Bi S qv w → GvOk Fresh Bi S (q :: qv) (v :: w) := by
    rintro q v qv w h ⟨hl, h'⟩
    refine ⟨by simp [hl], fun i a b => ?_⟩
    match i with
    | 0 => exact h
    | i + 1 => exact h' i (by simpa using a) (by simpa using b)
  fun_induction gsB S qv w with
  | case1 => exact fun _ => ⟨rfl, fun i h => by simp at h⟩
  | case2 x t qv k w ih =>
    intro h; simp only [Bool.and_eq_true] at h
    exact st ⟨tyOkB_sound h.1.1, .okExp_conv .okExp_INT (.eqTyp (alTo_red (alToB_sound h.1.2)) .reduceTyp_refl)⟩ (ih h.2)
  | case3 x t qv k w ih =>
    intro h; simp only [Bool.and_eq_true] at h
    exact st ⟨tyOkB_sound h.1.1, .okExp_conv .okExp_NAT (.eqTyp (alTo_red (alToB_sound h.1.2)) .reduceTyp_refl)⟩ (ih h.2)
  | case4 => intro h; cases h

def isT : Option CV → Bool | some (.b true) => true | _ => false
theorem isT_eq (h : isT o = true) : o = some (.b true) := by unfold isT at h; split at h <;> first | rfl | cases h

/-- The guess at `n`. -/
def gW (S : Store) (N : Id) (n : ℕ) : Option Exp → List CV
  | none => []
  | some e => (evC (tabT S n) n (look [N] [.n n]) e).toList

/-- The value at `n`. -/
def yesB (S : Store) (d : CcI) (e₂ : Option Exp) (n : ℕ) : Bool := match evL (tabT S n) n (look [d.N] [.n n]) d.es with
  | some l => d.bv.length == l.length && gsB S d.qv (gW S d.N n e₂) && isT (evC (tabT S n) n (look d.ks (.n n :: (l ++ gW S d.N n e₂))) d.c) &&
      isT (evC (tabT S n) n (look [d.N] [.n n]) d.c₁)
  | none => false


theorem qps_pairs : ∀ {qs : List Param}, qs.all isExpParam = true → qps (pairs qs) = qs
  | [], _ => rfl
  | .exp x t :: qs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := qps_pairs h.2
    simp only [qps, pairs, List.map_cons] at this ⊢; rw [this]
  | .typ _ :: _, h | .fun_ .. :: _, h | .gram .. :: _, h => by simp [isExpParam] at h

theorem bsOf_bpairs : ∀ {bs : List TypBind}, bsOf (bpairs bs) = bs
  | [] => rfl
  | .mk x t :: bs => by
    have := bsOf_bpairs (bs := bs)
    simp only [bsOf, bpairs, List.map_cons] at this ⊢; rw [this]

theorem caseC_eq {tc : TypCase} (h : caseC m tc = some (bv, qv, c)) : tc = .mk m (.mk (.tup (bsOf bv)) (.mk (qps qv) [.if_ c])) := by
  unfold caseC at h; split at h
  · split_ifs at h with h1
    cases h; rw [bsOf_bpairs, qps_pairs h1.2, h1.1]
  · cases h

theorem caseT_eq {tc : TypCase} (h : caseT m tc = some t) : tc = .mk m (.mk t (.mk [] [])) := by
  unfold caseT at h; split at h
  · split_ifs at h with h1; cases h; rw [h1]
  · cases h

theorem ccIL_sound {S : Store} {f : Id} {d : CcI} {e₂ : Option Exp} (h : ccIL S f = some (d, e₂)) :
    lookupFun S f = some d.fn ∧ ty1 S d.y = some (d.yN, d.yτ, d.yτ', d.ytc) ∧ .mk d.m' (.mk d.y₀ (.mk [] [])) ∈ d.ytc ∧
    ty1 S d.x = some (d.xN, d.xτ, d.xτ', d.xtc) ∧ .mk d.m (.mk (.tup (bsOf d.bv)) (.mk (qps d.qv) [.if_ d.c])) ∈ d.xtc := by
  unfold ccIL at h; split at h
  · rename_i h1
    split_ifs at h with h2
    simp only [Bool.and_eq_true] at h2
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨yN, yτ, yτ', ytc, k1, xN, xτ, xτ', xtc, k2, y₀, k3, bv, qv, c, k4, ns, k5, k6, k7⟩ := h
    obtain ⟨t1, g1, g2⟩ := List.exists_of_findSome?_eq_some k3
    obtain ⟨t2, g3, g4⟩ := List.exists_of_findSome?_eq_some k4
    rw [caseT_eq g2] at g1; rw [caseC_eq g4] at g3
    subst k6
    refine ⟨?_, k1, g1, k2, g3⟩
    rw [h1, isVarN_eq h2.1.1, isVarN_eq h2.1.2, isVarN_eq h2.2]; rfl
  · cases h

/-- The test of the IL side. -/
def ccSB (S : Store) (d : CcI) (e₂ : Option Exp) : List (String × Bool) :=
  [("sizes", decide (szTcs szK d.ytc < szK) && decide (szTcs szK d.xtc < szK)),
   ("types", d.bv.all fun q => tyOkB S 8 q.2),
   ("names", decide d.ks.Nodup),
   ("values", d.ns.all (yesB S d e₂)),
   ("no value", noTyB S d.ns d.xN d.m d.xtc && (cj d.c₁).all fun p => preB S d.ns d.N p && decide (szE szK p < szK) && insB [d.N] p),
   ("result", flat d.body && d.es.all (insB [d.N]))]

theorem ccSB_sound {fr : Id → Prop} {bi : Builtins} {S : Store} {f : Id} {d : CcI} {e₂ : Option Exp} (h1 : ccIL S f = some (d, e₂)) (h : (ccSB S d e₂).all (·.2) = true) : CcOk fr bi S f d := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ccIL_sound h1
  simp only [ccSB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨b1, b2⟩, b3, b4, b5, ⟨b6, b7⟩, b8, b9⟩ := h
  refine ⟨a1, ty1_sound a2, a3, b1, ty1_sound a4, a5, b2, fun q hq => tyOkB_sound (b3 q hq), b4, fun n hn => ?_, fun n hn => ⟨noTyB_sound a4 b6 hn, fun p hp => preB_sound hn (b7 p hp).1.1⟩,
    fun p hp => ⟨(b7 p hp).1.2, (b7 p hp).2⟩, b8, b9⟩
  have := b5 n hn
  unfold yesB at this; split at this
  · rename_i l hl
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨l, _, hl, this.1.1.1, gsB_sound this.1.1.2, isT_eq this.1.2, isT_eq this.2⟩
  · cases this

/-! ## The equation -/

abbrev nuA (v : Ev) := nuD v (calA v)
abbrev cmA (v : Ev) := cmD v (calA v)

/-- A conjunction. -/
def cjC (v : Ev) (O : List VE) (c : Exp) (P : Term) : Bool :=
  cmA v O c P || match c, P with
  | .bin (.bool .and) a b, .app "_and_" [P, Q] => (cjC v O a P && cjC v O b Q) || (cjC v O a Q && cjC v O b P)
  | _, _ => false

theorem cjC_sound {v : Ev} {O : List VE} (c : Exp) {P : Term} (h : cjC v O c P = true) : CjT v.R O (fun x g τs τ => calA v x g = some (τs, τ)) c P := by
  unfold cjC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .cm (cmD_sound h)
  · split at h
    · rename_i a b P Q
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact .and (cjC_sound a h.1) (cjC_sound b h.2)
      · exact .and' (cjC_sound a h.1) (cjC_sound b h.2)
    · cases h
termination_by sizeOf c

/-- A type of integers. -/
def alIntB (R : Rep) : ℕ → Typ → Bool
  | _, .op (.num .int) => true
  | n + 1, .var x _ => match shapeS R x with | some t => alIntB R n t | none => false
  | _, _ => false

theorem alInt_enc {R : Rep} : ∀ {n τ}, alIntB R n τ = true → ∀ z, Enc R .own τ (.num (.int z)) (intLit z) := by
  intro n
  induction n with
  | zero =>
    intro τ h m; unfold alIntB at h; split at h
    · exact .int m
    · rename_i h'; cases h'
    · cases h
  | succ n ih =>
    intro τ h m; unfold alIntB at h; split at h
    · exact .int m
    · rename_i x as h'; cases h'
      split at h
      · rename_i t ht
        refine .syn ?_ (ih h m)
        unfold shapeS at ht; split at ht <;> simp_all
      · cases h
    · cases h

def pyC (v : Ev) (O : List VE) (t : Typ) (e : Exp) (P : Term) : Bool := (nuA v O 12 true e P && alIntB v.R 8 t) || (nuA v O 12 false e P && alNatB v.R 8 t)

theorem pyC_sound {v : Ev} {O : List VE} (h : pyC v O t e P = true) : PyOk v.R O (fun x g τs τ => calA v x g = some (τs, τ)) t e P := by
  simp only [pyC, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨.int, by simpa using nuD_sound h.1, fun z _ => alInt_enc h.2 z⟩
  · refine ⟨.nat, by simpa using nuD_sound h.1, fun z hz => ?_⟩
    have h8 : intLit z = natLit z.toNat := by obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hz rfl); rfl
    rw [h8]; exact alNat_enc h.2 z.toNat

def pysC (v : Ev) (O : List VE) : List Typ → List Exp → List Term → Bool
  | [], [], [] => true
  | t :: ts, e :: es, P :: Ps => pyC v O t e P && pysC v O ts es Ps
  | _, _, _ => false

theorem pysC_sound {v : Ev} {O : List VE} : ∀ {ts es Ps}, pysC v O ts es Ps = true → ts.length = es.length ∧ Ps.length = es.length ∧
    ∀ i (h₁ : i < ts.length) (h₂ : i < es.length) (h₃ : i < Ps.length), PyOk v.R O (fun x g τs τ => calA v x g = some (τs, τ)) ts[i] es[i] Ps[i]
  | [], [], [], _ => ⟨rfl, rfl, fun i h => by simp at h⟩
  | t :: ts, e :: es, P :: Ps, h => by
    simp only [pysC, Bool.and_eq_true] at h
    obtain ⟨a, b, c⟩ := pysC_sound h.2
    refine ⟨by simp [a], by simp [b], fun i h₁ h₂ h₃ => ?_⟩
    match i with
    | 0 => exact pyC_sound h.1
    | i + 1 => exact c i (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [pysC] at h

/-- The parts of the equation. -/
def ccParts (g : Name) (q : Stmt) : Option CcE := match q.lhs, q.rhs, q.cond with
  | .app g' [.var X s], .app o' [.app o (P₁ :: Ps)], .eq Pc t :: cs =>
    if g' == g && tEq t trueT && !q.attrs.any Check.isOwiseB then match cs with
      | [] => some ⟨X, s, Pc, none, o', o, P₁ :: Ps⟩
      | [.match_ (.var Y "Int") P] => some ⟨X, s, Pc, some (Y, P), o', o, P₁ :: Ps⟩
      | _ => none
    else none
  | _, _, _ => none

theorem ccParts_sound {g : Name} {q : Stmt} {e : CcE} (h : ccParts g q = some e) : ¬ IsOwise q ∧ q.lhs = .app g [.var e.X e.s] ∧ q.rhs = .app e.o' [.app e.o e.Ps] ∧ q.cond = e.cd ∧ e.Ps ≠ [] := by
  unfold ccParts at h; split at h
  · rename_i h1 h2 h3
    split_ifs at h with h4
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h4
    obtain ⟨⟨rfl, h5⟩, h6⟩ := h4
    rw [(tEq_iff _ _).mp h5] at h3
    split at h
    · cases h; exact ⟨not_owise h6, h1, h2, h3, by simp⟩
    · cases h; exact ⟨not_owise h6, h1, h2, h3, by simp⟩
    · cases h
  · cases h

def shV (R : Rep) (x : Id) : List Case := match R.shape x with | some (.variant cs) => cs | _ => []
theorem shV_eq {R : Rep} {x : Id} {c : Case} (h : c ∈ shV R x) : ∃ cs, R.shape x = some (.variant cs) ∧ c ∈ cs := by
  unfold shV at h; split at h
  · rename_i cs h1; exact ⟨cs, h1, h⟩
  · cases h

/-- The two constructors. -/
def enC (v : Ev) (O : List VE) (d : CcI) (e : CcE) : Bool :=
  (match d.τr with | .var y _ => y == d.y | _ => false) &&
  ((shV v.R d.y).any fun | .ctor m o _ [.var x _] false => decide (m = d.m') && o == e.o' && x == d.x | _ => false) &&
  (shV v.R d.x).any fun | .ctor m o _ args true => decide (m = d.m) && o == e.o && pysC v O args d.es e.Ps | _ => false

def ccO (d : CcI) (e : CcE) : List VE := [⟨d.N, d.τ, e.X, e.s, .own⟩]
def isZ : Option CV → Bool | some (.z _) => true | _ => false
def mtC (v : Ev) (d : CcI) (e : CcE) : Option (Name × Term) → Option Exp → Bool
  | none, _ => true
  | some (Y, P), some e₂ => Y != e.X && nuA v (ccO d e) 12 true e₂ P && d.ns.all fun n => isZ (evC (tabT v.S n) n (look [d.N] [.n n]) e₂)
  | _, _ => false
def ccEq (v : Ev) (g : Name) (d : CcI) (e₂ : Option Exp) (q : Stmt) : Bool := match ccParts g q with
  | some e => cjC v (ccO d e) d.c₁ e.Pc && (ccO d e).all (srtVB v) && enC v (ccO d e) d e && mtC v d e e.mt e₂
  | none => false

theorem isZ_eq {o : Option CV} (h : isZ o = true) : ∃ z, o = some (.z z) := by
  unfold isZ at h; split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem ccEq_sound {v : Ev} {g : Name} {d : CcI} {e₂ : Option Exp} {q : Stmt} (h : ccEq v g d e₂ q = true) :
    ∃ e, CcM v.S v.M v.R v.T (fun x g τs τ => calA v x g = some (τs, τ)) g d q e := by
  unfold ccEq at h; split at h
  · rename_i e he
    obtain ⟨a1, a2, a3, a4, a5⟩ := ccParts_sound he
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨e, a1, a2, a3, a4, cjC_sound _ h1, fun Y P hm => ?_, srtVB_sound (by simpa [ccO] using h2), ?_⟩
    · rw [hm] at h4
      unfold mtC at h4; split at h4
      · rename_i h5; cases h5
      · rename_i h5; cases h5
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h4
        exact ⟨h4.1.1, _, nuD_sound h4.1.2, fun n hn => isZ_eq (h4.2 n hn)⟩
      · cases h4
    · simp only [enC, Bool.and_eq_true] at h3
      obtain ⟨⟨h3, h5⟩, h6⟩ := h3
      obtain ⟨c, hc, h5⟩ := List.any_eq_true.mp h5
      obtain ⟨c', hc', h6⟩ := List.any_eq_true.mp h6
      obtain ⟨cs, k1, k2⟩ := shV_eq hc
      obtain ⟨cs', k3, k4⟩ := shV_eq hc'
      split at h3
      · rename_i y as hy
        split at h5
        · split at h6
          · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3 h5 h6
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
            obtain ⟨⟨rfl, rfl⟩, h6⟩ := h6
            obtain ⟨b1, b2, b3⟩ := pysC_sound h6
            exact ⟨as, cs, _, _, cs', _, _, by rw [hy, h3], k1, k2, k3, k4, a5, b1, b2, b3⟩
          · cases h6
        · cases h5
      · cases h3
  · cases h

def ccTests (v : Ev) (inputs : List Typ) (g : Name) (d : CcI) (e₂ : Option Exp) : List (String × Bool) :=
  ccSB v.S d e₂ ++
  [("parameter", sgTests.inB v inputs d.τ && alNatB v.R 8 d.τ),
   ("module", nuB v.M v.R && pairB v.M "_and_" && pairD v.M "_and_" && Check.encOkB v.M v.R (Check.cover v.R)),
   ("equation", v.M.eqs.any (ccEq v g d e₂)),
   ("no other", decide ((v.M.eqs.filter fun q => decide (topOp q.lhs = some g)).length ≤ 1)),
   ("operator", (freeOpB v.M g (fun _ => false) || freeB v.M v.K "__" g && v.M.ops.all fun d => d.name != g || !d.attrs.any Attr.isSpecial) && Check.posOkB v.M g && !v.R.encName g && !(Check.rlHeads v.M).contains g)]
def ccC (v : Ev) (inputs : List Typ) (x : Id) (g : Name) : Option (CcI × Option Exp) := (ccIL v.S x).bind fun d => if (ccTests v inputs g d.1 d.2).all (·.2) then some d else none

theorem one_eq {α : Type} {l : List α} {a b : α} (h : l.length ≤ 1) (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => cases ha
  | [c], _ => rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  | _ :: _ :: _, h => simp at h

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_cc {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : CcI × Option Exp} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : ccC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) : DefSameD (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, hcal, -⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨⟨d', e₂⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  simp only [ccTests, List.all_append, Bool.and_eq_true] at h3
  obtain ⟨h4, h5⟩ := h3
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.contains_eq_mem, decide_eq_false_iff_not] at h5
  obtain ⟨⟨a1, a2⟩, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, c1, c2, ⟨⟨o1, o2⟩, o3⟩, o4⟩ := h5
  obtain ⟨q, hq, h6⟩ := List.any_eq_true.mp c1
  replace o1 : FreeOp M f.1 (fun _ => True) ∨ (freeB M (mkEv (FromIL.storeOf F) M R).K "__" f.1 = true ∧ ∀ d ∈ M.ops, d.name = f.1 → ¬ IsSpecial d) := by
    rw [Bool.or_eq_true, Bool.and_eq_true] at o1
    exact o1.imp (fun n1 => freeOpB_sound n1 (fun _ _ _ _ => trivial) (fun _ _ h => by cases h)) fun ⟨h1, h2⟩ => ⟨h1, fun d hd hn => by
      have := List.all_eq_true.mp h2 d hd; simp only [hn, bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at this; exact notSpecial this⟩
  obtain ⟨e, h7⟩ := ccEq_sound h6
  refine cc_correct henv (fun h => calA_sound henv.bd.sk.hN.natS hcal h) ⟨b1, b2, b3, o1, Check.posOkB_sound o2, o3, fun h => o4 (Check.rlHead_mem h)⟩
    (ccSB_sound h1 h4) hq h7 (fun q' hq' ht => ?_) (alNatB_sound a2) ?_
  · exact one_eq c2 (List.mem_filter.mpr ⟨hq', decide_eq_true ht⟩) (List.mem_filter.mpr ⟨hq, decide_eq_true (by rw [h7.hl]; rfl)⟩)
  · simp only [sgTests.inB, Bool.or_eq_true] at a1
    refine a1.imp (fun h => ?_) fun h v hv => ?_
    · obtain ⟨τ', h4, h5⟩ := List.any_eq_true.mp h; rw [← tyB_eq h5]; exact h4
    · exact enc_total (Check.table_repOk (Check.table_spec hR).2.2.2 b4) hv (Check.typOkB_sound _ h)

end RuleTr
