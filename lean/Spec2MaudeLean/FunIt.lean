import Spec2MaudeLean.FunIh

/-!
# Integer operations: the test (step H7 of `PLAN.md`)

`igIL` finds an equation for every clause; `igC`: the test; `checked_ig`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## A clause and its equation -/

/-- The patterns of a clause and of an equation. -/
def pcL : List Typ → List Param → List Arg → List Term → Option (List Pc)
  | [], [], [], [] => some []
  | τ :: τs, .exp x t :: qs, .exp (.var x') :: as, .var X s :: Ps => if x = x' then (pcL τs qs as Ps).map (.v x t τ X s :: ·) else none
  | τ :: τs, qs, .exp (.inj t m (.tup []) (some (.mk [] []))) :: as, P :: Ps => (pcL τs qs as Ps).map (.c t m τ P :: ·)
  | _, _, _, _ => none

theorem pcL_sound : ∀ {τs qs as Ps l}, pcL τs qs as Ps = some l → qs = qps (l.flatMap Pc.q) ∧ as = (l.map Pc.p).map .exp ∧ l.map Pc.ty = τs := by
  intro τs qs as Ps
  fun_induction pcL τs qs as Ps with
  | case1 => intro l h; cases h; exact ⟨rfl, rfl, rfl⟩
  | case2 τ τs x t qs as X s Ps ih =>
    intro l h
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a, b, c⟩ := ih h1
    exact ⟨by rw [a]; simp [Pc.q, qps], by rw [b]; simp [Pc.p], by simp [Pc.ty, c]⟩
  | case3 => intro l h; cases h
  | case4 τ τs qs t m as P Ps ih =>
    intro l h
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a, b, c⟩ := ih h1
    exact ⟨by simpa [Pc.q] using a, by rw [b]; simp [Pc.p, trueqpr], by simp [Pc.ty, c]⟩
  | case5 => intro l h; cases h

/-- The bound that the type of the result says. -/
def bndE (S : Store) : Typ → Option Exp
  | .var _ [.exp (.var N)] => some (rgB (.var N))
  | .var y [] => (rgTB S 8 (.var y [])).map fun p => nE (2 ^ p.2 - 1)
  | _ => none

def csOf (S : Store) (τs : List Typ) : Clause → Stmt → Option Cs
  | .mk qs as (.mk (.inj t m (.tup [e]) none) []), q => match q.lhs, q.cond with
    | .app _ Ps, [.eq (.app _ Q) _] =>
      match pcL τs qs as Ps, bndE S t, Q.findSome? fun | .app "_<=_" [_, B] => some B | _ => none with
      | some l, some eB, some B => some ⟨l, t, m, e, q.rhs, eB, B, Q⟩
      | _, _, _ => none
    | _, _ => none
  | _, _ => none

theorem csOf_sound {S : Store} {τs : List Typ} {cl : Clause} {q : Stmt} {c : Cs} (h : csOf S τs cl q = some c) : cl = c.cl ∧ c.l.map Pc.ty = τs := by
  unfold csOf at h; split at h
  · split at h
    · split at h
      · rename_i h1 _ _
        cases h
        obtain ⟨a, b, c⟩ := pcL_sound h1
        exact ⟨by rw [a, b]; rfl, c⟩
      · cases h
    · cases h
  · cases h

/-- The definitions that the bodies call: closed ones, and those of two clauses with conditions whose bodies always have values. -/
def calS (v : Ev) (x : Id) (g : Name) : Option (List Typ × Typ) := match calC v x g with
  | some t => some t
  | none => (sgIL v.S x).bind fun d =>
    if (sgTests v [d.τ₀, d.τ₁] g d).all (·.2) && (hz d.b₁).isEmpty && (hz d.b₂).isEmpty && v.M.ops.all fun o => o.name != g || isKind o.range then some ([d.τ₀, d.τ₁], d.τ) else none

def nbC (v : Ev) (O : List VE) (e : Exp) (P : Term) : Bool :=
  nuD v (calS v) O 12 false e P || match e, P with
  | .call x [.exp c], .app g [.app h [P]] => h == "#_" && cmD v (calS v) O c P && boB v.M g && match calS v x g with
    | some ([τ], τ') => tyB τ boolT && tyB τ' natT
    | _ => false
  | _, _ => false

theorem nbC_sound {v : Ev} {O : List VE} (h : nbC v O e P = true) : NbT v.M v.R O (fun x g τs τ => calS v x g = some (τs, τ)) e P := by
  unfold nbC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .num (by simpa using nuD_sound h)
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
      split at h3
      · rename_i h4
        rw [Bool.and_eq_true] at h3
        exact .bool (cmD_sound h1) (by rw [h4, tyB_eq h3.1, tyB_eq h3.2]) h2
      · cases h3
    · cases h

def tEqL : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => tEq a b && tEqL as bs
  | _, _ => false
theorem tEqL_eq : ∀ {as bs}, tEqL as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by simp only [tEqL, Bool.and_eq_true] at h; rw [(tEq_iff _ _).mp h.1, tEqL_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tEqL] at h

/-- The constant without arguments. -/
def cstB (R : Rep) (m : Mixop) (τ : Typ) (P : Term) : Bool :=
  noVars P && match τ with
  | .var x _ => match shapeV R x, P with
    | some cs, .const op s => cs.any fun
      | .ctor m' op' s' [] true => decide (m' = m) && op' == op && s' == s
      | _ => false
    | _, _ => false
  | _ => false

/-- The test of an equation. -/
def csMB (v : Ev) (g : Name) (τ : Typ) (c : Cs) (q : Stmt) : Bool :=
  let O := c.l.flatMap Pc.ve
  !q.attrs.any Check.isOwiseB && tEq q.lhs (.app g (c.l.map Pc.tm)) && tEq q.rhs c.P && (match q.cond with | [.eq l r] => tEq l (.app "_and_" c.Q) && tEq r trueT | _ => false) &&
    (tEqL c.Q [(rcQ c.P c.B).1, (rcQ c.P c.B).2] || tEqL c.Q [(rcQ c.P c.B).2, (rcQ c.P c.B).1]) && nbC v O c.e c.P && nuD v (calS v) O 12 false c.eB c.B && O.all (srtVB v) && decide (O.map (·.X)).Nodup &&
    (c.l.all fun | .c _ m τp P => cstB v.R m τp P | _ => true) && rgEn v.R c.m 8 τ

theorem cstB_sound {R : Rep} {m : Mixop} {τ : Typ} {P : Term} (h : cstB R m τ P = true) : noVars P = true ∧ ∀ t', Enc R .own τ (.inj t' m (.tup []) (some trueqpr)) P := by
  unfold cstB at h; rw [Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨h0, fun t' => ?_⟩
  split at h
  · split at h
    · rename_i cs op s hsv
      obtain ⟨c, hc, h2⟩ := List.any_eq_true.mp h
      split at h2
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h2
        exact .ctor (es := []) (ts := []) t' (shapeV_eq hsv) hc (.inl ⟨rfl, rfl⟩) rfl rfl fun i a => absurd a (by simp)
      · cases h2
    · cases h
  · cases h

theorem csMB_sound {v : Ev} {g : Name} {τ : Typ} {c : Cs} {q : Stmt} (h : csMB v g τ c q = true) : CsM v.M v.R v.T (fun x g τs τ => calS v x g = some (τs, τ)) g τ c q := by
  unfold csMB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨not_owise h1, (tEq_iff _ _).mp h2, (tEq_iff _ _).mp h3, ?_, ?_, nbC_sound h6, by simpa using nuD_sound h7, fun w hw => srtVB_sound (h8 w hw), h9, fun t m τp P hc => cstB_sound (h10 _ hc), rgEn_sound h11⟩
  · split at h4
    · rename_i h; rw [Bool.and_eq_true] at h4; rw [h, (tEq_iff _ _).mp h4.1, (tEq_iff _ _).mp h4.2]
    · cases h4
  · rw [Bool.or_eq_true] at h5; exact h5.imp tEqL_eq tEqL_eq

/-! ## The types -/

/-- `x(n)` is `uN(n)` for every `n`. -/
def rgFB (S : Store) : ℕ → Id → Option Mixop
  | 0, x => (rgDB S x)
  | k + 1, x => match lookupTyp S x with
    | some ⟨[.exp N _], [.mk [.exp N₁ _] [.exp (.var N₂)] (.alias_ (.var z [.exp (.var N₃)]))]⟩ => if N₁ = N ∧ N₂ = N ∧ N₃ = N then rgFB S k z else none
    | _ => rgDB S x

theorem rgDB_rg {S : Store} {x : Id} {m : Mixop} (h : rgDB S x = some m) (n : ℕ) : RgT S m n (.var x [.exp (nE n)]) := by
  obtain ⟨N, i, τ, h1, h2⟩ := rgDB_sound h; exact .base h1 h2

theorem rgFB_sound {S : Store} : ∀ {k x m}, rgFB S k x = some m → ∀ n, RgT S m n (.var x [.exp (nE n)]) := by
  intro k x
  fun_induction rgFB S k x with
  | case1 x => intro m h n; exact rgDB_rg h n
  | case2 k x N _ _ _ _ z _ hx h ih =>
    intro m hm n
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .fam hx (ih hm n)
  | case3 => intro m h; cases h
  | case4 k x _ => intro m h n; exact rgDB_rg h n

def bdEB (N : Id) : Exp → Bool
  | .bin (.num .mod) _ b => exB b (.bin (.num .pow) (nE 2) (.var N))
  | .cvt (.bin (.num .mod) _ b) .int .nat => exB b (.cvt (.bin (.num .pow) (nE 2) (.var N)) .nat .int)
  | _ => false
theorem bdEB_sound {N : Id} {e : Exp} (h : bdEB N e = true) : BdE N e := by
  unfold bdEB at h; split at h
  · rw [exB_eq h]; exact .mod
  · rw [exB_eq h]; exact .imod
  · cases h

/-- A clause without variables whose result is at most `K`. -/
def bdCl (K : ℕ) : Clause → Option Ent
  | .mk [] [.exp a] (.mk (.num (.nat j)) []) => if isAt a = true ∧ j ≤ K then some ⟨[a], nE j, [], .const "" ""⟩ else none
  | _ => none
def bdKB (S : Store) (K : ℕ) : Exp → Bool
  | .call x [.exp (.cmp _ _ _)] => match lookupFun S x with
    | some d => !d.cls.isEmpty && (d.cls.mapM (bdCl K)).isSome
    | none => false
  | _ => false
theorem bdKB_sound {S : Store} {K : ℕ} {e : Exp} (h : bdKB S K e = true) : BdK S e K := by
  unfold bdKB at h; split at h
  · rename_i x o a b
    split at h
    · rename_i d hd
      rw [Bool.and_eq_true] at h
      obtain ⟨ents, h1⟩ := Option.isSome_iff_exists.mp h.2
      obtain ⟨a1, a2⟩ := mapM_idx h1
      have one : ∀ {cl en}, bdCl K cl = some en → cl = en.clause ∧ en.ps.length = 1 ∧ (∀ p ∈ en.ps, isAt p = true) ∧ isData en.r = true ∧ ∀ j, strip en.r = nE j → j ≤ K := by
        intro cl en h
        unfold bdCl at h; split at h
        · split_ifs at h with h2
          cases h
          exact ⟨rfl, rfl, by simpa using h2.1, rfl, fun j hj => by simp only [strip, Exp.num.injEq, Num.nat.injEq] at hj; rw [← hj]; exact h2.2⟩
        · cases h
      have hc : d.cls = ents.map Ent.clause := List.ext_getElem (by simpa using a1) fun i h₁ h₂ => by rw [List.getElem_map]; exact (one (a2 i h₁ (by simpa using h₂))).1
      refine ⟨x, o, a, b, d.ps, d.t, ents, rfl, by rw [← hc]; exact hd, fun h0 => ?_, fun en he => ?_⟩
      · subst h0; rw [hc] at h; simp at h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (one (a2 i (by omega) hi)).2
    · cases h
  · cases h

def rgCB (S : Store) (c : Cs) (N : Id) : Bool := match c.t with
  | .var y [.exp (.var N')] => N' == N && exB c.eB (rgB (.var N)) && (rgFB S 8 y == some c.m) && bdEB N c.e
  | .var y [] => match rgTB S 8 (.var y []) with
    | some (m, k) => decide (m = c.m) && exB c.eB (nE (2 ^ k - 1)) && bdKB S (2 ^ k - 1) c.e
    | none => false
  | _ => false
theorem rgCB_sound {S : Store} {c : Cs} {N : Id} (h : rgCB S c N = true) : RgC S c N := by
  unfold rgCB at h; split at h
  · rename_i y N' ht
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    exact .inl ⟨y, ht, exB_eq h1, rgFB_sound h2, bdEB_sound h3⟩
  · rename_i y ht
    split at h
    · rename_i m k h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .inr ⟨y, k, ht, exB_eq h1, rgTB_sound h0, bdKB_sound h2⟩
    · cases h
  · cases h

theorem tyOk_fam {S : Store} {y : Id} (h : tyOkB S 8 (.var y [.exp (nE 0)]) = true) (n : ℕ) : TyOk S (.var y [.exp (nE n)]) :=
  tyOkB_sound (n := 8) (by unfold tyOkB at h ⊢; exact h)

def dtB (S : Store) (z : Id) (τ : Typ) : Bool := tyOkB S 8 τ || match τ with | .var y [.exp (.var z')] => z' == z && tyOkB S 8 (.var y [.exp (nE 0)]) | _ => false
theorem dtB_sound {S : Store} {z : Id} {τ : Typ} (h : dtB S z τ = true) : DT S z τ := by
  unfold dtB at h; rw [Bool.or_eq_true] at h
  refine h.imp tyOkB_sound fun h => ?_
  split at h
  · rw [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h2⟩ := h; exact ⟨_, rfl, tyOk_fam h2⟩
  · cases h
def dqB (S : Store) (z N : Id) (τp τ : Typ) : Bool := (tyOkB S 8 τp && tyB τ τp) || match τp, τ with
  | .var y [.exp (.var z')], .var y' [.exp (.var N')] => z' == z && y' == y && N' == N && tyOkB S 8 (.var y [.exp (nE 0)])
  | _, _ => false
theorem dqB_sound {S : Store} {z N : Id} {τp τ : Typ} (h : dqB S z N τp τ = true) : Dq S z N τp τ := by
  unfold dqB at h; rw [Bool.or_eq_true, Bool.and_eq_true] at h
  refine h.imp (fun h => ⟨tyOkB_sound h.1, tyB_eq h.2⟩) fun h => ?_
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h2⟩ := h; exact ⟨_, rfl, rfl, tyOk_fam h2⟩
  · cases h

/-- The test of the types of a clause. -/
def csTB (S : Store) (z : Id) (τ₀ : Typ) (c : Cs) : Bool := match c.l with
  | .v N τ τp _ _ :: l' => tyB τ τ₀ && tyB τp τ₀ && (l'.all fun | .v _ τ τp _ _ => dqB S z N τp τ && gt S τp && nmT τp | _ => true) && rgCB S c N
  | _ => false
theorem csTB_sound {S : Store} {z : Id} {τ₀ : Typ} {c : Cs} (h : csTB S z τ₀ c = true) : CsT S z τ₀ c := by
  unfold csTB at h; split at h
  · rename_i N τ τp X s l' hl
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain rfl := tyB_eq h1; obtain rfl := tyB_eq h2
    refine ⟨N, X, s, l', hl, fun x τ τp X s hm => ?_, rgCB_sound h4⟩
    have := h3 _ hm
    simp only [Bool.and_eq_true] at this
    exact ⟨dqB_sound this.1.1, this.1.2, this.2⟩
  · cases h

def csIB (S : Store) (c : Cs) : Bool :=
  decide c.nm.Nodup && !c.qv.isEmpty && flat c.e && insB c.nm c.e && decide (szE szK c.e < szK) && c.l.all fun | .c (.var _ []) _ _ _ => true | .c .. => false | _ => true
theorem csIB_sound {S : Store} {c : Cs} (h : csIB S c = true) : CsI S szK c := by
  simp only [csIB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun t m τp P hc => ?_⟩
  have := h6 _ hc
  split at this
  · rename_i h; cases h; exact ⟨_, rfl⟩
  · cases this
  · rename_i h; exact (h _ _ _ _ rfl).elim

/-! ## The test of a definition -/

def pwB (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (f a) && pwB f l
theorem pwB_sound {f : α → α → Bool} : ∀ {l}, pwB f l = true → l.Pairwise fun a b => f a b = true
  | [], _ => .nil
  | a :: l, h => by simp only [pwB, Bool.and_eq_true, List.all_eq_true] at h; exact .cons h.1 (pwB_sound h.2)

/-- The clauses with their equations. -/
def igIL (v : Ev) (x : Id) (g : Name) : Option (List Cs) := (lookupFun v.S x).bind fun d => d.cls.mapM fun cl =>
  (v.M.eqs.filter fun q => decide (topOp q.lhs = some g)).findSome? fun q => (csOf v.S (paramTypes d.ps) cl q).filter fun c => csMB v g d.t c q

theorem igIL_sound {v : Ev} {x : Id} {g : Name} {cs : List Cs} (h : igIL v x g = some cs) : ∃ d, lookupFun v.S x = some d ∧ d.cls = cs.map Cs.cl ∧
    ∀ c ∈ cs, c.l.map Pc.ty = paramTypes d.ps ∧ ∃ q ∈ v.M.eqs, csMB v g d.t c q = true := by
  obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, a2⟩ := mapM_idx h2
  have one : ∀ i (h₁ : i < d.cls.length) (h₂ : i < cs.length), d.cls[i] = cs[i].cl ∧ cs[i].l.map Pc.ty = paramTypes d.ps ∧ ∃ q ∈ v.M.eqs, csMB v g d.t cs[i] q = true := fun i h₁ h₂ => by
    obtain ⟨q, h3, h4⟩ := List.exists_of_findSome?_eq_some (a2 i h₁ h₂)
    obtain ⟨h5, h6⟩ := Option.filter_eq_some_iff.mp h4
    obtain ⟨h7, h8⟩ := csOf_sound h5
    exact ⟨h7, h8, q, (List.mem_filter.mp h3).1, h6⟩
  refine ⟨d, h1, List.ext_getElem (by simpa using a1) fun i h₁ h₂ => by rw [List.getElem_map]; exact (one i h₁ (by simpa using h₂)).1, fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact (one i (by omega) hi).2

def igPs (v : Ev) (inputs : List Typ) : List Param → Bool
  | .exp z τ₀ :: ps' => ps'.all isExpParam && ((.exp z τ₀ :: ps').all fun | .exp _ t => inputs.any (tyB · t) || Check.typOkB (Check.cover v.R) t | _ => false) &&
      (ps'.all fun | .exp _ t => dtB v.S z t | _ => false) && tyOkB v.S 8 τ₀ && gt v.S τ₀ && nmT τ₀ && alNatB v.R 8 τ₀
  | _ => false
def igTests (v : Ev) (inputs : List Typ) (x : Id) (g : Name) (cs : List Cs) : List (String × Bool) := match lookupFun v.S x with
  | some d =>
    [("params", igPs v inputs d.ps),
     ("clauses", !cs.isEmpty && cs.all (csIB v.S)),
     ("types", match d.ps with | .exp z τ₀ :: _ => cs.all (csTB v.S z τ₀) | _ => false),
     ("different patterns", pwB (fun a b => dfC a.l b.l) cs),
     ("module", nuB v.M v.R && pairB v.M "_and_" && Check.encOkB v.M v.R (Check.cover v.R)),
     ("no other", v.M.eqs.all fun q => decide (topOp q.lhs ≠ some g) || cs.any fun c => csMB v g d.t c q),
     ("operator", freeOpB v.M g (fun _ => false) && Check.posOkB v.M g && !v.R.encName g && !(Check.rlHeads v.M).contains g)]
  | none => [("definition", false)]
def igC (v : Ev) (inputs : List Typ) (x : Id) (g : Name) : Option (List Cs) := (igIL v x g).bind fun cs => if (igTests v inputs x g cs).all (·.2) then some cs else none

theorem igPs_cons {v : Ev} {inputs : List Typ} {ps : List Param} (h : igPs v inputs ps = true) : ∃ z τ₀ ps', ps = .exp z τ₀ :: ps' := by
  unfold igPs at h; split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h

/-- The called definitions are correct. -/
theorem calS_sound {S : Store} {M : Module} {c : Cert} {R : Rep} {Ns : List Id} {Q : TrP} {E : Engine} {fr : Id → Prop} {bi : Builtins} {x : Id} {g : Name} {τs : List Typ} {τ : Typ}
    (hv : EnvOk S M E c R (mkEv S M R).K (mkEv S M R).T (mkEv S M R).A Ns (mkEv S M R).F Q fr) (hC : ∀ {x g τs τ}, calC (mkEv S M R) x g = some (τs, τ) → CalOk fr bi S M E R x g τs τ)
    (h : calS (mkEv S M R) x g = some (τs, τ)) : CalOk fr bi S M E R x g τs τ := by
  unfold calS at h; split at h
  · rename_i t h1; cases h; exact hC h1
  · obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h2 with h3
    cases h2
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h3
    obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
    exact sg_cal hv hC (sgIL_sound h1) (sgTests_sound h4).2.2 h5 h6 fun d hd hn => by have := List.all_eq_true.mp h7 d hd; simpa [hn] using this

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_ig {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {cs : List Cs} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : igC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some cs)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) : DefSameD (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, hcal, -⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨cs', h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  obtain ⟨d, hd, hcl, hcs⟩ := igIL_sound h1
  have hd' : lookupFun (FromIL.storeOf F) x = some d := hd
  simp only [igTests, hd, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_eq_mem, decide_eq_false_iff_not] at h3
  obtain ⟨a, ⟨b1, b2⟩, c, p, ⟨⟨m1, m2⟩, m3⟩, u, ⟨⟨o1, o2⟩, o3⟩, o4⟩ := h3
  obtain ⟨ps, τ, cls⟩ := d
  simp only at hcl; subst hcl
  obtain ⟨z, τ₀, ps', rfl⟩ := igPs_cons a
  · simp only [igPs] at a
    simp only [Bool.and_eq_true, List.all_eq_true] at a
    obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := a
    refine ig_correct henv (fun h => calS_sound henv hcal h) m1 m2 hd' a1 (fun y t ht => ?_) b1 (fun y t ht => dtB_sound (a3 _ ht)) (tyOkB_sound a4) a5 a6 (fun v t he => (alNatB_sound a7 v t he).imp fun _ h => h.1)
      (fun c hc => by simpa [paramTypes] using (hcs c hc).1) (fun c hc => csIB_sound (b2 c hc)) (fun c' hc => csTB_sound (List.all_eq_true.mp c c' hc)) (pwB_sound p)
      (fun c hc => by obtain ⟨q, hq, h⟩ := (hcs c hc).2; exact ⟨q, hq, csMB_sound h⟩) (fun q hq ht => ?_)
      (freeOpB_sound o1 (fun _ _ _ _ => trivial) (fun _ _ h => by cases h)) (Check.posOkB_sound o2) o3 fun h => o4 (Check.rlHead_mem h)
    · have := a2 _ ht
      simp only [Bool.or_eq_true] at this
      refine this.imp (fun h => ?_) fun h v hv => ?_
      · obtain ⟨τ', h4, h5⟩ := List.any_eq_true.mp h; rw [← tyB_eq h5]; exact h4
      · exact enc_total (Check.table_repOk (Check.table_spec hR).2.2.2 m3) hv (Check.typOkB_sound _ h)
    · have := u q hq
      simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
      obtain ⟨c, hc, h⟩ := List.any_eq_true.mp this
      exact ⟨c, hc, csMB_sound h⟩

end RuleTr
