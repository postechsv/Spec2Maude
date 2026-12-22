import Spec2MaudeLean.RuleBi

/-!
# Tests for the rule checker: syntax, types and tables (step 13 of `PLAN.md`)

Equality of IL syntax (`tyEq`, only for the constructors that occur in type declarations), and
Boolean tests for the static conditions of `RuleT`, `Dn`, `CoOk`, `DnM`. The tests are sound; they
may reject too much.
-/

namespace Formal
deriving instance DecidableEq for NumTyp, OpTyp, BoolUnop, BoolBinop, NumUnop, NumBinop, NumCmpop, PolyCmpop, Unop, Binop, Cmpop
end Formal

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Equality of syntax -/

def lsEq (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && lsEq f as bs
  | _, _ => false

theorem lsEq_eq {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) : ∀ {as bs}, lsEq f as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [lsEq, Bool.and_eq_true] at h
    rw [hf _ _ h.1, lsEq_eq hf h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [lsEq] at h

mutual
def tyEq : ℕ → Typ → Typ → Bool
  | n + 1, .op a, .op b => a == b
  | n + 1, .tup a, .tup b => lsEq (fun x y => match x, y with | .mk x t, .mk y u => x == y && tyEq n t u) a b
  | n + 1, .iter t i, .iter u j => tyEq n t u && itEq n i j
  | n + 1, .var x as, .var y bs => x == y && lsEq (argEq n) as bs
  | _, _, _ => false
def itEq : ℕ → Iter → Iter → Bool
  | _, .quest, .quest => true
  | _, .star, .star => true
  | _, .plus, .plus => true
  | n + 1, .sup x a, .sup y b => x == y && exEq n a b
  | _, _, _ => false
def argEq : ℕ → Arg → Arg → Bool
  | n + 1, .exp a, .exp b => exEq n a b
  | n + 1, .typ a, .typ b => tyEq n a b
  | _, _, _ => false
def exEq : ℕ → Exp → Exp → Bool
  | _, .num (.nat a), .num (.nat b) => a == b
  | _, .var x, .var y => x == y
  | _, .bool x, .bool y => x == y
  | n + 1, .un o a, .un p b => o == p && exEq n a b
  | n + 1, .bin o a b, .bin p c d => o == p && exEq n a c && exEq n b d
  | n + 1, .cmp o a b, .cmp p c d => o == p && exEq n a c && exEq n b d
  | n + 1, .tup a, .tup b => lsEq (exEq n) a b
  | n + 1, .list a, .list b => lsEq (exEq n) a b
  | n + 1, .inj t m e none, .inj u k f none => tyEq n t u && m == k && exEq n e f
  | n + 1, .sel e i, .sel f j => i == j && exEq n e f
  | n + 1, .len e, .len f => exEq n e f
  | n + 1, .mem a b, .mem c d => exEq n a c && exEq n b d
  | n + 1, .cat a b, .cat c d => exEq n a c && exEq n b d
  | n + 1, .acc e p, .acc f q => exEq n e f && paEq n p q
  | n + 1, .call x as, .call y bs => x == y && lsEq (argEq n) as bs
  | n + 1, .sub e a b, .sub f c d => exEq n e f && tyEq n a c && tyEq n b d
  | n + 1, .cvt e a b, .cvt f c d => exEq n e f && a == c && b == d
  | n + 1, .iter e i a, .iter f j b => exEq n e f && itEq n i j &&
      lsEq (fun x y => match x, y with | .mk x t e, .mk y u f => x == y && tyEq n t u && exEq n e f) a b
  | _, _, _ => false
def paEq : ℕ → Path → Path → Bool
  | _, .root, .root => true
  | n + 1, .the p, .the q => paEq n p q
  | n + 1, .idx p e, .idx q f => paEq n p q && exEq n e f
  | n + 1, .dot p a, .dot q b => paEq n p q && a == b
  | n + 1, .proj p a, .proj q b => paEq n p q && a == b
  | _, _, _ => false
end

theorem synEq : ∀ n, (∀ a b, tyEq n a b = true → a = b) ∧ (∀ a b, itEq n a b = true → a = b) ∧ (∀ a b, argEq n a b = true → a = b) ∧
    (∀ a b, exEq n a b = true → a = b) ∧ ∀ a b, paEq n a b = true → a = b := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩
    · simp [tyEq] at h
    · unfold itEq at h; split at h <;> simp_all
    · simp [argEq] at h
    · unfold exEq at h; split at h <;> simp_all
    · unfold paEq at h; split at h <;> simp_all
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩
    · unfold tyEq at h
      split at h
      · simp at h; rw [h]
      · rename_i he; cases he; refine congrArg _ (lsEq_eq ?_ h)
        rintro ⟨x, t⟩ ⟨y, u⟩ h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h1 _ _ h.2]
      · rename_i he; cases he; simp only [Bool.and_eq_true] at h; rw [h1 _ _ h.1, h2 _ _ h.2]
      · rename_i he; cases he; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, lsEq_eq h3 h.2]
      · cases h
    · unfold itEq at h
      split at h
      · rfl
      · rfl
      · rfl
      · rename_i he; cases he; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h4 _ _ h.2]
      · cases h
    · unfold argEq at h
      split at h
      · rename_i he; cases he; rw [h4 _ _ h]
      · rename_i he; cases he; rw [h1 _ _ h]
      · cases h
    · unfold exEq at h
      split at h
      case h_1 | h_2 | h_3 => simp at h; rw [h]
      case h_18 =>
        rename_i he; cases he
        simp only [Bool.and_eq_true] at h
        have := lsEq_eq (fun a b h => by
          obtain ⟨x, t, e⟩ := a; obtain ⟨y, u, f⟩ := b
          simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h1 _ _ h.1.2, h4 _ _ h.2]) h.2
        rw [h4 _ _ h.1.1, h2 _ _ h.1.2, this]
      case h_19 => cases h
      case h_7 | h_8 => rename_i he; cases he; rw [lsEq_eq h4 h]
      case h_15 => rename_i he; cases he; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, lsEq_eq h3 h.2]
      all_goals
        rename_i he; cases he
        try simp only [Bool.and_eq_true, beq_iff_eq] at h
        first
        | rw [h4 _ _ h]
        | rw [h.1, h4 _ _ h.2]
        | rw [h4 _ _ h.1, h4 _ _ h.2]
        | rw [h4 _ _ h.1, h5 _ _ h.2]
        | rw [h.1.1, h4 _ _ h.1.2, h4 _ _ h.2]
        | rw [h1 _ _ h.1.1, h.1.2, h4 _ _ h.2]
        | rw [h4 _ _ h.1.1, h1 _ _ h.1.2, h1 _ _ h.2]
        | rw [h4 _ _ h.1.1, h.1.2, h.2]
    · unfold paEq at h
      split at h
      · rfl
      all_goals first | cases h; done | skip
      all_goals
        rename_i he; cases he
        try simp only [Bool.and_eq_true, beq_iff_eq] at h
        first
        | rw [h5 _ _ h]
        | rw [h5 _ _ h.1, h4 _ _ h.2]
        | rw [h5 _ _ h.1, h.2]

def tyB (a b : Typ) : Bool := tyEq 40 a b
def exB (a b : Exp) : Bool := exEq 40 a b
theorem tyB_eq (h : tyB a b = true) : a = b := (synEq 40).1 _ _ h
theorem exB_eq (h : exB a b = true) : a = b := (synEq 40).2.2.2.1 _ _ h

def paramEq : Param → Param → Bool | .exp x t, .exp y u => x == y && tyB t u | _, _ => false
def premEq : Prem → Prem → Bool
  | .if_ a, .if_ b => exB a b
  | .iter (.if_ a) i ps [], .iter (.if_ b) j qs [] =>
    exB a b && itEq 40 i j && lsEq (fun x y => match x, y with | .mk x t e, .mk y u f => x == y && tyB t u && exB e f) ps qs
  | _, _ => false

theorem premEq_eq (h : premEq a b = true) : a = b := by
  unfold premEq at h; split at h
  · rw [exB_eq h]
  · simp only [Bool.and_eq_true] at h
    have := lsEq_eq (fun a b h => by
      obtain ⟨x, t, e⟩ := a; obtain ⟨y, u, f⟩ := b
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, tyB_eq h.1.2, exB_eq h.2]) h.2
    rw [exB_eq h.1.1, (synEq 40).2.1 _ _ h.1.2, this]
  · cases h
def tcEq : TypCase → TypCase → Bool
  | .mk m (.mk t (.mk qs ps)), .mk k (.mk u (.mk rs os)) => m == k && tyB t u && lsEq paramEq qs rs && lsEq premEq ps os

theorem tcEq_eq (h : tcEq a b = true) : a = b := by
  obtain ⟨m, t, qs, ps⟩ := a; obtain ⟨k, u, rs, os⟩ := b
  simp only [tcEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h3 := lsEq_eq (f := paramEq) (fun a b h => by
    cases a <;> cases b <;> simp [paramEq] at h
    rw [h.1, tyB_eq h.2]) h3
  have h4 := lsEq_eq (f := premEq) (fun _ _ => premEq_eq) h4
  rw [h1, tyB_eq h2, h3, h4]

def caseEq : Case → Case → Bool
  | .ctor m o s as t, .ctor m' o' s' as' t' => m == m' && o == o' && s == s' && t == t' && lsEq tyB as as'
  | .transp m t, .transp m' t' | .whole m t, .whole m' t' => m == m' && tyB t t'
  | .natw m, .natw m' => m == m'
  | _, _ => false

theorem caseEq_eq (h : caseEq a b = true) : a = b := by
  unfold caseEq at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [lsEq_eq (fun _ _ => tyB_eq) h]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, tyB_eq h.2]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, tyB_eq h.2]
  · simp at h; rw [h]
  · cases h

def subL (f : α → α → Bool) (as bs : List α) : Bool := as.all fun a => bs.any (f a)
theorem subL_sound {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) (h : subL f as bs = true) : ∀ a ∈ as, a ∈ bs := by
  intro a ha
  obtain ⟨b, hb, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
  exact hf _ _ h ▸ hb

/-! ## Declarations -/

/-- The single definition of a type without parameters. -/
def decl (S : Store) (x : Id) : Option DefTyp :=
  match lookupTyp S x with
  | some ⟨[], [.mk [] [] dt]⟩ => some dt
  | _ => none

theorem decl_eq (h : decl S x = some dt) : lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩ := by
  unfold decl at h; split at h
  · rename_i h'; cases h; exact h'
  · cases h

theorem decl_of (h : lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩) : decl S x = some dt := by simp [decl, h]

def declV (S : Store) (x : Id) : Option (List TypCase) := match decl S x with | some (.variant tcs) => some tcs | _ => none
theorem declV_eq (h : declV S x = some tcs) : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩ := by
  unfold declV at h; split at h
  · rename_i h'; cases h; exact decl_eq h'
  · cases h
theorem declV_of (h : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩) : declV S x = some tcs := by simp [declV, decl_of h]

def shapeV (R : Rep) (x : Id) : Option (List Case) := match R.shape x with | some (.variant cs) => some cs | _ => none
theorem shapeV_eq (h : shapeV R x = some cs) : R.shape x = some (.variant cs) := by
  unfold shapeV at h; split at h
  · rename_i h'; cases h; exact h'
  · cases h
theorem shapeV_of (h : R.shape x = some (.variant cs)) : shapeV R x = some cs := by simp [shapeV, h]

def shapeS (R : Rep) (x : Id) : Option Typ := match R.shape x with | some (.syn t) => some t | _ => none
theorem shapeS_eq (h : shapeS R x = some t) : R.shape x = some (.syn t) := by
  unfold shapeS at h; split at h
  · rename_i h'; cases h; exact h'
  · cases h

def alToB (S : Store) : ℕ → Typ → Typ → Bool
  | 0, a, b => tyB a b
  | n + 1, a, b => tyB a b || match a with
    | .var x [] => match decl S x with | some (.alias_ t) => alToB S n t b | _ => false
    | _ => false

theorem alToB_sound : ∀ {n a b}, alToB S n a b = true → AlTo S a b
  | 0, _, _, h => by rw [alToB] at h; rw [tyB_eq h]; exact .refl
  | n + 1, a, b, h => by
    unfold alToB at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [tyB_eq h]; exact .refl
    · split at h
      · split at h
        · rename_i h'; exact .step (decl_eq h') (alToB_sound h)
        · cases h
      · cases h

/-- The case `m` without payload and conditions. -/
def nulCase (m : Mixop) : TypCase → Bool | .mk k (.mk (.tup []) (.mk [] [])) => k == m | _ => false

theorem nulCase_mem {tcs : List TypCase} (h : tcs.any (nulCase m) = true) : .mk m (.mk (.tup []) trueqpr) ∈ tcs := by
  obtain ⟨tc, h1, h2⟩ := List.any_eq_true.mp h
  unfold nulCase at h2; split at h2
  · simp at h2; subst h2; exact h1
  · cases h2

def tyOkB (S : Store) : ℕ → Typ → Bool
  | _, .op _ => true
  | _, .var x [] => match lookupTyp S x with | some ⟨[], _⟩ => true | _ => false
  | _, .var x [.exp (.num (.nat _))] => match lookupTyp S x with | some ⟨[.exp _ τ], _⟩ => alToB S 8 τ natT | _ => false
  | _, .var x [.exp (.inj (.var y []) m (.tup []) none)] =>
    match lookupTyp S x, declV S y with
    | some ⟨[.exp _ (.var y' [])], _⟩, some tcs => y == y' && tcs.any (nulCase m)
    | _, _ => false
  | n + 1, .iter t .quest | n + 1, .iter t .star => tyOkB S n t
  | _, _ => false

theorem tyOkB_sound : ∀ {n t}, tyOkB S n t = true → TyOk S t := by
  intro n
  induction n with
  | zero =>
    intro t h; unfold tyOkB at h
    split at h
    · exact .op _
    · split at h
      · rename_i h'; exact .nul h'
      · cases h
    · split at h
      · rename_i h'; exact .num _ h' (alToB_sound h)
      · cases h
    · split at h
      · rename_i h1 h2; simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h
        exact .cse h1 (declV_eq h2) (nulCase_mem h)
      · cases h
    all_goals first | cases h; done | (rename_i he; cases he)
  | succ n ih =>
    intro t h; unfold tyOkB at h
    split at h
    · exact .op _
    · split at h
      · rename_i h'; exact .nul h'
      · cases h
    · split at h
      · rename_i h'; exact .num _ h' (alToB_sound h)
      · cases h
    · split at h
      · rename_i h1 h2; simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, h⟩ := h
        exact .cse h1 (declV_eq h2) (nulCase_mem h)
      · cases h
    · rename_i he; cases he; exact .iter (by simp) (ih h)
    · rename_i he; cases he; exact .iter (by simp) (ih h)
    · cases h

/-! ## Coercions -/

def isCtor : Case → Bool | .ctor .. => true | _ => false

def subTyB (S : Store) (R : Rep) (x₁ x₂ : Id) : Bool :=
  match declV S x₁, declV S x₂, shapeV R x₁, shapeV R x₂ with
  | some a, some b, some c, some d => subL tcEq a b && subL caseEq c d && c.all isCtor
  | _, _, _, _ => false

theorem subTyB_sound (h : subTyB S R x₁ x₂ = true) : SubTy S R x₁ x₂ := by
  unfold subTyB at h; split at h
  · rename_i h1 h2 h3 h4
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨⟨_, _, declV_eq h1, declV_eq h2, subL_sound (fun _ _ => tcEq_eq) h.1.1⟩, _, _, shapeV_eq h3, shapeV_eq h4,
      subL_sound (fun _ _ => caseEq_eq) h.1.2, fun c hc => ?_⟩
    have := h.2 c hc
    cases c <;> simp [isCtor] at this ⊢
  · cases h

def isVarOf (x : Id) : Typ → Bool | .var y [] => x == y | _ => false
theorem isVarOf_ne (h : isVarOf x t = false) : t ≠ .var x [] := by rintro rfl; simp [isVarOf] at h

def dnB (S : Store) (R : Rep) (F : List Id) (x₁ x₂ : Id) : Bool :=
  subTyB S R x₁ x₂ && x₁ != x₂ && F.contains x₁ &&
    ([x₁, x₂].all fun x => match declV S x with | some tcs => tcs.all fun tc => !isVarOf x tc.tp.t | none => true) &&
    match declV S x₁, shapeV R x₁ with
    | some tcs, some cs => (tcs.all fun tc => cs.any fun c => c.m == tc.m) && cs.all fun c => tcs.any fun tc => tc.m == c.m
    | _, _ => false

theorem dnB_sound {F : List Id} (h : dnB S R F x₁ x₂ = true) : Dn S R F x₁ x₂ := by
  simp only [dnB, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨subTyB_sound h1, h2, h3, fun x hx tcs hl tc htc => ?_, fun tcs cs hl hs => ?_⟩
  · have := List.all_eq_true.mp h4 x hx
    simp only [declV_of hl] at this
    exact isVarOf_ne (by simpa using List.all_eq_true.mp this tc htc)
  · simp only [declV_of hl, shapeV_of hs, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h5
    exact h5

def frEntry (R : Rep) (F : List Id) (x : Id) : Bool :=
  match R.shape x with
  | some (.syn t) => frB F t
  | some (.variant cs) => cs.all fun
    | .ctor _ _ _ args _ => args.all (frB F)
    | .transp _ t | .whole _ t => frB F t
    | .natw _ => true
  | _ => false

theorem frOkB_sound {F : List Id} (h : F.all (frEntry R F) = true) : FrOk R F := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  unfold frEntry at this
  split at this <;> rename_i h1 <;> simp only [h1]
  · exact this
  · intro c hc
    have := List.all_eq_true.mp this c hc
    cases c <;> simp_all
  · cases this

/-- The largest set of types that `f` keeps. -/
def gfp (f : List Id → Id → Bool) (A : List Id) : ℕ → List Id
  | 0 => A
  | n + 1 => let B := A.filter (f A); if B.length == A.length then A else gfp f B n

def imB (N F : List Id) : ℕ → Typ → Bool
  | n, t => frB F t || match n, t with
    | _, .op _ => true
    | _, .var x [] => N.contains x
    | n + 1, .iter t .star | n + 1, .iter t .quest => imB N F n t
    | n + 1, .tup tbs => tbs.all fun tb => imB N F n tb.t
    | _, _ => false

theorem imB_sound {N F : List Id} : ∀ {n t}, imB N F n t = true → Im S N (fun τ => frB F τ = true) (.t t t)
  | n, t, h => by
    unfold imB at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact .free h
    split at h
    · exact .op
    · exact .var (by simpa using h)
    · exact .iter (.inl rfl) (imB_sound h)
    · exact .iter (.inr rfl) (imB_sound h)
    · exact .tup rfl fun i h₁ h₂ => imB_sound (List.all_eq_true.mp h _ (List.getElem_mem h₁))
    · cases h
  termination_by n => n

def payB (t : Typ) : Case → Bool
  | .ctor _ _ _ args true => match t with | .tup tbs => lsEq tyB args (tbs.map (·.t)) | _ => false
  | .ctor _ _ _ args false => lsEq tyB args [t]
  | .transp _ t' => match t with | .tup [.mk _ u] => tyB t' u | _ => false
  | .whole _ t' => tyB t' t
  | .natw _ => false

theorem payB_sound (h : payB t c = true) : PayOk t c := by
  unfold payB at h
  split at h
  · split at h
    · exact .inl ⟨rfl, _, rfl, lsEq_eq (fun _ _ => tyB_eq) h⟩
    · cases h
  · exact .inr ⟨rfl, lsEq_eq (fun _ _ => tyB_eq) h⟩
  · split at h
    · exact ⟨_, by rw [tyB_eq h]⟩
    · cases h
  · exact tyB_eq h
  · cases h

def coEntry (S : Store) (R : Rep) (F N : List Id) (x : Id) : Bool :=
  match decl S x with
  | some (.alias_ t) => imB N F 6 t && match shapeS R x with | some u => tyB u t | none => false
  | some (.variant tcs) => (tcs.all fun tc => imB N F 6 tc.tp.t) && match shapeV R x with
    | some cs => cs.all fun c => tcs.all fun tc => tc.m != c.m || payB tc.tp.t c
    | none => false
  | some (.struct tfs) => (tfs.all fun tf => imB N F 6 tf.tp.t) && match R.shape x with
    | some (.struct fs) => lsEq (fun a b => a.1 == b.1 && tyB a.2 b.2) fs (tfs.map fun f => (f.a, f.tp.t))
    | _ => false
  | none => false

theorem coB_sound {F N : List Id} (h : N.all (coEntry S R F N) = true) : ImOk S N (fun τ => frB F τ = true) ∧ TabOk S R N := by
  constructor
  · intro x hx
    have := List.all_eq_true.mp h x hx
    unfold coEntry at this
    split at this <;> rename_i h1
    · simp only [Bool.and_eq_true] at this; exact ⟨_, decl_eq h1, .alias_ (imB_sound this.1)⟩
    · simp only [Bool.and_eq_true, List.all_eq_true] at this
      exact ⟨_, decl_eq h1, .variant rfl (fun _ _ _ => rfl) fun i h₁ _ => imB_sound (this.1 _ (List.getElem_mem h₁))⟩
    · simp only [Bool.and_eq_true, List.all_eq_true] at this
      exact ⟨_, decl_eq h1, .struct rfl (fun _ _ _ => rfl) fun i h₁ _ => imB_sound (this.1 _ (List.getElem_mem h₁))⟩
    · cases this
  · intro x hx dt hl
    have := List.all_eq_true.mp h x hx
    unfold coEntry at this
    rw [decl_of hl] at this
    cases dt with
    | alias_ t =>
      simp only [Bool.and_eq_true] at this
      cases h2 : shapeS R x with
      | none => simp [h2] at this
      | some u => simp only [h2] at this; rw [shapeS_eq h2, tyB_eq this.2]
    | variant tcs =>
      simp only [Bool.and_eq_true] at this
      cases h2 : shapeV R x with
      | none => simp [h2] at this
      | some cs =>
        simp only [h2, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at this
        exact ⟨cs, shapeV_eq h2, fun c hc tc htc hm => payB_sound ((this.2 c hc tc htc).resolve_left fun h => h hm)⟩
    | struct tfs =>
      simp only [Bool.and_eq_true] at this
      have h3 := this.2
      split at h3
      · rename_i h2
        show R.shape x = _
        rw [h2, lsEq_eq (fun a b h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h; exact Prod.ext h.1 (tyB_eq h.2)) h3]
      · cases h3

def uniqB (S : Store) : Bool := S.typ.all fun p => match declV S p.1 with | some tcs => decide (tcs.map TypCase.m).Nodup | none => true

theorem uniqB_sound (h : uniqB S = true) : UniqS S := by
  intro x tcs hl
  have := List.all_eq_true.mp h _ (Encode.lookup_mem hl)
  simpa [declV_of hl] using this

/-! ## The sorts of coerced variables -/

/-- The sorts below `D` (and, with `h`, the argument sorts of the concatenations in it). -/
def downC (M : Module) (h : Option Name) : ℕ → List Name → List Name
  | 0, D => D
  | n + 1, D => downC M h n (((M.subsorts.filter fun p => D.contains p.2).map (·.1) ++
      ((M.ops.filter fun d => some d.name == h && D.contains d.range).flatMap (·.domain)) ++ D).eraseDups)

def downB (M : Module) (h : Name) (e : Term) (D D₁ : List Name) : Bool :=
  (M.subsorts.all fun p => (!D.contains p.2 || D.contains p.1) && (!D₁.contains p.2 || D₁.contains p.1)) &&
  (M.ops.all fun d => d.name != h || ((!D.contains d.range || d.domain.all D.contains) && !D₁.contains d.range)) &&
  match e with | .const _ s => !D₁.contains s | _ => true

theorem downB_sound {D D₁ : List Name} (hb : downB M h e D D₁ = true) : DownOk M h e (· ∈ D) (· ∈ D₁) := by
  simp only [downB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, List.contains_eq_mem,
    decide_eq_true_eq, decide_eq_false_iff_not] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine ⟨fun p hp h => (h1 p hp).1.resolve_left (fun h' => h' h), fun p hp h => (h1 p hp).2.resolve_left (fun h' => h' h),
    fun d hd hn h => ((h2 d hd).resolve_left (fun h' => h' hn)).1.resolve_left (fun h' => h' h), fun d hd hn => ((h2 d hd).resolve_left (fun h' => h' hn)).2, ?_⟩
  rintro c s rfl; simpa using h3

def dnmB (M : Module) (R : Rep) (D D₁ : List Name) (x₁ x₂ : Id) : Bool :=
  downB M "__" R.nilT D D₁ && match shapeV R x₁, shapeV R x₂ with
  | some a, some b => b.all fun
    | .ctor m op srt args _ => (if args.isEmpty then !D.contains srt else !M.ops.any fun d => d.name == op && D.contains d.range) || a.any (·.m == m)
    | _ => false
  | _, _ => false

theorem dnmB_sound {D D₁ : List Name} (h : dnmB M R D D₁ x₁ x₂ = true) : DnM M R (· ∈ D) (· ∈ D₁) x₁ x₂ := by
  simp only [dnmB, Bool.and_eq_true] at h
  refine ⟨downB_sound h.1, fun cs₁ cs₂ h1 h2 c hc => ?_⟩
  have h3 := h.2
  simp only [shapeV_of h1, shapeV_of h2] at h3
  have := List.all_eq_true.mp h3 c hc
  cases c with
  | ctor m op srt args tp =>
    refine ⟨m, op, srt, args, tp, rfl, fun hd => ?_⟩
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
    refine this.resolve_left fun h4 => ?_
    rcases hd with ⟨rfl, hd⟩ | ⟨ha, d, hd, hn, hr⟩
    · simp [hd] at h4
    · have : args.isEmpty = false := by simpa using ha
      simp only [this, Bool.false_eq_true, if_false, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and,
        List.contains_eq_mem, decide_eq_true_eq] at h4
      exact h4 d hd hn hr
  | _ => simp at this

end RuleTr
