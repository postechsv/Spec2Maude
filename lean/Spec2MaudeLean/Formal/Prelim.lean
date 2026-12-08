import Spec2MaudeLean.Formal.Syntax
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Auxiliary definitions, store/environment, primitives

`upstream/il-semantics/0-aux.spectec`, `2-env.spectec`, `3-primitives.spectec`.
Partial upstream functions (`hint(partial)`, or no matching clause) return `Option`.
Deviations from the upstream text are marked `-- DEV` and listed in `../../MAP.md` §9.
-/

namespace Formal

/-! ## Premise helpers (iterated premises `(...)*`) -/

/-- Upstream `(P x)*` over one list. -/
def AllL (R : α → Prop) (l : List α) : Prop := ∀ x ∈ l, R x

/-- Upstream `(P x y)*` over two lists of the same length (the length equality is a
separate premise where needed). -/
def All2 (R : α → β → Prop) (l₁ : List α) (l₂ : List β) : Prop :=
  ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]

/-- Upstream `(P x y z)*` over three lists of the same length. -/
def All3 (R : α → β → γ → Prop) (l₁ : List α) (l₂ : List β) (l₃ : List γ) : Prop :=
  ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length) (h₃ : i < l₃.length), R l₁[i] l₂[i] l₃[i]

/-! ## 0-aux -/

/-- `$disjoint_`. -/
def disjoint : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ disjoint xs

/-- `$concat_`. -/
def concat (xss : List (List α)) : List α := xss.flatten

/-- `$transpose_(X, x**)` for `n`-element rows: element `i` of the result lists element `i`
of every row. Upstream's first clause `eps^n` does not say how many columns an empty
row list has; the rules that use it fix that number (`^n`), so it is an argument here. -/
def transposeN (n : ℕ) (xss : List (List α)) : Option (List (List α)) :=
  if xss.all (·.length == n) then
    some ((List.range n).map fun i => xss.filterMap (·[i]?))
  else none

/-- `$transpose_(X, x?*)` for options (`ITER-QUEST`): all `none` → `none`,
all `some` → the list; mixed → undefined. -/
def transposeOpt (xs : List (Option α)) : Option (Option (List α)) :=
  if xs.all (·.isNone) then some none
  else if xs.all (·.isSome) then some (some (xs.filterMap id))
  else none

/-! ## 2-env -/

structure TypDef where
  ps : List Param
  insts : List Inst

structure FunDef where
  ps : List Param
  t : Typ
  cls : List Clause

structure RelDef where
  ps : List Param
  t : Typ
  ruls : List Rul

structure GramDef where
  ps : List Param
  t : Typ
  prods : List Prod

/-- `S = {TYP (id, typdef)*, FUN (id, fundef)*, REL (id, reldef)*, GRAM (id, gramdef)*}`. -/
structure Store where
  typ : List (Id × TypDef) := []
  fun_ : List (Id × FunDef) := []
  rel : List (Id × RelDef) := []
  gram : List (Id × GramDef) := []

instance : Append Store := ⟨fun a b => ⟨a.typ ++ b.typ, a.fun_ ++ b.fun_, a.rel ++ b.rel, a.gram ++ b.gram⟩⟩

/-- `E = {S, EXP (id, typ)*}`. -/
structure Env where
  store : Store := {}
  exp : List (Id × Typ) := []

instance : Append Env := ⟨fun a b => ⟨a.store ++ b.store, a.exp ++ b.exp⟩⟩

def composeenvs (Es : List Env) : Env := Es.foldr (· ++ ·) {}

def storeenv (S : Store) : Env := { store := S }

def tupenv : Typ → Env
  | .tup tbs => { exp := tbs.map fun | .mk x t => (x, t) }
  | _ => {}

def paramenv1 : Param → Env
  | .exp x t => { exp := [(x, t)] }
  | .typ x => { store := { typ := [(x, ⟨[], []⟩)] } }
  | .fun_ x ps t => { store := { fun_ := [(x, ⟨ps, t, []⟩)] } }
  | .gram x ps t => { store := { gram := [(x, ⟨ps, t, []⟩)] } }

/-- `$paramenv(param*)`: the composition of the single-parameter environments. -/
def paramenv (ps : List Param) : Env := composeenvs (ps.map paramenv1)

/-- `$lookup_`: the last binding of `x` (upstream matches from the end). -/
def lookup (l : List (Id × Y)) (x : Id) : Option Y :=
  (l.reverse.find? (·.1 == x)).map (·.2)

def lookupTyp (S : Store) (x : Id) := lookup S.typ x
def lookupFun (S : Store) (x : Id) := lookup S.fun_ x
def lookupRel (S : Store) (x : Id) := lookup S.rel x
def lookupGram (S : Store) (x : Id) := lookup S.gram x
def lookupExp (E : Env) (x : Id) := lookup E.exp x

/-! ## 3-primitives -/

def boolun : BoolUnop → Bool → Bool
  | .not, b => !b

def boolbin : BoolBinop → Bool → Bool → Bool
  | .and, b₁, b₂ => b₁ && b₂
  | .or, b₁, b₂ => b₁ || b₂
  | .impl, b₁, b₂ => !b₁ || b₂
  | .equiv, b₁, b₂ => b₁ == b₂

def isneg : Num → Prop
  | .nat _ => False
  | .int i => i < 0
  | .rat q => q < 0
  | .real r => r < 0

/-! `$numcvt` (partial). Upstream defines the conversions to `NAT` and `INT` from `RAT`
and `REAL` through intermediate conversions; the four target types are split into four
functions so that each refers only to earlier ones. -/

open Classical in
noncomputable def numcvtRat : Num → Option Num
  | .nat n => some (.rat n)
  | .int i => some (.rat i)
  | .rat q => some (.rat q)
  | .real r => if h : ∃ q : ℚ, (q : ℝ) = r then some (.rat h.choose) else none

noncomputable def numcvtInt : Num → Option Num
  | .nat n => some (.int n)
  | .int i => some (.int i)
  | .rat q => if q.den = 1 then some (.int q.num) else none
  | .real r => numcvtRat (.real r) >>= fun
    | .rat q => if q.den = 1 then some (.int q.num) else none
    | _ => none

noncomputable def numcvtNat : Num → Option Num
  | .nat n => some (.nat n)
  | .int i => if 0 ≤ i then some (.nat i.toNat) else none
  | .rat q => numcvtInt (.rat q) >>= fun
    | .int i => if 0 ≤ i then some (.nat i.toNat) else none
    | _ => none
  | .real r => numcvtRat (.real r) >>= fun
    | .rat q => numcvtInt (.rat q) >>= fun
      | .int i => if 0 ≤ i then some (.nat i.toNat) else none
      | _ => none
    | _ => none

def numcvtReal : Num → Option Num
  | .nat n => some (.real n)
  | .int i => some (.real i)
  | .rat q => some (.real q)
  | .real r => some (.real r)

noncomputable def numcvt : NumTyp → Num → Option Num
  | .nat => numcvtNat
  | .int => numcvtInt
  | .rat => numcvtRat
  | .real => numcvtReal

/-- `$numun` (partial). -/
noncomputable def numun : NumUnop → Num → Option Num
  | .plus, n => some n
  | .minus, .nat n => some (.int (-(n : ℤ)))
  | .minus, .int i => some (.int (-i))
  | .minus, .rat q => some (.rat (-q))
  | .minus, .real r => some (.real (-r))

open Classical in
/-- `$numbin` (partial; mixed number kinds are undefined). -/
noncomputable def numbin : NumBinop → Num → Num → Option Num
  | .add, .nat a, .nat b => some (.nat (a + b))
  | .add, .int a, .int b => some (.int (a + b))
  | .add, .rat a, .rat b => some (.rat (a + b))
  | .add, .real a, .real b => some (.real (a + b))
  | .sub, .nat a, .nat b => if a ≥ b then some (.nat (a - b)) else none
  | .sub, .int a, .int b => some (.int (a - b))
  | .sub, .rat a, .rat b => some (.rat (a - b))
  | .sub, .real a, .real b => some (.real (a - b))
  | .mul, .nat a, .nat b => some (.nat (a * b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .mul, .rat a, .rat b => some (.rat (a * b))
  | .mul, .real a, .real b => some (.real (a * b))
  | .div, .nat a, .nat b => if b ≠ 0 ∧ a % b = 0 then some (.nat (a / b)) else none
  -- DEV D1: upstream writes `INT $nat$(i_1 / i_2)`; `$nat$` of a negative quotient is
  -- undefined. The quotient is exact here, so it is the integer `i_1 / i_2`.
  | .div, .int a, .int b => if b ≠ 0 ∧ b ∣ a then some (.int (a / b)) else none
  | .div, .rat a, .rat b => if b ≠ 0 then some (.rat (a / b)) else none
  | .div, .real a, .real b => if b ≠ 0 then some (.real (a / b)) else none
  -- DEV D2: upstream writes `$(n_1 / n_2)` for MOD; `\` (remainder) is meant.
  -- Integer remainder truncates toward zero as SpecTec's `Z.rem` (`xl/num.ml:161`).
  | .mod, .nat a, .nat b => if b ≠ 0 then some (.nat (a % b)) else none
  | .mod, .int a, .int b => if b ≠ 0 then some (.int (a.tmod b)) else none
  | .pow, .nat a, .nat b => some (.nat (a ^ b))
  | .pow, .int a, .int b => if 0 ≤ b then some (.int (a ^ b.toNat)) else none
  | .pow, .rat a, .rat b => if b.den = 1 then some (.rat (a ^ b.num)) else none
  | .pow, .real a, .real b => some (.real (a ^ b))
  | _, _, _ => none

open Classical in
/-- `$numcmp` (partial). -/
noncomputable def numcmp : NumCmpop → Num → Num → Option Bool
  | .lt, .nat a, .nat b => some (decide (a < b))
  | .lt, .int a, .int b => some (decide (a < b))
  | .lt, .rat a, .rat b => some (decide (a < b))
  | .lt, .real a, .real b => some (decide (a < b))
  | .gt, .nat a, .nat b => some (decide (a > b))
  | .gt, .int a, .int b => some (decide (a > b))
  | .gt, .rat a, .rat b => some (decide (a > b))
  | .gt, .real a, .real b => some (decide (a > b))
  | .le, .nat a, .nat b => some (decide (a ≤ b))
  | .le, .int a, .int b => some (decide (a ≤ b))
  | .le, .rat a, .rat b => some (decide (a ≤ b))
  | .le, .real a, .real b => some (decide (a ≤ b))
  | .ge, .nat a, .nat b => some (decide (a ≥ b))
  | .ge, .int a, .int b => some (decide (a ≥ b))
  | .ge, .rat a, .rat b => some (decide (a ≥ b))
  | .ge, .real a, .real b => some (decide (a ≥ b))
  | _, _, _ => none

end Formal
