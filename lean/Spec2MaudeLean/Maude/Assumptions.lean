import Spec2MaudeLean.Maude.Semantics

/-!
# Assumptions about Maude (trusted base)

Everything assumed about the Maude implementation is stated here and nowhere else
(`PLAN.md`, rules). Nothing in this file is proved; a theorem that uses these structures
holds for every engine that satisfies them.

* `Engine.Sound M E`: Maude's `reduce` (`E.red`) behaves as the equational semantics of
  `Semantics.lean` says, for the module `M`. The last field is where confluence
  (Church–Rosser modulo `A`) and termination enter: if some canonical form is reachable,
  `reduce` returns it (up to `A`). For the generated module these are the properties
  AGENTS.md requires of every equation set; they are assumed here, not proved.
* `Hooks M E`: the behaviour of the prelude's built-in (`special`) operators that the
  examples use. The full list for the operators that `output.maude` uses is step 12.
-/

namespace Maude

variable [Mbs]

/-- Maude's natural number literals: `0`, `s_(0)`, `s_^n(0)` (`NAT`, `iter` attribute). -/
def natLit : Nat → Term
  | 0 => .const "0" "Zero"
  | 1 => .app "s_" [.const "0" "Zero"]
  | n + 2 => .app (iterName "s_" (n + 2)) [.const "0" "Zero"]

/-- Maude's integer literals: a natural number, or `-_` of a nonzero one (`INT`). -/
def intLit : Int → Term
  | .ofNat n => natLit n
  | .negSucc n => .app "-_" [natLit (n + 1)]

/-- Maude's rational literals: an integer, or `I / N` in lowest terms with `N ≥ 2` (`RAT`). -/
def ratLit (q : Rat) : Term :=
  if q.den = 1 then intLit q.num else .app "_/_" [intLit q.num, natLit q.den]

structure Engine.Sound (M : Module) (E : Engine) : Prop where
  /-- A membership axiom applies when its condition holds (evaluated by `reduce`). -/
  mbs : ∀ {q σ}, q ∈ M.mbs →
    (Mbs.holds M q σ ↔ (SubstOk M σ ∧ Binds σ q.term) ∧ ∃ σ', CondE M E σ q.cond σ')
  /-- `reduce` only takes equational steps. -/
  red_sound : ∀ {t u}, E.red t = some u → EqStar M E t u
  /-- `reduce` returns canonical forms. -/
  red_canonical : ∀ {t u}, E.red t = some u → Canonical M E u
  /-- Church–Rosser modulo `A` and termination: a reachable canonical form is returned. -/
  red_complete : ∀ {t u}, EqStar M E t u → Canonical M E u → ∃ v, E.red t = some v ∧ AxEq M u v
  /-- Built-in steps only rewrite applications of `special` operators that are not
      constructors (built-in constructors such as `s_` and `0` build values). -/
  builtin_special : ∀ {t u}, E.builtin t u →
    ∃ f as d, t = .app f as ∧ d ∈ M.ops ∧ d.name = f ∧ IsSpecial d ∧ Attr.ctor ∉ d.attrs
  /-- `-_` on a nonzero natural number is the constructor of negative integers
      (`op -_ : NzNat -> NzInt [ctor special]`): it does not reduce. -/
  neg_literal : ∀ {a u} (n : Nat), AxEq M a (natLit (n + 1)) → ¬ E.builtin (.app "-_" [a]) u

def trueT : Term := .const "true" "Bool"
def falseT : Term := .const "false" "Bool"

/-- Arithmetic operators of `NAT`, `INT`, `RAT` that are not associative and commutative. -/
def numOps : List Name := ["_-_", "_^_", "_quo_", "_rem_", "_<_", "_<=_", "_>_", "_>=_"]

/-- `a` is a literal: an integer, or a constant with a sort (floats, strings). -/
def IsLit (M : Module) (a : Term) : Prop := (∃ i, AxEq M a (intLit i)) ∨ ∃ c s, isKind s = false ∧ AxEq M a (.const c s)

/-- Built-in operators used so far (prelude `NAT` `_+_ _<_ _<=_ _>=_ sd`, `BOOL` `_==_ _=/=_`,
`if_then_else_fi`, `INT` arithmetic and comparison, `RAT` `_/_`).

The fields `int_*` and `rat_div` (user approval 2026-12-22) say what the Maude 3.5.1 manual says
in 8.3 (`NAT`), 8.5 (`INT`) and 8.7 (`RAT`): the usual operations; `quo` rounds towards 0 and `rem`
satisfies `(i quo j) * j + i rem j = i`. Only operators that the prelude declares `special` are here;
`trunc`, `floor` and the operations on proper fractions have equations. They were compared with
Maude 3.5.1 on random numbers. There is no fact for the divisor 0, where Maude does not reduce.

`num_only` (user approval 2026-12-23) is the other half of 8.3: "you only get built-in behavior when all the
arguments are actually natural numbers" (in 8.5 integers; fractions are handled by equations). `FLOAT` and `STRING`
declare some of the same names (`2.0 ^ 3.0`, `"a" < "b"`), so an argument is an integer literal or a constant with a
sort (`IsLit`). The manual excepts the associative and commutative operators (`1 + b + 2` gives `b + 3`), so `_+_` and
`_*_` are not listed. Compared with Maude 3.5.1 on these operators with an argument that is no literal.

`neg_only` (user approval 2026-12-29) is the same fact for `-_` with one argument (prelude `INT`, `special (id-hook
MinusSymbol)`; its equation on fractions in `RAT` is an equation of the module). Compared with Maude 3.5.1 on six
arguments that are no literals: all stay as they are.

As for all of these fields, limits of the machine are not modelled (`2 ^ (2 ^ 40)` ends Maude). -/
structure Hooks (M : Module) (E : Engine) : Prop where
  nat_add : ∀ a b, E.builtin (.app "_+_" [natLit a, natLit b]) (natLit (a + b))
  eq_true : ∀ {a b v w}, E.red a = some v → E.red b = some w → AxEq M v w →
    E.builtin (.app "_==_" [a, b]) trueT
  eq_false : ∀ {a b v w}, E.red a = some v → E.red b = some w → ¬ AxEq M v w →
    E.builtin (.app "_==_" [a, b]) falseT
  ne_true : ∀ {a b v w}, E.red a = some v → E.red b = some w → ¬ AxEq M v w →
    E.builtin (.app "_=/=_" [a, b]) trueT
  ne_false : ∀ {a b v w}, E.red a = some v → E.red b = some w → AxEq M v w →
    E.builtin (.app "_=/=_" [a, b]) falseT
  nat_lt : ∀ a b, E.builtin (.app "_<_" [natLit a, natLit b]) (if a < b then trueT else falseT)
  nat_le : ∀ a b, E.builtin (.app "_<=_" [natLit a, natLit b]) (if a ≤ b then trueT else falseT)
  nat_ge : ∀ a b, E.builtin (.app "_>=_" [natLit a, natLit b]) (if a ≥ b then trueT else falseT)
  /-- `sd`: the symmetric difference (prelude `NAT`). -/
  nat_sd : ∀ a b, E.builtin (.app "sd" [natLit a, natLit b]) (natLit (if a ≥ b then a - b else b - a))
  int_add : ∀ a b, E.builtin (.app "_+_" [intLit a, intLit b]) (intLit (a + b))
  int_sub : ∀ a b, E.builtin (.app "_-_" [intLit a, intLit b]) (intLit (a - b))
  int_mul : ∀ a b, E.builtin (.app "_*_" [intLit a, intLit b]) (intLit (a * b))
  int_pow : ∀ a (n : Nat), E.builtin (.app "_^_" [intLit a, natLit n]) (intLit (a ^ n))
  int_quo : ∀ a b, b ≠ 0 → E.builtin (.app "_quo_" [intLit a, intLit b]) (intLit (a.tdiv b))
  int_rem : ∀ a b, b ≠ 0 → E.builtin (.app "_rem_" [intLit a, intLit b]) (intLit (a.tmod b))
  /-- `- 0` and `- - n`; `- n` for `n > 0` is a literal. -/
  int_neg : ∀ a, a ≤ 0 → E.builtin (.app "-_" [intLit a]) (intLit (-a))
  int_lt : ∀ a b, E.builtin (.app "_<_" [intLit a, intLit b]) (if a < b then trueT else falseT)
  int_le : ∀ a b, E.builtin (.app "_<=_" [intLit a, intLit b]) (if a ≤ b then trueT else falseT)
  int_gt : ∀ a b, E.builtin (.app "_>_" [intLit a, intLit b]) (if a > b then trueT else falseT)
  int_ge : ∀ a b, E.builtin (.app "_>=_" [intLit a, intLit b]) (if a ≥ b then trueT else falseT)
  /-- A fraction that is not in lowest terms, or is a whole number, is simplified. -/
  rat_div : ∀ (a : Int) (n : Nat), a ≠ 0 → n ≠ 0 → (n = 1 ∨ ¬ Nat.Coprime a.natAbs n) →
    E.builtin (.app "_/_" [intLit a, natLit n]) (ratLit (mkRat a n))
  /-- No arithmetic on arguments that are no literals. -/
  num_only : ∀ {f a b u}, f ∈ numOps → E.builtin (.app f [a, b]) u → IsLit M a ∧ IsLit M b
  neg_only : ∀ {a u}, E.builtin (.app "-_" [a]) u → IsLit M a
  if_true : ∀ a b, E.builtin (.app "if_then_else_fi" [trueT, a, b]) a
  if_false : ∀ a b, E.builtin (.app "if_then_else_fi" [falseT, a, b]) b

end Maude
