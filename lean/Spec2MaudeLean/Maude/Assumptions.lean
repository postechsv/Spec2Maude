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

structure Engine.Sound (M : Module) (E : Engine) : Prop where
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

/-- Maude's natural number literals: `0`, `s_(0)`, `s_^n(0)` (`NAT`, `iter` attribute). -/
def natLit : Nat → Term
  | 0 => .const "0" "Zero"
  | 1 => .app "s_" [.const "0" "Zero"]
  | n + 2 => .app (iterName "s_" (n + 2)) [.const "0" "Zero"]

def trueT : Term := .const "true" "Bool"
def falseT : Term := .const "false" "Bool"

/-- Built-in operators used so far (prelude `NAT` `_+_`, `BOOL` `_==_`, `if_then_else_fi`). -/
structure Hooks (M : Module) (E : Engine) : Prop where
  nat_add : ∀ a b, E.builtin (.app "_+_" [natLit a, natLit b]) (natLit (a + b))
  eq_true : ∀ {a b v w}, E.red a = some v → E.red b = some w → AxEq M v w →
    E.builtin (.app "_==_" [a, b]) trueT
  eq_false : ∀ {a b v w}, E.red a = some v → E.red b = some w → ¬ AxEq M v w →
    E.builtin (.app "_==_" [a, b]) falseT
  if_true : ∀ a b, E.builtin (.app "if_then_else_fi" [trueT, a, b]) a
  if_false : ∀ a b, E.builtin (.app "if_then_else_fi" [falseT, a, b]) b

end Maude
