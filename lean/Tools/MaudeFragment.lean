import Spec2MaudeLean.Maude.Semantics
import Spec2MaudeLean.Maude.Import

/-!
`lake exe maude-fragment FILE.maude.txt`: check that the flattened `WASM-BUILTINS` module
(the generated module with the prelude, builtins and backend) stays inside the fragment
that `Maude/Semantics.lean` models, and list the built-in (`special`) operators it uses,
which `Maude/Assumptions.lean` must eventually cover (step 12).
-/

open Maude

def axiomAttrs (d : OpDecl) : List Attr :=
  d.attrs.filter fun
    | .assoc | .comm | .idem | .iter | .id _ | .leftId _ | .rightId _ => true
    | _ => false

def isSpecial (d : OpDecl) : Bool := d.attrs.any fun | .special _ => true | _ => false

def hasStrat (d : OpDecl) : Bool := d.attrs.any fun | .strat _ => true | _ => false
def hasFrozen (d : OpDecl) : Bool := d.attrs.any fun | .frozen _ => true | _ => false

def topName : Term → Option Name
  | .app f _ => some f
  | .const c _ => some c
  | .var .. => none

mutual
def opsIn : Term → List Name
  | .app f as => f :: opsInList as
  | .const c _ => [c]
  | .var .. => []
def opsInList : List Term → List Name
  | [] => []
  | t :: ts => opsIn t ++ opsInList ts
end

def condTerms : Cond → List Term
  | .eq l r | .match_ l r | .rw l r => [l, r]
  | .mem t _ => [t]

def stmtOps (s : Stmt) : List Name :=
  opsIn s.lhs ++ opsIn s.rhs ++ (s.cond.flatMap condTerms).flatMap opsIn

/-- The connected component of `s` in the subsort graph (its kind), as a sorted sort list. -/
def kindOf (m : Module) (s : Name) : List Name := Id.run do
  let base := baseSort s
  let mut comp : List Name := [base]
  let mut changed := true
  while changed do
    changed := false
    for (a, b) in m.subsorts do
      if comp.contains a && !comp.contains b then comp := b :: comp; changed := true
      if comp.contains b && !comp.contains a then comp := a :: comp; changed := true
  return comp.mergeSort (· ≤ ·)

def domKinds (m : Module) (d : OpDecl) : List (List Name) := d.domain.map (kindOf m)

def frozenAttrs (d : OpDecl) : List Attr :=
  d.attrs.filter fun | .frozen _ | .strat _ => true | _ => false

def check (m : Module) : List String := Id.run do
  let mut bad : List String := []
  if !m.mbs.isEmpty then bad := bad ++ [s!"{m.mbs.length} membership axioms"]
  for d in m.ops do
    if d.attrs.any (· == .idem) then bad := bad ++ [s!"idem: {d.name}"]
    if hasFrozen d && d.attrs.any (· == .assoc) then bad := bad ++ [s!"frozen assoc: {d.name}"]
    for d' in m.ops do
      if d'.name == d.name && d'.domain.length == d.domain.length then
        -- `AxEq` takes the axioms of a declaration whose first domain kind contains the
        -- arguments, so overloads in one kind must agree
        if axiomAttrs d' != axiomAttrs d && kindOf m (d.domain.headD "") == kindOf m (d'.domain.headD "") then
          bad := bad ++ [s!"overloaded {d.name} in one kind with different axioms"]
        -- `Frozen` looks up by name: all overloads must agree
        if frozenAttrs d' != frozenAttrs d then
          bad := bad ++ [s!"overloaded {d.name} with different frozen/strat"]
  for e in m.eqs do
    if e.attrs.any (· == .nonexec) then bad := bad ++ [s!"nonexec equation"]
    if e.cond.any (fun | .rw .. => true | _ => false) then bad := bad ++ ["rewrite condition in equation"]
    if e.attrs.any (· == .owise) then
      if let some f := topName e.lhs then
        if m.ops.any (fun d => d.name == f && hasStrat d) then bad := bad ++ [s!"owise on strat operator {f}"]
  for r in m.rls do
    if r.attrs.any (· == .nonexec) then bad := bad ++ [s!"nonexec rule"]
  return bad.eraseDups

def flatBuiltins : Entry → Option Module
  | .module true m => if m.name == "WASM-BUILTINS" then some m else none
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let es ← Import.readExport file
    let some m := es.findSome? (fun (_, e) => flatBuiltins e)
      | IO.eprintln s!"{file}: no flattened WASM-BUILTINS"; pure 1
    let used := ((m.eqs ++ m.rls).flatMap stmtOps).eraseDups
    let specials := (m.ops.filter isSpecial).map (·.name) |>.eraseDups
    let usedSpecials := specials.filter (used.contains ·)
    let bad := check m
    let owise := m.eqs.countP fun e => e.attrs.contains .owise
    let rwConds := (m.rls.flatMap (·.cond)).countP fun | .rw .. => true | _ => false
    IO.println s!"{file}: {m.ops.length} ops, {m.eqs.length} eqs, {m.rls.length} rls; owise eqs {owise}, rewrite conditions {rwConds}"
    IO.println s!"  special operators used in statements ({usedSpecials.length}): {usedSpecials}"
    if bad.isEmpty then
      IO.println "  OK: inside the modelled fragment"
      pure 0
    else
      for b in bad do IO.println s!"  OUTSIDE: {b}"
      pure 1
  | _ => IO.eprintln "usage: maude-fragment FILE.maude.txt"; pure 2
