import Spec2MaudeLean.Maude.Meta

/-!
# Maude modules (as Maude's META-LEVEL represents them)

The structure follows Maude's META-MODULE signature (Maude 3.5.1 manual, ch. 17):
a functional module `fmod_is_sorts_.____endfm` and a system module
`mod_is_sorts_._____endm` with imports, sorts, subsorts, operators, membership axioms,
equations, and (system modules only) rules. Terms are metaterms: a variable `'X:S`,
a constant `'c.S`, or an application `'f[t1, ..., tn]`.

Names are kept with Maude's backquote escapes removed (`'`[Rat`,FindResult`]` is the
kind name `[Rat,FindResult]`). Parts that later steps do not interpret are kept as raw
metaterms: module expressions in imports, views, and hook attributes.
-/

namespace Maude

abbrev Name := String

inductive Term where
  | var (x : Name) (sort : Name)
  | const (c : Name) (sort : Name)
  | app (op : Name) (args : List Term)
  deriving Repr, Inhabited, BEq

inductive Cond where
  /-- `t = t'` (a Boolean condition `b` is represented by Maude as `b = true`). -/
  | eq (l r : Term)
  /-- `p := t` -/
  | match_ (p t : Term)
  /-- `t : s` -/
  | mem (t : Term) (sort : Name)
  /-- `t => t'` -/
  | rw (l r : Term)
  deriving Repr, Inhabited, BEq

inductive Attr where
  | assoc | comm | idem | ctor | owise | iter | nonexec | memo
  | id (t : Term)
  | leftId (t : Term)
  | rightId (t : Term)
  | prec (n : Nat)
  | frozen (ns : List Nat)
  | gather (qs : List Name)
  | format (qs : List Name)
  | strat (ns : List Nat)
  | poly (ns : List Nat)
  | label (l : Name)
  | metadata (s : String)
  /-- `special(...)`: hooks of prelude built-ins (kept raw). -/
  | special (hooks : List Meta.GTerm)
  deriving Repr, Inhabited, BEq

structure OpDecl where
  name : Name
  domain : List Name
  range : Name
  attrs : List Attr
  deriving Repr, Inhabited, BEq

structure Mb where
  term : Term
  sort : Name
  cond : List Cond
  attrs : List Attr
  deriving Repr, Inhabited, BEq

/-- An equation or a rule; `cond = []` for the unconditional forms. -/
structure Stmt where
  lhs : Term
  rhs : Term
  cond : List Cond
  attrs : List Attr
  deriving Repr, Inhabited, BEq

inductive ModKind where
  | fmod | mod
  deriving Repr, Inhabited, BEq

inductive Import where
  | protecting (m : Meta.GTerm)
  | extending (m : Meta.GTerm)
  | including (m : Meta.GTerm)
  deriving Repr, Inhabited, BEq

structure Module where
  kind : ModKind
  name : Name
  imports : List Import
  sorts : List Name
  subsorts : List (Name × Name)
  ops : List OpDecl
  mbs : List Mb
  eqs : List Stmt
  rls : List Stmt
  deriving Repr, Inhabited, BEq

/-- One exported metarepresentation. -/
inductive Entry where
  | module (flattened : Bool) (m : Module)
  | view (name : Name) (raw : Meta.GTerm)
  deriving Repr, Inhabited, BEq

end Maude
