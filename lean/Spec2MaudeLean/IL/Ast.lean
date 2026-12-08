/-!
# SpecTec IL abstract syntax

A one-to-one copy of `spectec/lib/il/ast.ml` (revision in `upstream/il-semantics/REVISION`).
Constructor names and argument order follow the OCaml source.

Differences from the OCaml phrase records, all deliberate:
* an `id` is its string; the source region of an identifier is dropped;
* an atom keeps only its text (`Atom.atom` for an atom identifier, `Atom.sym` for a
  symbol such as `->`); the OCaml `info` record (owning def and case) is dropped;
* every `exp` and `path` keeps its note type; other phrase nodes keep no note;
* a source region is kept on `def`, `inst`, `rule`, `clause`, `prod`, and `prem`,
  for diagnostics only;
* a hint expression is kept as its printed EL text.
-/

namespace IL

abbrev Id := String

/-- Source region: file, start line and column, end line and column. -/
structure Region where
  file : String
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  deriving Repr, Inhabited, BEq

inductive Atom where
  | atom (text : String)
  | sym (text : String)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- `unit Mixop.mixop`. -/
inductive Mixop where
  | arg
  | atom (a : Atom)
  | brack (l : Atom) (m : Mixop) (r : Atom)
  | infix (l : Mixop) (a : Atom) (r : Mixop)
  | seq (ms : List Mixop)
  deriving Repr, Inhabited, BEq

inductive NumTyp where
  | natT | intT | ratT | realT
  deriving Repr, Inhabited, BEq, DecidableEq

inductive Num where
  | nat (n : Nat)
  | int (i : Int)
  | rat (num : Int) (den : Nat)
  /-- `real` literals are kept as printed text; Wasm specifications use none. -/
  | real (text : String)
  deriving Repr, Inhabited, BEq

inductive OpTyp where
  | boolT
  | num (t : NumTyp)
  deriving Repr, Inhabited, BEq, DecidableEq

inductive UnOp where
  | notOp | plusOp | minusOp
  deriving Repr, Inhabited, BEq, DecidableEq

inductive BinOp where
  | andOp | orOp | implOp | equivOp
  | addOp | subOp | mulOp | divOp | modOp | powOp
  deriving Repr, Inhabited, BEq, DecidableEq

inductive CmpOp where
  | eqOp | neOp | ltOp | gtOp | leOp | geOp
  deriving Repr, Inhabited, BEq, DecidableEq

inductive Check where
  | unchecked | checked
  deriving Repr, Inhabited, BEq, DecidableEq

structure Hint where
  id : Id
  /-- The EL hint expression, printed. -/
  exp : String
  deriving Repr, Inhabited, BEq

mutual

inductive Iter where
  | opt
  | list
  | list1
  | listN (e : Exp) (x : Option Id)

inductive Typ where
  | varT (x : Id) (args : List Arg)
  | boolT
  | numT (t : NumTyp)
  | textT
  | tupT (fields : List (Id × Typ))
  | iterT (t : Typ) (it : Iter)

inductive DefTyp where
  | aliasT (t : Typ)
  | structT (fields : List TypField)
  | variantT (cases : List TypCase)

/-- `atom * (typ * quant list * prem list) * hint list`. -/
inductive TypField where
  | mk (a : Atom) (t : Typ) (quants : List Param) (prems : List Prem) (hints : List Hint)

/-- `mixop * (typ * quant list * prem list) * hint list`. -/
inductive TypCase where
  | mk (m : Mixop) (t : Typ) (quants : List Param) (prems : List Prem) (hints : List Hint)

/-- `(exp', typ) note_phrase`: an expression with its note type. -/
inductive Exp where
  | mk (it : Exp') (note : Typ)

inductive Exp' where
  | varE (x : Id)
  | boolE (b : Bool)
  | numE (n : Num)
  | textE (s : String)
  | unE (op : UnOp) (t : OpTyp) (e : Exp)
  | binE (op : BinOp) (t : OpTyp) (e1 e2 : Exp)
  | cmpE (op : CmpOp) (t : OpTyp) (e1 e2 : Exp)
  | tupE (es : List Exp)
  | projE (e : Exp) (i : Nat)
  | caseE (m : Mixop) (e : Exp) (c : Check)
  | uncaseE (e : Exp) (m : Mixop)
  | optE (e : Option Exp)
  | theE (e : Exp)
  | strE (fields : List (Atom × Exp)) (c : Check)
  | dotE (e : Exp) (a : Atom)
  | compE (e1 e2 : Exp)
  | listE (es : List Exp)
  | liftE (e : Exp)
  | memE (e1 e2 : Exp)
  | lenE (e : Exp)
  | catE (e1 e2 : Exp)
  | idxE (e1 e2 : Exp)
  | sliceE (e1 e2 e3 : Exp)
  | updE (e1 : Exp) (p : Path) (e2 : Exp)
  | extE (e1 : Exp) (p : Path) (e2 : Exp)
  | callE (x : Id) (args : List Arg)
  | iterE (e : Exp) (ie : IterExp)
  | cvtE (e : Exp) (t1 t2 : NumTyp)
  | subE (e : Exp) (t1 t2 : Typ)

/-- `(path', typ) note_phrase`. -/
inductive Path where
  | mk (it : Path') (note : Typ)

inductive Path' where
  | rootP
  | idxP (p : Path) (e : Exp)
  | sliceP (p : Path) (e1 e2 : Exp)
  | dotP (p : Path) (a : Atom)

/-- `iter * (id * exp) list`. -/
inductive IterExp where
  | mk (it : Iter) (vars : List (Id × Exp))

inductive Sym where
  | varG (x : Id) (args : List Arg)
  | numG (n : Nat)
  | textG (s : String)
  | epsG
  | seqG (gs : List Sym)
  | altG (gs : List Sym)
  | rangeG (g1 g2 : Sym)
  | iterG (g : Sym) (ie : IterExp)
  | attrG (e : Exp) (g : Sym)

inductive Arg where
  | expA (e : Exp)
  | typA (t : Typ)
  | defA (x : Id)
  | gramA (g : Sym)

inductive Param where
  | expP (x : Id) (t : Typ)
  | typP (x : Id)
  | defP (x : Id) (ps : List Param) (t : Typ)
  | gramP (x : Id) (ps : List Param) (t : Typ)

inductive Prem where
  | rulePr (x : Id) (args : List Arg) (m : Mixop) (e : Exp) (region : Region)
  | ifPr (e : Exp) (region : Region)
  | letPr (quants : List Param) (e1 e2 : Exp) (region : Region)
  | elsePr (region : Region)
  | iterPr (p : Prem) (ie : IterExp) (region : Region)

end

/-- `quant = param`. -/
abbrev Quant := Param

inductive Inst where
  | instD (quants : List Quant) (args : List Arg) (dt : DefTyp) (region : Region)

inductive Rule where
  | ruleD (x : Id) (quants : List Quant) (m : Mixop) (e : Exp) (prems : List Prem) (region : Region)

inductive Clause where
  | defD (quants : List Quant) (args : List Arg) (e : Exp) (prems : List Prem) (region : Region)

inductive Prod where
  | prodD (quants : List Quant) (g : Sym) (e : Exp) (prems : List Prem) (region : Region)

inductive HintDef where
  | typH (x : Id) (hints : List Hint)
  | relH (x : Id) (hints : List Hint)
  | decH (x : Id) (hints : List Hint)
  | gramH (x : Id) (hints : List Hint)
  | ruleH (x y : Id) (hints : List Hint)

inductive Def where
  | typD (x : Id) (ps : List Param) (insts : List Inst) (region : Region)
  | relD (x : Id) (ps : List Param) (m : Mixop) (t : Typ) (rules : List Rule) (region : Region)
  | decD (x : Id) (ps : List Param) (t : Typ) (clauses : List Clause) (region : Region)
  | gramD (x : Id) (ps : List Param) (t : Typ) (prods : List Prod) (region : Region)
  | recD (ds : List Def) (region : Region)
  | hintD (h : HintDef) (region : Region)

abbrev Script := List Def

end IL
