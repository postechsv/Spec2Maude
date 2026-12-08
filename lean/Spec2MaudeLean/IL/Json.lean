import Lean.Data.Json
import Spec2MaudeLean.IL.Ast

/-!
# IL importer

Reads the JSON written by `bin/il2json.exe` (format described in `bin/il2json.ml`):
a constructor is an array `[tag, args...]` with the OCaml constructor name as tag,
a list is an array, an option is `null` or its value, big numbers are decimal strings.

The decoders are `partial`: they are trusted parsing code, not part of any proof.
-/

namespace IL.Json

open Lean (Json)

abbrev Dec := Except String

private def fail {α} (what : String) (j : Json) : Dec α :=
  throw s!"expected {what}, got {(j.compress).take 200}"

def arr (j : Json) : Dec (Array Json) :=
  match j with
  | .arr a => pure a
  | _ => fail "array" j

def str (j : Json) : Dec String :=
  match j with
  | .str s => pure s
  | _ => fail "string" j

def nat (j : Json) : Dec Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => fail "natural number" j

def bool (j : Json) : Dec Bool :=
  match j with
  | .bool b => pure b
  | _ => fail "boolean" j

def bigNat (j : Json) : Dec Nat := do
  let s ← str j
  match s.toNat? with
  | some n => pure n
  | none => fail "decimal natural number" j

def bigInt (j : Json) : Dec Int := do
  let s ← str j
  match s.toInt? with
  | some i => pure i
  | none => fail "decimal integer" j

def list {α} (f : Json → Dec α) (j : Json) : Dec (List α) := do
  (← arr j).toList.mapM f

def option {α} (f : Json → Dec α) (j : Json) : Dec (Option α) :=
  match j with
  | .null => pure none
  | _ => some <$> f j

def pair {α β} (f : Json → Dec α) (g : Json → Dec β) (j : Json) : Dec (α × β) := do
  match (← arr j).toList with
  | [a, b] => pure (← f a, ← g b)
  | _ => fail "pair" j

/-- A constructor node: its tag and its arguments. -/
def node (j : Json) : Dec (String × List Json) := do
  match (← arr j).toList with
  | t :: args => pure (← str t, args)
  | [] => fail "constructor node" j

private def bad {α} (what : String) (tag : String) : Dec α :=
  throw s!"unknown {what} constructor {tag} (or wrong arity)"

def region (j : Json) : Dec Region := do
  match ← node j with
  | ("Region", [f, l, c, l', c']) => pure ⟨← str f, ← nat l, ← nat c, ← nat l', ← nat c'⟩
  | (t, _) => bad "region" t

def atom (j : Json) : Dec Atom := do
  match ← node j with
  | ("Atom", [s]) => .atom <$> str s
  | ("Sym", [s]) => .sym <$> str s
  | (t, _) => bad "atom" t

partial def mixop (j : Json) : Dec Mixop := do
  match ← node j with
  | ("Arg", []) => pure .arg
  | ("Atom", [a]) => .atom <$> atom a
  | ("Brack", [a, m, b]) => pure (.brack (← atom a) (← mixop m) (← atom b))
  | ("Infix", [m, a, n]) => pure (.infix (← mixop m) (← atom a) (← mixop n))
  | ("Seq", [ms]) => .seq <$> list mixop ms
  | (t, _) => bad "mixop" t

def numTyp (j : Json) : Dec NumTyp := do
  match ← str j with
  | "NatT" => pure .natT
  | "IntT" => pure .intT
  | "RatT" => pure .ratT
  | "RealT" => pure .realT
  | t => bad "numtyp" t

def opTyp (j : Json) : Dec OpTyp := do
  match ← str j with
  | "BoolT" => pure .boolT
  | _ => .num <$> numTyp j

def num (j : Json) : Dec Num := do
  match ← node j with
  | ("Nat", [n]) => .nat <$> bigNat n
  | ("Int", [i]) => .int <$> bigInt i
  | ("Rat", [n, d]) => pure (.rat (← bigInt n) (← bigNat d))
  | ("Real", [s]) => .real <$> str s
  | (t, _) => bad "num" t

def unOp (j : Json) : Dec UnOp := do
  match ← str j with
  | "NotOp" => pure .notOp
  | "PlusOp" => pure .plusOp
  | "MinusOp" => pure .minusOp
  | t => bad "unop" t

def binOp (j : Json) : Dec BinOp := do
  match ← str j with
  | "AndOp" => pure .andOp
  | "OrOp" => pure .orOp
  | "ImplOp" => pure .implOp
  | "EquivOp" => pure .equivOp
  | "AddOp" => pure .addOp
  | "SubOp" => pure .subOp
  | "MulOp" => pure .mulOp
  | "DivOp" => pure .divOp
  | "ModOp" => pure .modOp
  | "PowOp" => pure .powOp
  | t => bad "binop" t

def cmpOp (j : Json) : Dec CmpOp := do
  match ← str j with
  | "EqOp" => pure .eqOp
  | "NeOp" => pure .neOp
  | "LtOp" => pure .ltOp
  | "GtOp" => pure .gtOp
  | "LeOp" => pure .leOp
  | "GeOp" => pure .geOp
  | t => bad "cmpop" t

def check (j : Json) : Dec Check := do
  match ← str j with
  | "Unchecked" => pure .unchecked
  | "Checked" => pure .checked
  | t => bad "check" t

def hint (j : Json) : Dec Hint := do
  match ← node j with
  | ("Hint", [x, e]) => pure ⟨← str x, ← str e⟩
  | (t, _) => bad "hint" t

mutual

partial def iter (j : Json) : Dec Iter := do
  match ← node j with
  | ("Opt", []) => pure .opt
  | ("List", []) => pure .list
  | ("List1", []) => pure .list1
  | ("ListN", [e, x]) => pure (.listN (← exp e) (← option str x))
  | (t, _) => bad "iter" t

partial def typ (j : Json) : Dec Typ := do
  match ← node j with
  | ("VarT", [x, as]) => pure (.varT (← str x) (← list arg as))
  | ("BoolT", []) => pure .boolT
  | ("NumT", [t]) => .numT <$> numTyp t
  | ("TextT", []) => pure .textT
  | ("TupT", [fs]) => .tupT <$> list (pair str typ) fs
  | ("IterT", [t, it]) => pure (.iterT (← typ t) (← iter it))
  | (t, _) => bad "typ" t

partial def defTyp (j : Json) : Dec DefTyp := do
  match ← node j with
  | ("AliasT", [t]) => .aliasT <$> typ t
  | ("StructT", [fs]) => .structT <$> list typField fs
  | ("VariantT", [cs]) => .variantT <$> list typCase cs
  | (t, _) => bad "deftyp" t

partial def typField (j : Json) : Dec TypField := do
  match ← node j with
  | ("TypField", [a, t, qs, ps, hs]) =>
    pure (.mk (← atom a) (← typ t) (← list param qs) (← list prem ps) (← list hint hs))
  | (t, _) => bad "typfield" t

partial def typCase (j : Json) : Dec TypCase := do
  match ← node j with
  | ("TypCase", [m, t, qs, ps, hs]) =>
    pure (.mk (← mixop m) (← typ t) (← list param qs) (← list prem ps) (← list hint hs))
  | (t, _) => bad "typcase" t

partial def exp (j : Json) : Dec Exp := do
  let (e, t) ← pair exp' typ j
  pure (.mk e t)

partial def exp' (j : Json) : Dec Exp' := do
  match ← node j with
  | ("VarE", [x]) => .varE <$> str x
  | ("BoolE", [b]) => .boolE <$> bool b
  | ("NumE", [n]) => .numE <$> num n
  | ("TextE", [s]) => .textE <$> str s
  | ("UnE", [op, t, e]) => pure (.unE (← unOp op) (← opTyp t) (← exp e))
  | ("BinE", [op, t, e1, e2]) => pure (.binE (← binOp op) (← opTyp t) (← exp e1) (← exp e2))
  | ("CmpE", [op, t, e1, e2]) => pure (.cmpE (← cmpOp op) (← opTyp t) (← exp e1) (← exp e2))
  | ("TupE", [es]) => .tupE <$> list exp es
  | ("ProjE", [e, i]) => pure (.projE (← exp e) (← nat i))
  | ("CaseE", [m, e, c]) => pure (.caseE (← mixop m) (← exp e) (← check c))
  | ("UncaseE", [e, m]) => pure (.uncaseE (← exp e) (← mixop m))
  | ("OptE", [e]) => .optE <$> option exp e
  | ("TheE", [e]) => .theE <$> exp e
  | ("StrE", [fs, c]) => pure (.strE (← list (pair atom exp) fs) (← check c))
  | ("DotE", [e, a]) => pure (.dotE (← exp e) (← atom a))
  | ("CompE", [e1, e2]) => pure (.compE (← exp e1) (← exp e2))
  | ("ListE", [es]) => .listE <$> list exp es
  | ("LiftE", [e]) => .liftE <$> exp e
  | ("MemE", [e1, e2]) => pure (.memE (← exp e1) (← exp e2))
  | ("LenE", [e]) => .lenE <$> exp e
  | ("CatE", [e1, e2]) => pure (.catE (← exp e1) (← exp e2))
  | ("IdxE", [e1, e2]) => pure (.idxE (← exp e1) (← exp e2))
  | ("SliceE", [e1, e2, e3]) => pure (.sliceE (← exp e1) (← exp e2) (← exp e3))
  | ("UpdE", [e1, p, e2]) => pure (.updE (← exp e1) (← path p) (← exp e2))
  | ("ExtE", [e1, p, e2]) => pure (.extE (← exp e1) (← path p) (← exp e2))
  | ("CallE", [x, as]) => pure (.callE (← str x) (← list arg as))
  | ("IterE", [e, ie]) => pure (.iterE (← exp e) (← iterExp ie))
  | ("CvtE", [e, t1, t2]) => pure (.cvtE (← exp e) (← numTyp t1) (← numTyp t2))
  | ("SubE", [e, t1, t2]) => pure (.subE (← exp e) (← typ t1) (← typ t2))
  | (t, _) => bad "exp" t

partial def path (j : Json) : Dec Path := do
  let (p, t) ← pair path' typ j
  pure (.mk p t)

partial def path' (j : Json) : Dec Path' := do
  match ← node j with
  | ("RootP", []) => pure .rootP
  | ("IdxP", [p, e]) => pure (.idxP (← path p) (← exp e))
  | ("SliceP", [p, e1, e2]) => pure (.sliceP (← path p) (← exp e1) (← exp e2))
  | ("DotP", [p, a]) => pure (.dotP (← path p) (← atom a))
  | (t, _) => bad "path" t

partial def iterExp (j : Json) : Dec IterExp := do
  let (it, xes) ← pair iter (list (pair str exp)) j
  pure (.mk it xes)

partial def sym (j : Json) : Dec Sym := do
  match ← node j with
  | ("VarG", [x, as]) => pure (.varG (← str x) (← list arg as))
  | ("NumG", [n]) => .numG <$> nat n
  | ("TextG", [s]) => .textG <$> str s
  | ("EpsG", []) => pure .epsG
  | ("SeqG", [gs]) => .seqG <$> list sym gs
  | ("AltG", [gs]) => .altG <$> list sym gs
  | ("RangeG", [g1, g2]) => pure (.rangeG (← sym g1) (← sym g2))
  | ("IterG", [g, ie]) => pure (.iterG (← sym g) (← iterExp ie))
  | ("AttrG", [e, g]) => pure (.attrG (← exp e) (← sym g))
  | (t, _) => bad "sym" t

partial def arg (j : Json) : Dec Arg := do
  match ← node j with
  | ("ExpA", [e]) => .expA <$> exp e
  | ("TypA", [t]) => .typA <$> typ t
  | ("DefA", [x]) => .defA <$> str x
  | ("GramA", [g]) => .gramA <$> sym g
  | (t, _) => bad "arg" t

partial def param (j : Json) : Dec Param := do
  match ← node j with
  | ("ExpP", [x, t]) => pure (.expP (← str x) (← typ t))
  | ("TypP", [x]) => .typP <$> str x
  | ("DefP", [x, ps, t]) => pure (.defP (← str x) (← list param ps) (← typ t))
  | ("GramP", [x, ps, t]) => pure (.gramP (← str x) (← list param ps) (← typ t))
  | (t, _) => bad "param" t

partial def prem (j : Json) : Dec Prem := do
  match ← node j with
  | ("RulePr", [x, as, m, e, r]) =>
    pure (.rulePr (← str x) (← list arg as) (← mixop m) (← exp e) (← region r))
  | ("IfPr", [e, r]) => pure (.ifPr (← exp e) (← region r))
  | ("LetPr", [qs, e1, e2, r]) => pure (.letPr (← list param qs) (← exp e1) (← exp e2) (← region r))
  | ("ElsePr", [r]) => .elsePr <$> region r
  | ("IterPr", [p, ie, r]) => pure (.iterPr (← prem p) (← iterExp ie) (← region r))
  | (t, _) => bad "prem" t

end

def inst (j : Json) : Dec Inst := do
  match ← node j with
  | ("InstD", [qs, as, dt, r]) => pure (.instD (← list param qs) (← list arg as) (← defTyp dt) (← region r))
  | (t, _) => bad "inst" t

def rule (j : Json) : Dec Rule := do
  match ← node j with
  | ("RuleD", [x, qs, m, e, ps, r]) =>
    pure (.ruleD (← str x) (← list param qs) (← mixop m) (← exp e) (← list prem ps) (← region r))
  | (t, _) => bad "rule" t

def clause (j : Json) : Dec Clause := do
  match ← node j with
  | ("DefD", [qs, as, e, ps, r]) =>
    pure (.defD (← list param qs) (← list arg as) (← exp e) (← list prem ps) (← region r))
  | (t, _) => bad "clause" t

def prod (j : Json) : Dec Prod := do
  match ← node j with
  | ("ProdD", [qs, g, e, ps, r]) =>
    pure (.prodD (← list param qs) (← sym g) (← exp e) (← list prem ps) (← region r))
  | (t, _) => bad "prod" t

def hintDef (j : Json) : Dec HintDef := do
  match ← node j with
  | ("TypH", [x, hs]) => pure (.typH (← str x) (← list hint hs))
  | ("RelH", [x, hs]) => pure (.relH (← str x) (← list hint hs))
  | ("DecH", [x, hs]) => pure (.decH (← str x) (← list hint hs))
  | ("GramH", [x, hs]) => pure (.gramH (← str x) (← list hint hs))
  | ("RuleH", [x, y, hs]) => pure (.ruleH (← str x) (← str y) (← list hint hs))
  | (t, _) => bad "hintdef" t

partial def def_ (j : Json) : Dec Def := do
  match ← node j with
  | ("TypD", [x, ps, is, r]) => pure (.typD (← str x) (← list param ps) (← list inst is) (← region r))
  | ("RelD", [x, ps, m, t, rs, r]) =>
    pure (.relD (← str x) (← list param ps) (← mixop m) (← typ t) (← list rule rs) (← region r))
  | ("DecD", [x, ps, t, cs, r]) =>
    pure (.decD (← str x) (← list param ps) (← typ t) (← list clause cs) (← region r))
  | ("GramD", [x, ps, t, gs, r]) =>
    pure (.gramD (← str x) (← list param ps) (← typ t) (← list prod gs) (← region r))
  | ("RecD", [ds, r]) => pure (.recD (← list def_ ds) (← region r))
  | ("HintD", [h, r]) => pure (.hintD (← hintDef h) (← region r))
  | (t, _) => bad "def" t

def script (j : Json) : Dec Script := list def_ j

/-- Parse a file written by `il2json`. -/
def readScript (file : System.FilePath) : IO Script := do
  let text ← IO.FS.readFile file
  let json ← IO.ofExcept (Json.parse text)
  IO.ofExcept (script json)

end IL.Json
