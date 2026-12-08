import Std.Data.HashMap
import Spec2MaudeLean.IL.Ast

/-!
# IL constructor inventory

Counts constructors of an imported script with the same keys as
`upstream/inventory/il_inventory.ml`. Equal tables for the OCaml script and the
imported Lean script are the import check of step 2.
-/

namespace IL.Inventory

abbrev Counts := Std.HashMap String Nat
abbrev M := StateM Counts

def bump (k : String) : M Unit :=
  modify fun m => m.insert k (m.getD k 0 + 1)

def numTyp : NumTyp → String
  | .natT => "nat" | .intT => "int" | .ratT => "rat" | .realT => "real"

def opTyp : OpTyp → String
  | .boolT => "bool" | .num t => numTyp t

def unOp : UnOp → String
  | .notOp => "~" | .plusOp => "+" | .minusOp => "-"

def binOp : BinOp → String
  | .andOp => "/\\" | .orOp => "\\/" | .implOp => "=>" | .equivOp => "<=>"
  | .addOp => "+" | .subOp => "-" | .mulOp => "*" | .divOp => "/" | .modOp => "\\"
  | .powOp => "^"

def cmpOp : CmpOp → String
  | .eqOp => "=" | .neOp => "=/=" | .ltOp => "<" | .gtOp => ">" | .leOp => "<="
  | .geOp => ">="

def iterName : Iter → String
  | .opt => "?" | .list => "*" | .list1 => "+"
  | .listN _ none => "^n" | .listN _ (some _) => "^(i<n)"

mutual

partial def typ : Typ → M Unit
  | .varT _ args => do bump "typ/VarT"; args.forM arg
  | .boolT => bump "typ/BoolT"
  | .numT n => bump s!"typ/NumT {numTyp n}"
  | .textT => bump "typ/TextT"
  | .tupT fs => do bump "typ/TupT"; fs.forM fun (_, t) => typ t
  | .iterT t i => do bump s!"typ/IterT {iterName i}"; typ t; iterArg i

partial def iterArg : Iter → M Unit
  | .listN e _ => exp e
  | _ => pure ()

partial def iterExp : IterExp → M Unit
  | .mk i xes => do bump s!"iter/{iterName i}"; iterArg i; xes.forM fun (_, e) => exp e

partial def exp : Exp → M Unit
  | .mk e _ => exp' e

partial def exp' : Exp' → M Unit
  | .varE _ => c "VarE"
  | .boolE _ => c "BoolE"
  | .numE _ => c "NumE"
  | .textE _ => c "TextE"
  | .unE op t e => do c s!"UnE {unOp op} {opTyp t}"; exp e
  | .binE op t e1 e2 => do c s!"BinE {binOp op} {opTyp t}"; exp e1; exp e2
  | .cmpE op t e1 e2 => do c s!"CmpE {cmpOp op} {opTyp t}"; exp e1; exp e2
  | .tupE es => do c "TupE"; es.forM exp
  | .projE e _ => do c "ProjE"; exp e
  | .caseE _ e ck => do c (if ck == .checked then "CaseE checked" else "CaseE"); exp e
  | .uncaseE e _ => do c "UncaseE"; exp e
  | .optE eo => do c "OptE"; eo.forM exp
  | .theE e => do c "TheE"; exp e
  | .strE fs ck => do c (if ck == .checked then "StrE checked" else "StrE"); fs.forM fun (_, e) => exp e
  | .dotE e _ => do c "DotE"; exp e
  | .compE e1 e2 => do c "CompE"; exp e1; exp e2
  | .listE es => do c "ListE"; es.forM exp
  | .liftE e => do c "LiftE"; exp e
  | .memE e1 e2 => do c "MemE"; exp e1; exp e2
  | .lenE e => do c "LenE"; exp e
  | .catE e1 e2 => do c "CatE"; exp e1; exp e2
  | .idxE e1 e2 => do c "IdxE"; exp e1; exp e2
  | .sliceE e1 e2 e3 => do c "SliceE"; exp e1; exp e2; exp e3
  | .updE e1 p e2 => do c "UpdE"; exp e1; path p; exp e2
  | .extE e1 p e2 => do c "ExtE"; exp e1; path p; exp e2
  | .callE _ args => do c "CallE"; args.forM arg
  | .iterE e ie => do c "IterE"; exp e; iterExp ie
  | .cvtE e t1 t2 => do c s!"CvtE {numTyp t1}->{numTyp t2}"; exp e
  | .subE e t1 t2 => do c "SubE"; exp e; typ t1; typ t2
where c (name : String) : M Unit := bump s!"exp/{name}"

partial def path : Path → M Unit
  | .mk p _ => match p with
    | .rootP => bump "path/RootP"
    | .idxP p e => do bump "path/IdxP"; path p; exp e
    | .sliceP p e1 e2 => do bump "path/SliceP"; path p; exp e1; exp e2
    | .dotP p _ => do bump "path/DotP"; path p

partial def arg : Arg → M Unit
  | .expA e => do bump "arg/ExpA"; exp e
  | .typA t => do bump "arg/TypA"; typ t
  | .defA _ => bump "arg/DefA"
  | .gramA _ => bump "arg/GramA"

partial def param : Param → M Unit
  | .expP _ t => do bump "param/ExpP"; typ t
  | .typP _ => bump "param/TypP"
  | .defP _ ps t => do bump "param/DefP"; ps.forM param; typ t
  | .gramP _ ps t => do bump "param/GramP"; ps.forM param; typ t

partial def prem : Prem → M Unit
  | .rulePr _ args _ e _ => do bump "prem/RulePr"; args.forM arg; exp e
  | .ifPr e _ => do bump "prem/IfPr"; exp e
  | .letPr qs e1 e2 _ => do bump "prem/LetPr"; qs.forM param; exp e1; exp e2
  | .elsePr _ => bump "prem/ElsePr"
  | .iterPr p ie _ => do bump "prem/IterPr"; prem p; iterExp ie

end

def hints (hs : List Hint) : M Unit := hs.forM fun h => bump s!"hint/{h.id}"

def caseLike (t : Typ) (qs : List Param) (ps : List Prem) : M Unit := do
  typ t; qs.forM param; ps.forM prem

def defTyp : DefTyp → M Unit
  | .aliasT t => do bump "deftyp/AliasT"; typ t
  | .structT fs => do
    bump "deftyp/StructT"
    fs.forM fun | .mk _ t qs ps hs => do caseLike t qs ps; hints hs
  | .variantT cs => do
    bump "deftyp/VariantT"
    cs.forM fun | .mk _ t qs ps hs => do bump "deftyp/case"; caseLike t qs ps; hints hs

partial def def_ : Def → M Unit
  | .typD _ ps insts _ => do
    bump "def/TypD"; ps.forM param
    if !ps.isEmpty then bump "def/TypD family"
    insts.forM fun | .instD qs args dt _ => do bump "def/InstD"; qs.forM param; args.forM arg; defTyp dt
  | .relD _ ps _ t rules _ => do
    bump "def/RelD"; ps.forM param; typ t
    rules.forM fun | .ruleD _ qs _ e prems _ => do bump "def/RuleD"; qs.forM param; exp e; prems.forM prem
  | .decD _ ps t clauses _ => do
    bump "def/DecD"; ps.forM param; typ t
    if clauses.isEmpty then bump "def/DecD no-clause"
    clauses.forM fun | .defD qs args e prems _ => do
      bump "def/DefD"; qs.forM param; args.forM arg; exp e; prems.forM prem
  | .gramD .. => bump "def/GramD"
  | .recD ds _ => do bump "def/RecD"; ds.forM def_
  | .hintD h _ => match h with
    | .typH _ hs => do bump "hintdef/TypH"; hints hs
    | .relH _ hs => do bump "hintdef/RelH"; hints hs
    | .decH _ hs => do bump "hintdef/DecH"; hints hs
    | .gramH _ hs => do bump "hintdef/GramH"; hints hs
    | .ruleH _ _ hs => do bump "hintdef/RuleH"; hints hs

/-- The inventory as `key<TAB>count` lines sorted by key, as `il_inventory.ml` prints it. -/
def table (s : Script) : String :=
  let counts := ((s.forM def_).run {}).2
  let rows := counts.toList.toArray.qsort (fun a b => a.1 < b.1)
  String.join (rows.toList.map fun (k, v) => s!"{k}\t{v}\n")

end IL.Inventory
