import Lean.Data.Json
import Spec2MaudeLean.IL.Ast

/-!
# IL exporter (round-trip check only)

Writes a script back in the `il2json` format. `decode` followed by `encode` must give
back the input JSON; this checks that the importer keeps every value and argument
position, which constructor counts alone cannot show.
-/

namespace IL.JsonOut

open Lean (Json)

def node (tag : String) (args : List Json) : Json := .arr (#[.str tag] ++ args.toArray)
def list {α} (f : α → Json) (xs : List α) : Json := .arr (xs.map f).toArray
def option {α} (f : α → Json) : Option α → Json
  | none => .null
  | some x => f x
def pair {α β} (f : α → Json) (g : β → Json) (p : α × β) : Json := .arr #[f p.1, g p.2]
def nat (n : Nat) : Json := (n : Json)

def region (r : Region) : Json :=
  node "Region" [.str r.file, nat r.line, nat r.column, nat r.endLine, nat r.endColumn]

def atom : Atom → Json
  | .atom s => node "Atom" [.str s]
  | .sym s => node "Sym" [.str s]

partial def mixop : Mixop → Json
  | .arg => node "Arg" []
  | .atom a => node "Atom" [atom a]
  | .brack a m b => node "Brack" [atom a, mixop m, atom b]
  | .infix m a n => node "Infix" [mixop m, atom a, mixop n]
  | .seq ms => node "Seq" [list mixop ms]

def numTyp : NumTyp → Json
  | .natT => "NatT" | .intT => "IntT" | .ratT => "RatT" | .realT => "RealT"

def opTyp : OpTyp → Json
  | .boolT => "BoolT" | .num t => numTyp t

def num : Num → Json
  | .nat n => node "Nat" [.str (toString n)]
  | .int i => node "Int" [.str (toString i)]
  | .rat n d => node "Rat" [.str (toString n), .str (toString d)]
  | .real s => node "Real" [.str s]

def unOp : UnOp → Json
  | .notOp => "NotOp" | .plusOp => "PlusOp" | .minusOp => "MinusOp"

def binOp : BinOp → Json
  | .andOp => "AndOp" | .orOp => "OrOp" | .implOp => "ImplOp" | .equivOp => "EquivOp"
  | .addOp => "AddOp" | .subOp => "SubOp" | .mulOp => "MulOp" | .divOp => "DivOp"
  | .modOp => "ModOp" | .powOp => "PowOp"

def cmpOp : CmpOp → Json
  | .eqOp => "EqOp" | .neOp => "NeOp" | .ltOp => "LtOp" | .gtOp => "GtOp"
  | .leOp => "LeOp" | .geOp => "GeOp"

def check : Check → Json
  | .unchecked => "Unchecked" | .checked => "Checked"

def hint (h : Hint) : Json := node "Hint" [.str h.id, .str h.exp]

mutual

partial def iter : Iter → Json
  | .opt => node "Opt" []
  | .list => node "List" []
  | .list1 => node "List1" []
  | .listN e x => node "ListN" [exp e, option .str x]

partial def typ : Typ → Json
  | .varT x as => node "VarT" [.str x, list arg as]
  | .boolT => node "BoolT" []
  | .numT t => node "NumT" [numTyp t]
  | .textT => node "TextT" []
  | .tupT fs => node "TupT" [list (pair .str typ) fs]
  | .iterT t it => node "IterT" [typ t, iter it]

partial def defTyp : DefTyp → Json
  | .aliasT t => node "AliasT" [typ t]
  | .structT fs => node "StructT" [list typField fs]
  | .variantT cs => node "VariantT" [list typCase cs]

partial def typField : TypField → Json
  | .mk a t qs ps hs => node "TypField" [atom a, typ t, list param qs, list prem ps, list hint hs]

partial def typCase : TypCase → Json
  | .mk m t qs ps hs => node "TypCase" [mixop m, typ t, list param qs, list prem ps, list hint hs]

partial def exp : Exp → Json
  | .mk e t => .arr #[exp' e, typ t]

partial def exp' : Exp' → Json
  | .varE x => node "VarE" [.str x]
  | .boolE b => node "BoolE" [.bool b]
  | .numE n => node "NumE" [num n]
  | .textE s => node "TextE" [.str s]
  | .unE op t e => node "UnE" [unOp op, opTyp t, exp e]
  | .binE op t e1 e2 => node "BinE" [binOp op, opTyp t, exp e1, exp e2]
  | .cmpE op t e1 e2 => node "CmpE" [cmpOp op, opTyp t, exp e1, exp e2]
  | .tupE es => node "TupE" [list exp es]
  | .projE e i => node "ProjE" [exp e, nat i]
  | .caseE m e c => node "CaseE" [mixop m, exp e, check c]
  | .uncaseE e m => node "UncaseE" [exp e, mixop m]
  | .optE e => node "OptE" [option exp e]
  | .theE e => node "TheE" [exp e]
  | .strE fs c => node "StrE" [list (pair atom exp) fs, check c]
  | .dotE e a => node "DotE" [exp e, atom a]
  | .compE e1 e2 => node "CompE" [exp e1, exp e2]
  | .listE es => node "ListE" [list exp es]
  | .liftE e => node "LiftE" [exp e]
  | .memE e1 e2 => node "MemE" [exp e1, exp e2]
  | .lenE e => node "LenE" [exp e]
  | .catE e1 e2 => node "CatE" [exp e1, exp e2]
  | .idxE e1 e2 => node "IdxE" [exp e1, exp e2]
  | .sliceE e1 e2 e3 => node "SliceE" [exp e1, exp e2, exp e3]
  | .updE e1 p e2 => node "UpdE" [exp e1, path p, exp e2]
  | .extE e1 p e2 => node "ExtE" [exp e1, path p, exp e2]
  | .callE x as => node "CallE" [.str x, list arg as]
  | .iterE e ie => node "IterE" [exp e, iterExp ie]
  | .cvtE e t1 t2 => node "CvtE" [exp e, numTyp t1, numTyp t2]
  | .subE e t1 t2 => node "SubE" [exp e, typ t1, typ t2]

partial def path : Path → Json
  | .mk p t => .arr #[path' p, typ t]

partial def path' : Path' → Json
  | .rootP => node "RootP" []
  | .idxP p e => node "IdxP" [path p, exp e]
  | .sliceP p e1 e2 => node "SliceP" [path p, exp e1, exp e2]
  | .dotP p a => node "DotP" [path p, atom a]

partial def iterExp : IterExp → Json
  | .mk it xes => .arr #[iter it, list (pair .str exp) xes]

partial def sym : Sym → Json
  | .varG x as => node "VarG" [.str x, list arg as]
  | .numG n => node "NumG" [nat n]
  | .textG s => node "TextG" [.str s]
  | .epsG => node "EpsG" []
  | .seqG gs => node "SeqG" [list sym gs]
  | .altG gs => node "AltG" [list sym gs]
  | .rangeG g1 g2 => node "RangeG" [sym g1, sym g2]
  | .iterG g ie => node "IterG" [sym g, iterExp ie]
  | .attrG e g => node "AttrG" [exp e, sym g]

partial def arg : Arg → Json
  | .expA e => node "ExpA" [exp e]
  | .typA t => node "TypA" [typ t]
  | .defA x => node "DefA" [.str x]
  | .gramA g => node "GramA" [sym g]

partial def param : Param → Json
  | .expP x t => node "ExpP" [.str x, typ t]
  | .typP x => node "TypP" [.str x]
  | .defP x ps t => node "DefP" [.str x, list param ps, typ t]
  | .gramP x ps t => node "GramP" [.str x, list param ps, typ t]

partial def prem : Prem → Json
  | .rulePr x as m e r => node "RulePr" [.str x, list arg as, mixop m, exp e, region r]
  | .ifPr e r => node "IfPr" [exp e, region r]
  | .letPr qs e1 e2 r => node "LetPr" [list param qs, exp e1, exp e2, region r]
  | .elsePr r => node "ElsePr" [region r]
  | .iterPr p ie r => node "IterPr" [prem p, iterExp ie, region r]

end

def inst : Inst → Json
  | .instD qs as dt r => node "InstD" [list param qs, list arg as, defTyp dt, region r]

def rule : Rule → Json
  | .ruleD x qs m e ps r => node "RuleD" [.str x, list param qs, mixop m, exp e, list prem ps, region r]

def clause : Clause → Json
  | .defD qs as e ps r => node "DefD" [list param qs, list arg as, exp e, list prem ps, region r]

def prod : Prod → Json
  | .prodD qs g e ps r => node "ProdD" [list param qs, sym g, exp e, list prem ps, region r]

def hintDef : HintDef → Json
  | .typH x hs => node "TypH" [.str x, list hint hs]
  | .relH x hs => node "RelH" [.str x, list hint hs]
  | .decH x hs => node "DecH" [.str x, list hint hs]
  | .gramH x hs => node "GramH" [.str x, list hint hs]
  | .ruleH x y hs => node "RuleH" [.str x, .str y, list hint hs]

partial def def_ : Def → Json
  | .typD x ps is r => node "TypD" [.str x, list param ps, list inst is, region r]
  | .relD x ps m t rs r => node "RelD" [.str x, list param ps, mixop m, typ t, list rule rs, region r]
  | .decD x ps t cs r => node "DecD" [.str x, list param ps, typ t, list clause cs, region r]
  | .gramD x ps t gs r => node "GramD" [.str x, list param ps, typ t, list prod gs, region r]
  | .recD ds r => node "RecD" [list def_ ds, region r]
  | .hintD h r => node "HintD" [hintDef h, region r]

def script (s : Script) : Json := list def_ s

end IL.JsonOut
