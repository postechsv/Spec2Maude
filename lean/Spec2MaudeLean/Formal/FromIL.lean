import Spec2MaudeLean.IL.Ast
import Spec2MaudeLean.Formal.Semantics

/-!
# `toFormal`: `ast.ml` IL → formal IL (`MAP.md` §5)

One clause per `IL.Ast` constructor, following the table in `MAP.md` §5. The function is
total (structural recursion), so later theorems can state facts about `toFormal S`.

Decisions taken here (`MAP.md` §7):
* f: every `IterPr` generator becomes a pull (`x : t <- e`). Under `Step_prems/REL` the
  rule's quantified variables are all guessed (`Ok_subst`) before the premises run, so a
  generator over a quantified variable is already bound; Wasm uses no other kind
  (`Tools/IlToFormal.lean` counts them). Formal pushes would only arise for variables
  bound by a premise itself (`LetPr`, unused).
* g: `ListN (e, None)` becomes `SUP "" e`; `""` is not an IL identifier.
* h: `HintD` is dropped (semantic hints are handled separately).
* e: `ElsePr` of rule `k` of a relation `x` becomes `IF $x/otherwise-k(inputs)`
  (`expandElse`), where `x/otherwise-k` holds of the inputs to which an earlier rule
  applies. The upstream meaning of `ELSE` is `IF true`, which would let the rule apply
  always. In a definition `ElsePr` stays `ELSE`: clauses are tried in order.

Information the formal IL does not have is dropped: source regions, the `optyp` of
operators, the mixop of `RulePr`/`RelD`/`RuleD` and rule names, and hints. The mixop of
`CaseE`/`UncaseE`/variant cases becomes `atom**` (atom groups between argument positions).
-/

namespace Formal.FromIL

abbrev M := Except String

def atomText : IL.Atom → Atom
  | .atom s => s
  | .sym s => s

/-- Mixop tokens: `some atom`, or `none` for an argument position. -/
def mixTokens : IL.Mixop → List (Option Atom)
  | .arg => [none]
  | .atom a => [some (atomText a)]
  | .brack l m r => some (atomText l) :: mixTokens m ++ [some (atomText r)]
  | .infix l a r => mixTokens l ++ some (atomText a) :: mixTokens r
  | .seq ms => mixTokensList ms
where
  mixTokensList : List IL.Mixop → List (Option Atom)
    | [] => []
    | m :: ms => mixTokens m ++ mixTokensList ms

/-- `atom**`: the atom groups before, between, and after the argument positions. -/
def mixop (m : IL.Mixop) : Mixop :=
  let (done, cur) := (mixTokens m).foldl
    (fun (done, cur) tok => match tok with
      | some a => (done, cur ++ [a])
      | none => (done ++ [cur], []))
    ([], [])
  done ++ [cur]

def numTyp : IL.NumTyp → NumTyp
  | .natT => .nat | .intT => .int | .ratT => .rat | .realT => .real

def num : IL.Num → M Num
  | .nat n => pure (.nat n)
  | .int i => pure (.int i)
  | .rat n d => pure (.rat ((n : ℚ) / (d : ℚ)))
  | .real s => throw s!"real literal {s} is not supported"

def unop : IL.UnOp → Unop
  | .notOp => .bool .not | .plusOp => .num .plus | .minusOp => .num .minus

def binop : IL.BinOp → Binop
  | .andOp => .bool .and | .orOp => .bool .or | .implOp => .bool .impl | .equivOp => .bool .equiv
  | .addOp => .num .add | .subOp => .num .sub | .mulOp => .num .mul
  | .divOp => .num .div | .modOp => .num .mod | .powOp => .num .pow

def cmpop : IL.CmpOp → Cmpop
  | .eqOp => .poly .eq | .neOp => .poly .ne
  | .ltOp => .num .lt | .gtOp => .num .gt | .leOp => .num .le | .geOp => .num .ge

/-- `Checked` intro forms carry `$trueqpr`; `Unchecked` ones carry no premises yet. -/
def check : IL.Check → Option QuantPrems
  | .checked => some trueqpr
  | .unchecked => none

mutual

def typ : IL.Typ → M Typ
  | .varT x as => .var x <$> args as
  | .boolT => pure (.op .bool)
  | .numT t => pure (.op (.num (numTyp t)))
  | .textT => pure (.op .text)
  | .tupT fs => .tup <$> typBinds fs
  | .iterT t it => .iter <$> typ t <*> iter it

def typBinds : List (IL.Id × IL.Typ) → M (List TypBind)
  | [] => pure []
  | (x, t) :: fs => do pure (.mk x (← typ t) :: (← typBinds fs))

def iter : IL.Iter → M Iter
  | .opt => pure .quest
  | .list => pure .star
  | .list1 => pure .plus
  | .listN e (some i) => .sup i <$> exp e
  | .listN e none => .sup "" <$> exp e

/-- The element type of an iteration source, from its note type. -/
def elemTyp : IL.Typ → M Typ
  | .iterT t _ => typ t
  | _ => throw "iteration source whose note type is not an iteration type"

def exp : IL.Exp → M Exp
  | .mk (.varE x) _ => pure (.var x)
  | .mk (.boolE b) _ => pure (.bool b)
  | .mk (.numE n) _ => .num <$> num n
  | .mk (.textE s) _ => pure (.text s)
  | .mk (.unE op _ e) _ => .un (unop op) <$> exp e
  | .mk (.binE op _ e₁ e₂) _ => .bin (binop op) <$> exp e₁ <*> exp e₂
  | .mk (.cmpE op _ e₁ e₂) _ => .cmp (cmpop op) <$> exp e₁ <*> exp e₂
  | .mk (.tupE es) _ => .tup <$> exps es
  | .mk (.projE e i) _ => (.sel · i) <$> exp e
  | .mk (.caseE m e c) note => do pure (.inj (← typ note) (mixop m) (← exp e) (check c))
  | .mk (.uncaseE e m) _ => (.acc · (.proj .root (mixop m))) <$> exp e
  | .mk (.optE none) _ => pure (.opt none)
  | .mk (.optE (some e)) _ => (.opt ∘ some) <$> exp e
  | .mk (.theE e) _ => (.acc · (.the .root)) <$> exp e
  | .mk (.strE fs c) note => do pure (.str (← typ note) (← fields fs c))
  | .mk (.dotE e a) _ => (.acc · (.dot .root (atomText a))) <$> exp e
  | .mk (.compE e₁ e₂) _ => .cat <$> exp e₁ <*> exp e₂
  | .mk (.listE es) _ => .list <$> exps es
  | .mk (.liftE e) _ => .lift <$> exp e
  | .mk (.memE e₁ e₂) _ => .mem <$> exp e₁ <*> exp e₂
  | .mk (.lenE e) _ => .len <$> exp e
  | .mk (.catE e₁ e₂) _ => .cat <$> exp e₁ <*> exp e₂
  | .mk (.idxE e₁ e₂) _ => do pure (.acc (← exp e₁) (.idx .root (← exp e₂)))
  | .mk (.sliceE e₁ e₂ e₃) _ => do pure (.acc (← exp e₁) (.slice .root (← exp e₂) (← exp e₃)))
  | .mk (.updE e₁ p e₂) _ => .upd <$> exp e₁ <*> path p <*> exp e₂
  | .mk (.extE e₁ p e₂) _ => .ext <$> exp e₁ <*> path p <*> exp e₂
  | .mk (.callE x as) _ => .call x <$> args as
  | .mk (.iterE e (.mk it xes)) _ => .iter <$> exp e <*> iter it <*> pulls xes
  | .mk (.cvtE e t₁ t₂) _ => (.cvt · (numTyp t₁) (numTyp t₂)) <$> exp e
  | .mk (.subE e t₁ t₂) _ => .sub <$> exp e <*> typ t₁ <*> typ t₂

def exps : List IL.Exp → M (List Exp)
  | [] => pure []
  | e :: es => do pure ((← exp e) :: (← exps es))

def fields : List (IL.Atom × IL.Exp) → IL.Check → M (List ExpField)
  | [], _ => pure []
  | (a, e) :: fs, c => do pure (.mk (atomText a) (← exp e) (check c) :: (← fields fs c))

/-- Decision f: every generator `(x, e)` is a pull `x : t <- e`, `t` the element type. -/
def pulls : List (IL.Id × IL.Exp) → M (List ExpPull)
  | [] => pure []
  | (x, .mk e note) :: xes => do
    pure (.mk x (← elemTyp note) (← exp (.mk e note)) :: (← pulls xes))

def path : IL.Path → M Path
  | .mk p _ => path' p

def path' : IL.Path' → M Path
  | .rootP => pure .root
  | .idxP p e => .idx <$> path p <*> exp e
  | .sliceP p e₁ e₂ => .slice <$> path p <*> exp e₁ <*> exp e₂
  | .dotP p a => (.dot · (atomText a)) <$> path p

def sym : IL.Sym → M Sym
  | .varG x as => .var x <$> args as
  | .numG n => pure (.num n)
  | .textG s => pure (.text s)
  | .epsG => pure (.seq [])
  | .seqG gs => .seq <$> syms gs
  | .altG gs => .alt <$> syms gs
  | .rangeG g₁ g₂ => .range <$> sym g₁ <*> sym g₂
  | .iterG g (.mk it xes) => .iter <$> sym g <*> iter it <*> pulls xes
  | .attrG e g => .attr <$> exp e <*> sym g

def syms : List IL.Sym → M (List Sym)
  | [] => pure []
  | g :: gs => do pure ((← sym g) :: (← syms gs))

def arg : IL.Arg → M Arg
  | .expA e => .exp <$> exp e
  | .typA t => .typ <$> typ t
  | .defA x => pure (.fun_ x)
  | .gramA g => .gram <$> sym g

def args : List IL.Arg → M (List Arg)
  | [] => pure []
  | a :: as => do pure ((← arg a) :: (← args as))

def param : IL.Param → M Param
  | .expP x t => .exp x <$> typ t
  | .typP x => pure (.typ x)
  | .defP x ps t => .fun_ x <$> params ps <*> typ t
  | .gramP x ps t => .gram x <$> params ps <*> typ t

def params : List IL.Param → M (List Param)
  | [] => pure []
  | p :: ps => do pure ((← param p) :: (← params ps))

def prem : IL.Prem → M Prem
  | .rulePr x as _ e _ => .rel x <$> args as <*> exp e
  | .ifPr e _ => .if_ <$> exp e
  | .letPr qs e₁ e₂ _ => .let_ <$> params qs <*> exp e₁ <*> exp e₂
  | .elsePr _ => pure .else_
  | .iterPr p (.mk it xes) _ => do pure (.iter (← prem p) (← iter it) (← pulls xes) [])

def prems : List IL.Prem → M (List Prem)
  | [] => pure []
  | p :: ps => do pure ((← prem p) :: (← prems ps))

end

def typField : IL.TypField → M TypField
  | .mk a t qs prs _ => do pure (.mk (atomText a) (.mk (← typ t) (.mk (← params qs) (← prems prs))))

def typCase : IL.TypCase → M TypCase
  | .mk m t qs prs _ => do pure (.mk (mixop m) (.mk (← typ t) (.mk (← params qs) (← prems prs))))

def defTyp : IL.DefTyp → M DefTyp
  | .aliasT t => .alias_ <$> typ t
  | .structT fs => .struct <$> fs.mapM typField
  | .variantT cs => .variant <$> cs.mapM typCase

def inst : IL.Inst → M Inst
  | .instD qs as dt _ => .mk <$> params qs <*> args as <*> defTyp dt

def rule : IL.Rule → M Rul
  | .ruleD _ qs _ e prs _ => do pure (.mk (← params qs) (.mk (← exp e) (← prems prs)))

def clause : IL.Clause → M Clause
  | .defD qs as e prs _ => do pure (.mk (← params qs) (← args as) (.mk (← exp e) (← prems prs)))

def prod : IL.Prod → M Prod
  | .prodD qs g e prs _ => do pure (.mk (← params qs) (← sym g) (.mk (← exp e) (← prems prs)))

/-! ### `otherwise` in rules

`Language.md`: `otherwise` is "the negation of all premises previously used for the same
left-hand side". The formal IL cannot negate a rule (its quantifiers are existential), so
the negation is a definition without clauses, whose results the oracle fixes
(`Goal.ILOracle.otherwise`). The translator does the same with its `...-enabled` operators
where it cannot write the negation directly (`reld.ml`). -/

def otherwiseId (x : Id) (k : ℕ) : Id := x ++ "/otherwise-" ++ toString k

/-- The input positions of a relation `x: in ~> out`: those left of the infix atom. -/
def inputCount : IL.Mixop → Option ℕ
  | .infix l _ _ => some ((mixTokens l).count none)
  | _ => none

mutual
def hasElse : Prem → Bool
  | .else_ => true
  | .iter p _ _ _ => hasElse p
  | .not p => hasElse p
  | _ => false
end

def takeIn (n : ℕ) : Exp → M Exp
  | .tup es => pure (.tup (es.take n))
  | _ => throw "relation conclusion is not a tuple"

def takeInTyp (n : ℕ) : Typ → M Typ
  | .tup tbs => pure (.tup (tbs.take n))
  | _ => throw "relation type is not a tuple"

/-- Expand `ELSE` in rule `k`. -/
def expandRule (x : Id) (n k : ℕ) : Rul → M Rul
  | .mk qs (.mk e prs) => do
    let i ← takeIn n e
    let prs := prs.map fun
      | .else_ => .if_ (.call (otherwiseId x k) [.exp i])
      | p => p
    if prs.any hasElse then throw "nested otherwise"
    pure (.mk qs (.mk e prs))

/-- The rule restricted to its inputs: it holds where the rule applies. -/
def appliesRule (n : ℕ) : Rul → M Rul
  | .mk qs (.mk e prs) => do pure (.mk qs (.mk (← takeIn n e) prs))

/-- A relation declaration without `ELSE`: for each rule `k` with `otherwise`, the relation
`x/otherwise-k` of the earlier rules on the inputs and the definition that negates it. -/
def expandElse (x : Id) (ps : List Param) (n? : Option ℕ) (t : Typ) (ruls : List Rul) : M Dec := do
  let elses := ruls.zipIdx.filter fun (.mk _ (.mk _ prs), _) => prs.any hasElse
  if elses.isEmpty then pure (.rel x ps t ruls) else
  let some n := n? | throw s!"{x}: otherwise in a relation without inputs"
  unless ps.isEmpty do throw s!"{x}: otherwise in a relation with parameters"
  let ruls ← ruls.zipIdx.mapM fun (r, k) => expandRule x n k r
  let ti ← takeInTyp n t
  let aux ← elses.mapM fun (_, k) => do
    let before ← (ruls.take k).mapM (appliesRule n)
    pure [.rel (otherwiseId x k) [] ti before,
          .fun_ (otherwiseId x k) [.exp "_" ti] (.op .bool) []]
  pure (.rec_ (aux.flatten ++ [.rel x ps t ruls]))

/-- A definition; `HintD` gives `none` (decision h). -/
def dec : IL.Def → M (Option Dec)
  | .typD x ps insts _ => do pure (some (.typ x (← params ps) (← insts.mapM inst)))
  | .relD x ps m t rules _ => do
    pure (some (← expandElse x (← params ps) (inputCount m) (← typ t) (← rules.mapM rule)))
  | .decD x ps t cls _ => do pure (some (.fun_ x (← params ps) (← typ t) (← cls.mapM clause)))
  | .gramD x ps t prods _ => do pure (some (.gram x (← params ps) (← typ t) (← prods.mapM prod)))
  | .recD ds _ => do pure (some (.rec_ (← decs ds)))
  | .hintD _ _ => pure none
where
  decs : List IL.Def → M (List Dec)
    | [] => pure []
    | d :: ds => do
      let rest ← decs ds
      match ← dec d with
      | some d' => pure (d' :: rest)
      | none => pure rest

def script (s : IL.Script) : M Script := dec.decs s

/-- The store a script declares: what `Ok_dec`/`Ok_decs` add to the environment
(`REC` groups are flattened). -/
def storeOf : Script → Store
  | [] => {}
  | .typ x ps insts :: ds => { typ := [(x, ⟨ps, insts⟩)] } ++ storeOf ds
  | .rel x ps t ruls :: ds => { rel := [(x, ⟨ps, t, ruls⟩)] } ++ storeOf ds
  | .fun_ x ps t cls :: ds => { fun_ := [(x, ⟨ps, t, cls⟩)] } ++ storeOf ds
  | .gram x ps t prods :: ds => { gram := [(x, ⟨ps, t, prods⟩)] } ++ storeOf ds
  | .rec_ inner :: ds => storeOf inner ++ storeOf ds

end Formal.FromIL
