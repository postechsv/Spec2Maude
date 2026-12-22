import Mathlib.Basic.Real.Basic

/-!
# Formal IL syntax (`upstream/il-semantics/1-syntax.spectec`)

One Lean constructor per upstream constructor, in upstream order. Upstream `X*` is
`List X` and `X?` is `Option X`. Upstream `val` is not a separate type: rules use
`val` for an expression that is a value, so values are the expressions satisfying
`IsVal` (with the upstream side condition `quantprems? = $trueqpr` on `INJ`/`STR`).
-/

namespace Formal

abbrev Id := String
abbrev Atom := String
/-- `mixop = atom**`: the atom groups between the argument positions. -/
abbrev Mixop := List (List Atom)

inductive NumTyp where
  | nat | int | rat | real

inductive OpTyp where
  | bool | text
  | num (nt : NumTyp)

inductive Num where
  | nat (n : ℕ)
  | int (i : ℤ)
  | rat (q : ℚ)
  | real (r : ℝ)

inductive BoolUnop where
  | not
inductive BoolBinop where
  | and | or | impl | equiv
inductive NumUnop where
  | plus | minus
inductive NumBinop where
  | add | sub | mul | div | mod | pow
inductive NumCmpop where
  | lt | gt | le | ge
inductive PolyCmpop where
  | eq | ne

inductive Unop where
  | bool (op : BoolUnop)
  | num (op : NumUnop)
inductive Binop where
  | bool (op : BoolBinop)
  | num (op : NumBinop)
inductive Cmpop where
  | poly (op : PolyCmpop)
  | num (op : NumCmpop)

mutual

inductive Typ where
  | op (t : OpTyp)
  | tup (tbs : List TypBind)
  | iter (t : Typ) (it : Iter)
  | var (x : Id) (as : List Arg)
  | match_ (x : Id) (as : List Arg) (insts : List Inst)

inductive DefTyp where
  | alias_ (t : Typ)
  | struct (tfs : List TypField)
  | variant (tcs : List TypCase)

/-- `typbind = id : typ`. -/
inductive TypBind where
  | mk (x : Id) (t : Typ)

/-- `typfield = atom : typprems`. -/
inductive TypField where
  | mk (a : Atom) (tp : TypPrems)

/-- `typcase = mixop : typprems`. -/
inductive TypCase where
  | mk (m : Mixop) (tp : TypPrems)

/-- `typprems = typ - quantprems`. -/
inductive TypPrems where
  | mk (t : Typ) (qp : QuantPrems)

/-- `quantprems = {quant*} prem*`. -/
inductive QuantPrems where
  | mk (qs : List Param) (prs : List Prem)

inductive Iter where
  | quest | star | plus
  | sup (x : Id) (e : Exp)

inductive Exp where
  | num (n : Num)
  | var (x : Id)
  | bool (b : Bool)
  | text (t : String)
  | un (op : Unop) (e : Exp)
  | bin (op : Binop) (e₁ e₂ : Exp)
  | cmp (op : Cmpop) (e₁ e₂ : Exp)
  | tup (es : List Exp)
  | inj (t : Typ) (m : Mixop) (e : Exp) (qp : Option QuantPrems)
  | opt (e : Option Exp)
  | list (es : List Exp)
  | lift (e : Exp)
  | str (t : Typ) (efs : List ExpField)
  | sel (e : Exp) (n : ℕ)
  | len (e : Exp)
  | mem (e₁ e₂ : Exp)
  | cat (e₁ e₂ : Exp)
  | acc (e : Exp) (p : Path)
  | upd (e₁ : Exp) (p : Path) (e₂ : Exp)
  | ext (e₁ : Exp) (p : Path) (e₂ : Exp)
  | call (x : Id) (as : List Arg)
  | iter (e : Exp) (it : Iter) (eps : List ExpPull)
  | cvt (e : Exp) (nt₁ nt₂ : NumTyp)
  | sub (e : Exp) (t₁ t₂ : Typ)
  | match_ (as : List Arg) (cls : List Clause)

/-- `expfield = atom = exp - quantprems?`. -/
inductive ExpField where
  | mk (a : Atom) (e : Exp) (qp : Option QuantPrems)

/-- `exppull = id : typ <- exp`. -/
inductive ExpPull where
  | mk (x : Id) (t : Typ) (e : Exp)

/-- `exppush = exp -> id : typ`. -/
inductive ExpPush where
  | mk (e : Exp) (x : Id) (t : Typ)

/-- `expprems = exp - prem*`. -/
inductive ExpPrems where
  | mk (e : Exp) (prs : List Prem)

inductive Path where
  | root
  | the (p : Path)
  | idx (p : Path) (e : Exp)
  | slice (p : Path) (e₁ e₂ : Exp)
  | dot (p : Path) (a : Atom)
  | proj (p : Path) (m : Mixop)

inductive Sym where
  | var (x : Id) (as : List Arg)
  | num (n : ℕ)
  | text (t : String)
  | seq (gs : List Sym)
  | alt (gs : List Sym)
  | range (g₁ g₂ : Sym)
  | iter (g : Sym) (it : Iter) (eps : List ExpPull)
  | attr (e : Exp) (g : Sym)

inductive Arg where
  | typ (t : Typ)
  | exp (e : Exp)
  | fun_ (x : Id)
  | gram (g : Sym)

inductive Param where
  | typ (x : Id)
  | exp (x : Id) (t : Typ)
  | fun_ (x : Id) (ps : List Param) (t : Typ)
  | gram (x : Id) (ps : List Param) (t : Typ)

inductive Prem where
  | rel (x : Id) (as : List Arg) (e : Exp)
  | if_ (e : Exp)
  | else_
  | not (pr : Prem)
  | let_ (qs : List Param) (e₁ e₂ : Exp)
  | iter (pr : Prem) (it : Iter) (eps : List ExpPull) (eqs : List ExpPush)

/-- `inst = INST {quant*} arg* => deftyp`. -/
inductive Inst where
  | mk (qs : List Param) (as : List Arg) (dt : DefTyp)

/-- `clause = CLAUSE {quant*} arg* => expprems`. -/
inductive Clause where
  | mk (qs : List Param) (as : List Arg) (epr : ExpPrems)

end

abbrev Quant := Param

/-- `rul = RULE {quant*} expprems`. -/
inductive Rul where
  | mk (qs : List Param) (epr : ExpPrems)

/-- `prod = PROD {quant*} sym => expprems`. -/
inductive Prod where
  | mk (qs : List Param) (g : Sym) (epr : ExpPrems)

inductive Dec where
  | typ (x : Id) (ps : List Param) (insts : List Inst)
  | rel (x : Id) (ps : List Param) (t : Typ) (ruls : List Rul)
  | fun_ (x : Id) (ps : List Param) (t : Typ) (cls : List Clause)
  | gram (x : Id) (ps : List Param) (t : Typ) (prods : List Prod)
  | rec_ (ds : List Dec)

abbrev Script := List Dec

/-- `$trueqpr = {eps} eps` (`1-syntax`). -/
def trueqpr : QuantPrems := .mk [] []

/-! Field accessors for the single-constructor syntax (used to state iterated premises). -/

def TypBind.x : TypBind → Id | .mk x _ => x
def TypBind.t : TypBind → Typ | .mk _ t => t
def TypPrems.t : TypPrems → Typ | .mk t _ => t
def TypPrems.qp : TypPrems → QuantPrems | .mk _ qp => qp
def TypField.a : TypField → Atom | .mk a _ => a
def TypField.tp : TypField → TypPrems | .mk _ tp => tp
def TypCase.m : TypCase → Mixop | .mk m _ => m
def TypCase.tp : TypCase → TypPrems | .mk _ tp => tp
def ExpPull.x : ExpPull → Id | .mk x _ _ => x
def ExpPull.t : ExpPull → Typ | .mk _ t _ => t
def ExpPull.e : ExpPull → Exp | .mk _ _ e => e
def ExpPush.e : ExpPush → Exp | .mk e _ _ => e
def ExpPush.x : ExpPush → Id | .mk _ x _ => x
def ExpPush.t : ExpPush → Typ | .mk _ _ t => t
def ExpField.a : ExpField → Atom | .mk a _ _ => a
def ExpField.e : ExpField → Exp | .mk _ e _ => e
def ExpField.qp : ExpField → Option QuantPrems | .mk _ _ qp => qp

/-- Upstream `val`: `num`, `BOOL`, `TEXT`, `TUP val*`, `INJ typ mixop val - quantprems?`
(if `quantprems? = $trueqpr`), `OPT val?`, `LIST val*`, `STR typ valfield*`. -/
inductive IsVal : Exp → Prop where
  | num (n : Num) : IsVal (.num n)
  | bool (b : Bool) : IsVal (.bool b)
  | text (t : String) : IsVal (.text t)
  | tup (vs : List Exp) (h : ∀ v ∈ vs, IsVal v) : IsVal (.tup vs)
  | inj (t : Typ) (m : Mixop) (v : Exp) (h : IsVal v) : IsVal (.inj t m v (some trueqpr))
  | opt (v : Option Exp) (h : ∀ x ∈ v, IsVal x) : IsVal (.opt v)
  | list (vs : List Exp) (h : ∀ v ∈ vs, IsVal v) : IsVal (.list vs)
  | str (t : Typ) (fs : List ExpField)
      (hq : ∀ f ∈ fs, f.qp = some trueqpr) (hv : ∀ f ∈ fs, IsVal f.e) : IsVal (.str t fs)

/-- Two values that differ at most in the type annotations of `INJ` and `STR` (GAP G5).
Formal reduction rewrites annotations (`Step_exp/INJ-ctx1`, `STR-ctx1`), so one IL value has
several annotated forms. SpecTec's own AST keeps the type of a constructor or record value
outside the value (`CaseE (mixop, exp, check)` with the type in the note, `lib/il/ast.ml`),
and its equality ignores it (`Eq.eq_exp`, `lib/il/eq.ml`); upstream's value comparisons
(`CMP-EQ`, `MEM`, `Step_expmatch_plain`) are therefore read up to `SameVal`. -/
inductive SameVal : Exp → Exp → Prop where
  | num (n : Num) : SameVal (.num n) (.num n)
  | bool (b : Bool) : SameVal (.bool b) (.bool b)
  | text (s : String) : SameVal (.text s) (.text s)
  | tup {vs ws : List Exp} (hl : vs.length = ws.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), SameVal vs[i] ws[i]) :
      SameVal (.tup vs) (.tup ws)
  | inj {e e' : Exp} (t t' : Typ) (m : Mixop) (qp : Option QuantPrems) (h : SameVal e e') :
      SameVal (.inj t m e qp) (.inj t' m e' qp)
  | none : SameVal (.opt none) (.opt none)
  | some {e e' : Exp} (h : SameVal e e') : SameVal (.opt (some e)) (.opt (some e'))
  | list {vs ws : List Exp} (hl : vs.length = ws.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), SameVal vs[i] ws[i]) :
      SameVal (.list vs) (.list ws)
  | str {fs gs : List ExpField} (t t' : Typ) (hl : fs.length = gs.length)
      (ha : ∀ i (h₁ : i < fs.length) (h₂ : i < gs.length), fs[i].a = gs[i].a ∧ fs[i].qp = gs[i].qp)
      (h : ∀ i (h₁ : i < fs.length) (h₂ : i < gs.length), SameVal fs[i].e gs[i].e) :
      SameVal (.str t fs) (.str t' gs)

/-- Equal arguments: values up to annotations, and equal types, functions and symbols. -/
def SameArg : Arg → Arg → Prop
  | .exp v, .exp w => IsVal v ∧ IsVal w ∧ SameVal v w
  | a, b => a = b


end Formal
