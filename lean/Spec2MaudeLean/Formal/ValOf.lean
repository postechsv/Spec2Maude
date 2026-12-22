import Spec2MaudeLean.Formal.Subst

namespace Goal

open Formal

/-! ## Values of a type -/

def isExpParam : Param → Bool | .exp .. => true | _ => false

/-- The values of a type, read off the declarations of the store `S` (types without type
parameters, built-in types, tuples, iterations). Expression arguments are
ignored: a type family has the values of all its instances, and `uN(32)` and `uN(64)` have the same `ValOf`-values, a superset of the real ones, so
totality (`EncOk.total`) says more than needed. Like `Ok_exp`,
case premises are not checked (`Ok_exp/INJ` checks only the value's own `quantprems`).
`Ok_exp` itself is not used: relating it to the declared cases goes through `Ok_exp/conv`
(`Eq_typ`, a common reduct), which would need confluence of formal type reduction. -/
inductive ValOf (S : Store) : Typ → Exp → Prop where
  | nat (n : ℕ) : ValOf S (.op (.num .nat)) (.num (.nat n))
  | int (i : ℤ) : ValOf S (.op (.num .int)) (.num (.int i))
  | rat (q : ℚ) : ValOf S (.op (.num .rat)) (.num (.rat q))
  | real (r : ℝ) : ValOf S (.op (.num .real)) (.num (.real r))
  | bool (b : Bool) : ValOf S (.op .bool) (.bool b)
  | text (s : String) : ValOf S (.op .text) (.text s)
  | list {t : Typ} {vs : List Exp} (h : ∀ v ∈ vs, ValOf S t v) : ValOf S (.iter t .star) (.list vs)
  | plus {t : Typ} {vs : List Exp} (hn : vs ≠ []) (h : ∀ v ∈ vs, ValOf S t v) :
      ValOf S (.iter t .plus) (.list vs)
  | sup {t : Typ} {vs : List Exp} (y : Id) (e : Exp) (h : ∀ v ∈ vs, ValOf S t v) :
      ValOf S (.iter t (.sup y e)) (.list vs)
  | opt {t : Typ} {o : Option Exp} (h : ∀ v ∈ o, ValOf S t v) : ValOf S (.iter t .quest) (.opt o)
  | tup {tbs : List TypBind} {vs : List Exp} (hl : vs.length = tbs.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < tbs.length), ValOf S tbs[i].t vs[i]) :
      ValOf S (.tup tbs) (.tup vs)
  | syn {x : Id} {as : List Arg} {ps : List Param} {insts : List Inst} {qs : List Param} {ias : List Arg} {t : Typ} {v : Exp}
      (hx : lookupTyp S x = some ⟨ps, insts⟩) (hp : ps.all isExpParam = true) (hi : .mk qs ias (.alias_ t) ∈ insts)
      (h : ValOf S t v) : ValOf S (.var x as) v
  | inj {x : Id} {as : List Arg} {ps : List Param} {insts : List Inst} {qs : List Param} {ias : List Arg} {tcs : List TypCase} {m : Mixop} {t' : Typ} {qp : QuantPrems} {e : Exp} (t : Typ)
      (hx : lookupTyp S x = some ⟨ps, insts⟩)
      (hp : ps.all isExpParam = true) (hi : .mk qs ias (.variant tcs) ∈ insts) (hm : .mk m (.mk t' qp) ∈ tcs)
      (h : ValOf S t' e) : ValOf S (.var x as) (.inj t m e (some trueqpr))
  | str {x : Id} {as : List Arg} {ps : List Param} {insts : List Inst} {qs : List Param} {ias : List Arg} {tfs : List TypField} {efs : List ExpField} (t : Typ)
      (hx : lookupTyp S x = some ⟨ps, insts⟩)
      (hp : ps.all isExpParam = true) (hi : .mk qs ias (.struct tfs) ∈ insts) (hl : efs.length = tfs.length)
      (ha : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length),
        efs[i].a = tfs[i].a ∧ efs[i].qp = some trueqpr)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), ValOf S tfs[i].tp.t efs[i].e) :
      ValOf S (.var x as) (.str t efs)

end Goal
