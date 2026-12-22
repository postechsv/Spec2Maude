import Spec2MaudeLean.Formal.Semantics

/-!
# Well-typed values

`WT S τ v`: the value `v` has type `τ`, and the side conditions of its cases hold (`uN(32)` holds
numbers below `2^32`). The type of a component may depend on the components before it
(`tupCons`), so `WT` of the tuple of the parameters says that the arguments of a definition fit
together: `$unop_(I32, ABS, v)` is excluded, because `ABS` is not an `unop_(I32)`.
-/

namespace RuleTr

open Formal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The side conditions reduce to true. -/
def QRed (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : QuantPrems → QuantPrems → Prop :=
  Relation.ReflTransGen fun a b => Holds Fresh Bi (.stepQuantprems S a (some b))

/-- `v` is a value of type `τ` whose side conditions hold. -/
inductive WT (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Typ → Exp → Prop
  | nat (n : ℕ) : WT Fresh Bi S natT (.num (.nat n))
  | int (i : ℤ) : WT Fresh Bi S (.op (.num .int)) (.num (.int i))
  | bool (b : Bool) : WT Fresh Bi S boolT (.bool b)
  | text (s : String) : WT Fresh Bi S (.op .text) (.text s)
  | list (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (h : ∀ v ∈ vs, WT Fresh Bi S t v) :
      WT Fresh Bi S (.iter t .star) (.list vs)
  | none (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) : WT Fresh Bi S (.iter t .quest) (.opt none)
  | some (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (h : WT Fresh Bi S t v) :
      WT Fresh Bi S (.iter t .quest) (.opt (some v))
  | tupNil : WT Fresh Bi S (.tup []) (.tup [])
  | tupCons (h₁ : WT Fresh Bi S t₁ v₁) (hs : SubstR Fresh (.typ { exp := [(x₁, v₁)] } (.tup tbs) t'))
      (h₂ : WT Fresh Bi S t' (.tup vs)) : WT Fresh Bi S (.tup (.mk x₁ t₁ :: tbs)) (.tup (v₁ :: vs))
  | inj {t : Typ} {tcs : List TypCase} {m : Mixop} {t' : Typ} {qp : QuantPrems} {v : Exp} {qp' : QuantPrems}
      (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (hx : Holds Fresh Bi (.expandTyp S t (.variant tcs)))
      (hm : .mk m (.mk t' qp) ∈ tcs) (h : WT Fresh Bi S t' v)
      (hs : SubstR Fresh (.quantprems (tupsubst v t') qp qp')) (hq : QRed Fresh Bi S qp' trueqpr) :
      WT Fresh Bi S t (.inj t m v (some trueqpr))
  | str {efs : List ExpField} {tfs : List TypField}
      (ht : Holds Fresh Bi (.okTyp (storeenv S) t)) (hx : Holds Fresh Bi (.expandTyp S t (.struct tfs)))
      (hl : efs.length = tfs.length)
      (ha : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), efs[i].a = tfs[i].a ∧ efs[i].qp = some trueqpr)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), WT Fresh Bi S tfs[i].tp.t efs[i].e) :
      WT Fresh Bi S t (.str t efs)
  | conv (ht : Holds Fresh Bi (.okTyp (storeenv S) (.var x as)))
      (hr : Holds Fresh Bi (.reduceTyp S (.var x as) (some t'))) (h : WT Fresh Bi S t' v) : WT Fresh Bi S (.var x as) v

end RuleTr
