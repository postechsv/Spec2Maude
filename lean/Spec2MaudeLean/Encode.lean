import Spec2MaudeLean.Goal
import Spec2MaudeLean.Maude.Obs

/-!
# The value encoding (step 8 of `PLAN.md`)

How the translator represents IL values as Maude terms (`translator/term.ml`
`translate_value`/`native_exp`, `iter.ml` `sequence`/`coerce`/`as_sequence_element`,
`typd.ml`), written as a typed relation `Enc R mo τ v t` over a representation table `R` that
`check` computes from the IL declarations and the Maude module:

| IL value of type `τ` | Maude term |
|---|---|
| `nat` `n` | `0`, `s_(0)`, `s_^n(0)` |
| `bool` `b` | `#_(true)`, `#_(false)` |
| `τ*`, `τ+` list `v₁ … vₙ` | `nil`, `e₁`, `__(e₁, …, eₙ)` (elements `eᵢ` below) |
| `τ?` | `nil`, `_?(e)` |
| tuple `(v₁, …, vₙ)` | `tuple(nil)`, `tuple(e₁)`, `tuple(__(e₁, …, eₙ))` |
| alias `x = τ` | as `τ` |
| case `C(v₁, …, vₙ)` of a variant | `C`, `C(t₁, …, tₙ)` (own representations) |
| case `%(v)` (the only case) | as `v` |
| record `{A₁ v₁, …}` | `{_}(EMPTY)`, `{_}(field('A₁, f₁))`, `{_}(_;_(field('A₁, f₁), …))` |

An element `eᵢ` is `seq(t)` for a sequence type, `#_(t)` for a native (`Nat`) type, and `t`
otherwise; a record field `fᵢ` is `#_(t)` for a native type and `t` otherwise.

The facts `check` needs (`EncOk`): the encoding ignores type annotations and is functional
(`enc_det`), injective modulo the axioms (`enc_inj`, through the normal form `obs` of
`Maude/Obs.lean`), canonical (`enc_canonical`: no equation head occurs in a value), and total
on the declared values of the covered types (`enc_total`).
-/

namespace Encode

open Formal Maude Goal

/-! ## Representation table -/

/-- How a variant case is represented. -/
inductive Case where
  /-- `op(args)`, or the constant `op.sort` without arguments; `tupled`: the payload type is
      a tuple whose components are the arguments (otherwise the payload is the one argument). -/
  | ctor (m : Mixop) (op sort : Name) (args : List Typ) (tupled : Bool)
  /-- A `%` case `%(t)`: the payload `(v)` is represented as `v`. -/
  | transp (m : Mixop) (t : Typ)

def Case.m : Case → Mixop
  | .ctor m .. => m
  | .transp m _ => m

inductive Shape where
  | syn (t : Typ)
  | variant (cs : List Case)
  | struct (fs : List (Atom × Typ))

/-- Representation class of a type: Maude `Nat`, a sequence (`SpectecTerminals`), or one
`SpectecTerminal`. Decides the wrapping of elements and fields. -/
inductive Cls where
  | native | seq | other
  deriving DecidableEq

structure Rep where
  shapes : List (Id × Shape)
  cls : List (Id × Cls)
  /-- The empty sequence (`nil`). -/
  nilT : Term
  /-- The empty record field list (`EMPTY`). -/
  emptyT : Term

def Rep.shape (R : Rep) (x : Id) : Option Shape := lookup R.shapes x

def Rep.clsOf (R : Rep) : Typ → Cls
  | .op (.num .nat) => .native
  | .iter _ _ => .seq
  | .var x [] => (lookup R.cls x).getD .other
  | _ => .other

/-! ## Terms -/

def boolTerm (b : Bool) : Term := .app "#_" [.const (if b then "true" else "false") "Bool"]

/-- A sequence (`Iter.sequence`, flattened as Maude metarepresents `assoc` operators). -/
def seqT (R : Rep) (ts : List Term) : Term :=
  match ts with
  | [] => R.nilT
  | [t] => t
  | ts => .app "__" ts

def fieldsT (R : Rep) (ts : List Term) : Term :=
  match ts with
  | [] => R.emptyT
  | [t] => t
  | ts => .app "_;_" ts

def ctorT (op sort : Name) : List Term → Term
  | [] => .const op sort
  | ts => .app op ts

def qid (a : Atom) : Term := .const ("'" ++ a) "Qid"

def fieldT (a : Atom) (t : Term) : Term := .app "field" [qid a, t]

/-! ## The encoding -/

inductive Mode where
  | own | elem | field

/-- `Enc R mo τ v t`: the value `v` of type `τ` is represented by `t`, in position `mo`
(own sort, sequence element, record field). -/
inductive Enc (R : Rep) : Mode → Typ → Exp → Term → Prop where
  | nat (n : ℕ) : Enc R .own natT (.num (.nat n)) (natLit n)
  | bool (b : Bool) : Enc R .own boolT (.bool b) (boolTerm b)
  | list {t : Typ} {vs : List Exp} {ts : List Term} (hl : vs.length = ts.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem t vs[i] ts[i]) :
      Enc R .own (.iter t .star) (.list vs) (seqT R ts)
  | plus {t : Typ} {vs : List Exp} {ts : List Term} (hn : vs ≠ []) (hl : vs.length = ts.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem t vs[i] ts[i]) :
      Enc R .own (.iter t .plus) (.list vs) (seqT R ts)
  | none {t : Typ} : Enc R .own (.iter t .quest) (.opt none) R.nilT
  | some {t : Typ} {v : Exp} {u : Term} (h : Enc R .elem t v u) :
      Enc R .own (.iter t .quest) (.opt (some v)) (.app "_?" [u])
  | tup {tbs : List TypBind} {vs : List Exp} {ts : List Term} (hl₁ : vs.length = tbs.length)
      (hl₂ : vs.length = ts.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < tbs.length) (h₃ : i < ts.length),
        Enc R .elem tbs[i].t vs[i] ts[i]) :
      Enc R .own (.tup tbs) (.tup vs) (.app "tuple" [seqT R ts])
  | syn {x : Id} {t : Typ} {v : Exp} {u : Term} (hx : R.shape x = some (.syn t))
      (h : Enc R .own t v u) : Enc R .own (.var x []) v u
  | ctor {x : Id} {cs : List Case} {m : Mixop} {op srt : Name} {args : List Typ} {tupled : Bool}
      {e : Exp} {es : List Exp} {ts : List Term} (t : Typ)
      (hx : R.shape x = some (.variant cs)) (hc : .ctor m op srt args tupled ∈ cs)
      (he : (tupled = true ∧ e = .tup es) ∨ (tupled = false ∧ es = [e]))
      (hl₁ : es.length = args.length) (hl₂ : es.length = ts.length)
      (h : ∀ i (h₁ : i < es.length) (h₂ : i < args.length) (h₃ : i < ts.length),
        Enc R .own args[i] es[i] ts[i]) :
      Enc R .own (.var x []) (.inj t m e (some trueqpr)) (ctorT op srt ts)
  | transp {x : Id} {cs : List Case} {m : Mixop} {t' : Typ} {v : Exp} {u : Term} (t : Typ)
      (hx : R.shape x = some (.variant cs)) (hc : .transp m t' ∈ cs) (h : Enc R .own t' v u) :
      Enc R .own (.var x []) (.inj t m (.tup [v]) (some trueqpr)) u
  | str {x : Id} {fs : List (Atom × Typ)} {efs : List ExpField} {ts : List Term} (t : Typ)
      (hx : R.shape x = some (.struct fs)) (hl₁ : efs.length = fs.length)
      (hl₂ : efs.length = ts.length)
      (ha : ∀ i (h₁ : i < efs.length) (h₂ : i < fs.length),
        efs[i].a = fs[i].1 ∧ efs[i].qp = some trueqpr)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < fs.length) (h₃ : i < ts.length),
        Enc R .field fs[i].2 efs[i].e ts[i]) :
      Enc R .own (.var x []) (.str t efs)
        (.app "{_}" [fieldsT R (List.zipWith fieldT (fs.map (·.1)) ts)])
  | elemSeq {t : Typ} {v : Exp} {u : Term} (hc : R.clsOf t = .seq) (h : Enc R .own t v u) :
      Enc R .elem t v (.app "seq" [u])
  | elemNat {t : Typ} {v : Exp} {u : Term} (hc : R.clsOf t = .native) (h : Enc R .own t v u) :
      Enc R .elem t v (.app "#_" [u])
  | elemOther {t : Typ} {v : Exp} {u : Term} (hc : R.clsOf t = .other) (h : Enc R .own t v u) :
      Enc R .elem t v u
  | fieldNat {t : Typ} {v : Exp} {u : Term} (hc : R.clsOf t = .native) (h : Enc R .own t v u) :
      Enc R .field t v (.app "#_" [u])
  | fieldOther {t : Typ} {v : Exp} {u : Term} (hc : R.clsOf t ≠ .native) (h : Enc R .own t v u) :
      Enc R .field t v u

/-! ## Only values are encoded -/

theorem enc_val {R : Rep} {mo τ v t} (h : Enc R mo τ v t) : IsVal v := by
  induction h with
  | nat n => exact .num _
  | bool b => exact .bool _
  | list hl _ ih | plus _ hl _ ih =>
    refine .list _ fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih i hi (hl ▸ hi)
  | none => exact .opt _ (by simp)
  | some _ ih => exact .opt _ (by simpa using ih)
  | tup hl₁ hl₂ _ ih =>
    refine .tup _ fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih i hi (hl₁ ▸ hi) (hl₂ ▸ hi)
  | syn _ _ ih => exact ih
  | ctor t _ _ he hl₁ hl₂ _ ih =>
    refine .inj _ _ _ ?_
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine .tup _ fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ih i hi (hl₁ ▸ hi) (hl₂ ▸ hi)
    · exact ih 0 (by simp) (by simp at hl₁; omega) (by simp at hl₂; omega)
  | transp t _ _ _ ih => exact .inj _ _ _ (.tup _ (by simpa using ih))
  | str t _ hl₁ hl₂ ha _ ih =>
    refine .str _ _ (fun f hf => ?_) (fun f hf => ?_)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact (ha i hi (hl₁ ▸ hi)).2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact ih i hi (hl₁ ▸ hi) (hl₂ ▸ hi)
  | elemSeq _ _ ih | elemNat _ _ ih | elemOther _ _ ih | fieldNat _ _ ih | fieldOther _ _ ih => exact ih

/-! ## Well-formed tables -/

/-- The class table agrees with the shapes. -/
def ClassOk (R : Rep) : Prop :=
  ∀ x sh, R.shape x = some sh →
    match sh with
    | .syn t => R.clsOf (.var x []) = R.clsOf t
    | .variant cs => (∀ m t, Case.transp m t ∈ cs → R.clsOf (.var x []) = R.clsOf t) ∧
        ((∀ c ∈ cs, ∃ m op srt args tp, c = .ctor m op srt args tp) → R.clsOf (.var x []) = .other)
    | .struct _ => R.clsOf (.var x []) = .other

structure RepWF (R : Rep) : Prop where
  /-- The cases of a variant have different mixops. -/
  caseUniq : ∀ x cs, R.shape x = some (.variant cs) → ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁.m = c₂.m → c₁ = c₂
  /-- ... and different operators. -/
  opUniq : ∀ x cs, R.shape x = some (.variant cs) →
    ∀ m₁ op srt₁ a₁ t₁ m₂ srt₂ a₂ t₂, Case.ctor m₁ op srt₁ a₁ t₁ ∈ cs → Case.ctor m₂ op srt₂ a₂ t₂ ∈ cs →
      m₁ = m₂
  /-- A `%` case is the only case of its variant. -/
  transpOnly : ∀ x cs, R.shape x = some (.variant cs) → ∀ m t, Case.transp m t ∈ cs → cs = [.transp m t]
  /-- The fields of a record have different atoms. -/
  atoms : ∀ x fs, R.shape x = some (.struct fs) → (fs.map (·.1)).Nodup
  cls : ClassOk R

/-! ## The encoding is functional and ignores annotations -/

theorem ctorT_eq {op srt : Name} {ts ts' : List Term} (h : ts = ts') : ctorT op srt ts = ctorT op srt ts' := by
  rw [h]

theorem list_eq_of {α : Type} {xs ys : List α} (hl : xs.length = ys.length)
    (h : ∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), xs[i] = ys[i]) : xs = ys :=
  List.ext_getElem hl (fun i h₁ h₂ => h i h₁ h₂)

theorem enc_det {R : Rep} (hR : RepWF R) {mo τ v t} (h : Enc R mo τ v t) :
    ∀ {v' t'}, SameVal v v' → Enc R mo τ v' t' → t = t' := by
  induction h with
  | nat n => intro v' t' hs h₂; cases hs; cases h₂; rfl
  | bool b => intro v' t' hs h₂; cases hs; cases h₂; rfl
  | list hl _ ih =>
    intro v' t' hs h₂
    cases hs with
    | list hl' hs =>
      cases h₂ with
      | list hl₂ h₂ =>
        congr 1
        exact list_eq_of (by omega) fun i h₁ h₂' =>
          ih i (by omega) h₁ (hs i (by omega) (by omega)) (h₂ i (by omega) h₂')
  | plus _ hl _ ih =>
    intro v' t' hs h₂
    cases hs with
    | list hl' hs =>
      cases h₂ with
      | plus _ hl₂ h₂ =>
        congr 1
        exact list_eq_of (by omega) fun i h₁ h₂' =>
          ih i (by omega) h₁ (hs i (by omega) (by omega)) (h₂ i (by omega) h₂')
  | none => intro v' t' hs h₂; cases hs; cases h₂; rfl
  | some _ ih =>
    intro v' t' hs h₂
    cases hs with
    | some hs => cases h₂ with
      | some h₂ => rw [ih hs h₂]
  | tup hl₁ hl₂ _ ih =>
    intro v' t' hs h₂
    cases hs with
    | tup hl' hs =>
      cases h₂ with
      | tup hl₁' hl₂' h₂ =>
        congr 3
        exact list_eq_of (by omega) fun i h₁ h₂' =>
          ih i (by omega) (by omega) h₁ (hs i (by omega) (by omega)) (h₂ i (by omega) (by omega) h₂')
  | syn hx _ ih =>
    intro v' t' hs h₂
    cases h₂ with
    | syn hx' h₂ => rw [hx] at hx'; cases hx'; exact ih hs h₂
    | ctor _ hx' => rw [hx] at hx'; cases hx'
    | transp _ hx' => rw [hx] at hx'; cases hx'
    | str _ hx' => rw [hx] at hx'; cases hx'
  | ctor t hx hc he hl₁ hl₂ _ ih =>
    intro v' t' hs h₂
    cases hs with
    | inj _ _ _ _ hs =>
      cases h₂ with
      | syn hx' => rw [hx] at hx'; cases hx'
      | transp _ hx' hc' =>
        rw [hx] at hx'; cases hx'
        cases hR.caseUniq _ _ hx _ hc _ hc' rfl
      | ctor _ hx' hc' he' hl₁' hl₂' h₂ =>
        rw [hx] at hx'; cases hx'
        cases hR.caseUniq _ _ hx _ hc _ hc' rfl
        apply ctorT_eq
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨he', rfl⟩ | ⟨he', rfl⟩ <;>
          simp at he'
        · cases hs with
          | tup hl hs =>
            exact list_eq_of (by omega) fun i h₁ h₂' =>
              ih i (by omega) (by omega) h₁ (hs i (by omega) (by omega)) (h₂ i (by omega) (by omega) h₂')
        · exact list_eq_of (by simp at hl₂ hl₂'; omega) fun i h₁ h₂' => by
            simp at hl₂ hl₂'
            obtain rfl : i = 0 := by omega
            exact ih 0 (by simp) (by simp at hl₁; omega) h₁ (by simpa using hs)
              (h₂ 0 (by simp) (by simp at hl₁'; omega) h₂')
  | transp t hx hc _ ih =>
    intro v' t' hs h₂
    cases hs with
    | inj _ _ _ _ hs =>
      cases h₂ with
      | syn hx' => rw [hx] at hx'; cases hx'
      | ctor _ hx' hc' =>
        rw [hx] at hx'; cases hx'
        cases hR.caseUniq _ _ hx _ hc _ hc' rfl
      | transp _ hx' hc' h₂ =>
        rw [hx] at hx'; cases hx'
        cases hR.caseUniq _ _ hx _ hc _ hc' rfl
        cases hs with
        | tup hl hs => exact ih (by simpa using hs 0 (by simp) (by simp)) h₂
  | str t hx hl₁ hl₂ ha _ ih =>
    intro v' t' hs h₂
    cases hs with
    | str _ _ hl hsa hs =>
      cases h₂ with
      | syn hx' => rw [hx] at hx'; cases hx'
      | str _ hx' hl₁' hl₂' ha' h₂ =>
        rw [hx] at hx'; cases hx'
        have : _ := list_eq_of (xs := _) (ys := _) (by omega) fun i h₁ h₂' =>
          ih i (by omega) (by omega) h₁ (hs i (by omega) (by omega)) (h₂ i (by omega) (by omega) h₂')
        rw [this]
  | elemSeq hc _ ih =>
    intro v' t' hs h₂
    cases h₂ with
    | elemSeq _ h₂ => rw [ih hs h₂]
    | elemNat hc' => rw [hc] at hc'; cases hc'
    | elemOther hc' => rw [hc] at hc'; cases hc'
  | elemNat hc _ ih =>
    intro v' t' hs h₂
    cases h₂ with
    | elemNat _ h₂ => rw [ih hs h₂]
    | elemSeq hc' => rw [hc] at hc'; cases hc'
    | elemOther hc' => rw [hc] at hc'; cases hc'
  | elemOther hc _ ih =>
    intro v' t' hs h₂
    cases h₂ with
    | elemOther _ h₂ => exact ih hs h₂
    | elemSeq hc' => rw [hc] at hc'; cases hc'
    | elemNat hc' => rw [hc] at hc'; cases hc'
  | fieldNat hc _ ih =>
    intro v' t' hs h₂
    cases h₂ with
    | fieldNat _ h₂ => rw [ih hs h₂]
    | fieldOther hc' => exact absurd hc hc'
  | fieldOther hc _ ih =>
    intro v' t' hs h₂
    cases h₂ with
    | fieldOther _ h₂ => exact ih hs h₂
    | fieldNat hc' => exact absurd hc' hc

/-! ## Observations of encodings -/

/-- An operator without axioms that is not `s_^k`: `obs` keeps its arguments. -/
structure Plain (M : Module) (f : Name) : Prop where
  a : assocN M f = false
  c : commN M f = false
  i : idN M f = false
  s : f ≠ "s_"
  p : iterPrefixed "s_" f = false

/-- The facts about the Maude module that the encoding needs (checked by `check`). -/
structure ModOk (M : Module) (R : Rep) : Prop where
  obsOk : ObsOk M
  plain : ∀ f ∈ ["#_", "seq", "_?", "tuple", "{_}", "field"], Plain M f
  seqComm : commN M "__" = false
  nilId : R.nilT ∈ idElems M
  emptyId : R.emptyT ∈ idElems M
  /-- Literal constants are not identity elements. -/
  lit : ∀ e ∈ idElems M, e ≠ .const "0" "Zero" ∧ e ≠ .const "true" "Bool" ∧
    e ≠ .const "false" "Bool" ∧ ∀ a, e ≠ qid a
  /-- Constructor operators have no axioms; constructor constants are not identities. -/
  ctor : ∀ x cs, R.shape x = some (.variant cs) → ∀ m op srt args tp,
    Case.ctor m op srt args tp ∈ cs → op ≠ "__" ∧ Plain M op ∧ Term.const op srt ∉ idElems M

theorem obs_plain {M : Module} {f : Name} (h : Plain M f) (ts : List Term) :
    obs M (.app f ts) = .app f (ts.map (obs M)) := by
  rw [obs_app, obsL_eq_map, obsApp_norm (iterOf_none h.s h.p)]
  simp [Maude.norm, fin, sortIf, prep, h.a, h.c, h.i]

theorem obs_const {M : Module} {c s : Name} (h : Term.const c s ∉ idElems M) :
    obs M (.const c s) = .const c s := by
  simp [obs, h]

/-- Not an identity, not an `f`-application: survives `prep M f` unchanged. -/
def Elt (f : Name) (o : Obs) : Prop := isUnit o = false ∧ ¬ IsAppOf f o

theorem elt_app {f g : Name} (h : g ≠ f) (os : List Obs) : Elt f (.app g os) :=
  ⟨rfl, fun h' => h h'⟩

theorem elt_const {f c s : Name} : Elt f (.const c s) := ⟨rfl, fun h => h⟩

theorem prep_id {M : Module} {f : Name} {os : List Obs} (h : ∀ o ∈ os, Elt f o) :
    prep M f os = os := by
  have h1 : os.flatMap (splice f) = os := by
    induction os with
    | nil => rfl
    | cons o os ih =>
      rw [List.flatMap_cons, ih fun o' ho' => h o' (by simp [ho'])]
      have h2 := (h o (by simp)).2
      cases o with
      | app g os' =>
        have : g ≠ f := fun hg => h2 hg
        simp [splice, this]
      | _ => simp [splice]
  have h2 : os.filter (fun o => !isUnit o) = os :=
    List.filter_eq_self.mpr fun o ho => by simp [(h o ho).1]
  unfold prep
  cases assocN M f <;> cases idN M f <;> simp [h1, h2]

theorem obs_multi {M : Module} {f : Name} (hI : iterOf f = none) {ts : List Term}
    (h : ∀ t ∈ ts, Elt f (obs M t)) (hl : 2 ≤ ts.length) :
    obs M (.app f ts) = .app f (sortIf M f (ts.map (obs M))) := by
  rw [obs_app, obsL_eq_map, obsApp_norm hI]
  unfold Maude.norm
  rw [prep_id (by simpa using h)]
  have hl' : 2 ≤ (sortIf M f (ts.map (obs M))).length := by
    rw [(sortIf_perm M f _).length_eq]; simpa using hl
  generalize sortIf M f (ts.map (obs M)) = L at hl' ⊢
  rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
  · simp at hl'
  · simp at hl'
  · unfold fin; split_ifs <;> rfl

def seqO : List Obs → Obs
  | [] => .unit
  | [o] => o
  | os => .app "__" os

theorem iterOf_seq : iterOf "__" = none := iterOf_none (by decide) (by decide)

theorem obs_seqT {M : Module} {R : Rep} (hM : ModOk M R) {ts : List Term}
    (h : ∀ t ∈ ts, Elt "__" (obs M t)) : obs M (seqT R ts) = seqO (ts.map (obs M)) := by
  match ts, h with
  | [], _ => exact obs_unit hM.obsOk hM.nilId
  | [t], _ => rfl
  | a :: b :: r, h =>
    show obs M (.app "__" (a :: b :: r)) = _
    rw [obs_multi iterOf_seq h (by simp)]
    simp [sortIf, hM.seqComm, seqO]

theorem seqO_inj {os os' : List Obs} (h : ∀ o ∈ os, Elt "__" o) (h' : ∀ o ∈ os', Elt "__" o)
    (he : seqO os = seqO os') : os = os' := by
  match os, os', h, h', he with
  | [], [], _, _, _ => rfl
  | [], [o], _, h', he => simp [seqO] at he; subst he; simp [Elt, isUnit] at h'
  | [], a :: b :: r, _, _, he => simp [seqO] at he
  | [o], [], h, _, he => simp [seqO] at he; subst he; simp [Elt, isUnit] at h
  | [o], [o'], _, _, he => simp [seqO] at he; rw [he]
  | [o], a :: b :: r, h, _, he =>
    simp [seqO] at he; subst he
    exact absurd (show IsAppOf "__" (Obs.app "__" (a :: b :: r)) from rfl) (h _ (by simp)).2
  | a :: b :: r, [], _, _, he => simp [seqO] at he
  | a :: b :: r, [o], _, h', he =>
    simp [seqO] at he; subst he
    exact absurd (show IsAppOf "__" (Obs.app "__" (a :: b :: r)) from rfl) (h' _ (by simp)).2
  | a :: b :: r, a' :: b' :: r', _, _, he => simpa [seqO] using he

theorem map_get {α β : Type} {f : α → β} {xs ys : List α} (h : xs.map f = ys.map f) :
    xs.length = ys.length ∧ ∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), f xs[i] = f ys[i] := by
  refine ⟨by simpa using congrArg List.length h, fun i h₁ h₂ => ?_⟩
  have := congrArg (·[i]?) h
  simpa [h₁, h₂] using this

def natO : Nat → Obs
  | 0 => .const "0" "Zero"
  | k + 1 => .it k (.const "0" "Zero")

theorem obs_natLit {M : Module} {R : Rep} (hM : ModOk M R) (n : Nat) :
    obs M (natLit n) = natO n := by
  have h0 : obs M (.const "0" "Zero") = .const "0" "Zero" :=
    obs_const fun he => (hM.lit _ he).1 rfl
  rcases n with _ | _ | n
  · exact h0
  · simp [natLit, obs_app, obsL, obsApp, iterOf_s, h0, bump, natO]
  · simp [natLit, obs_app, obsL, obsApp, iterOf_iterName (k := n + 2) (by omega), h0, bump, natO]

theorem natO_inj {n m : Nat} (h : natO n = natO m) : n = m := by
  rcases n with _ | n <;> rcases m with _ | m <;> simp [natO] at h ⊢; exact h

def ctorO (op srt : Name) : List Obs → Obs
  | [] => .const op srt
  | os => .app op os

theorem obs_ctorT {M : Module} {op srt : Name} (hp : Plain M op) (hc : Term.const op srt ∉ idElems M)
    (ts : List Term) : obs M (ctorT op srt ts) = ctorO op srt (ts.map (obs M)) := by
  rcases ts with _ | ⟨t, ts⟩
  · exact obs_const hc
  · simp only [ctorT, obs_plain hp, ctorO, List.map_cons]

theorem ctorO_inj {op srt op' srt' : Name} {os os' : List Obs} (h : ctorO op srt os = ctorO op' srt' os') :
    op = op' ∧ os = os' := by
  rcases os with _ | ⟨o, os⟩ <;> rcases os' with _ | ⟨o', os'⟩ <;> simp [ctorO] at h ⊢ <;> tauto

theorem plain_of {M : Module} {R : Rep} (hM : ModOk M R) (f : Name)
    (h : f ∈ ["#_", "seq", "_?", "tuple", "{_}", "field"] := by simp) : Plain M f := hM.plain f h

theorem obs_qid {M : Module} {R : Rep} (hM : ModOk M R) (a : Atom) : obs M (qid a) = .const ("'" ++ a) "Qid" :=
  obs_const fun he => (hM.lit _ he).2.2.2 a rfl

theorem obs_fieldT {M : Module} {R : Rep} (hM : ModOk M R) (a : Atom) (t : Term) :
    obs M (fieldT a t) = .app "field" [.const ("'" ++ a) "Qid", obs M t] := by
  simp [fieldT, obs_plain (plain_of hM "field"), obs_qid hM]

/-- An own representation of a type of class `other` is one element of a sequence. -/
theorem own_elt {M : Module} {R : Rep} (hR : RepWF R) (hM : ModOk M R) {mo τ v t}
    (h : Enc R mo τ v t) : mo = .own → R.clsOf τ = .other → Elt "__" (obs M t) := by
  induction h with
  | nat => intro _ hc; simp [Rep.clsOf] at hc
  | bool => intro _ _; rw [boolTerm, obs_plain (plain_of hM "#_")]; exact elt_app (by decide) _
  | list | plus | none | some => intro _ hc; simp [Rep.clsOf] at hc
  | tup => intro _ _; rw [obs_plain (plain_of hM "tuple")]; exact elt_app (by decide) _
  | syn hx _ ih =>
    intro _ hc
    have := hR.cls _ _ hx
    simp only at this
    exact ih rfl (this ▸ hc)
  | ctor t hx hc =>
    intro _ _
    obtain ⟨hne, hp, hcn⟩ := hM.ctor _ _ hx _ _ _ _ _ hc
    rw [obs_ctorT hp hcn]
    generalize List.map (obs M) _ = os
    rcases os with _ | ⟨o, os⟩
    · exact elt_const
    · exact elt_app hne _
  | transp t hx hc _ ih =>
    intro _ hcl
    have := (hR.cls _ _ hx).1 _ _ hc
    exact ih rfl (this ▸ hcl)
  | str => intro _ _; rw [obs_plain (plain_of hM "{_}")]; exact elt_app (by decide) _
  | elemSeq | elemNat | elemOther | fieldNat | fieldOther => intro h; cases h

theorem elem_elt {M : Module} {R : Rep} (hR : RepWF R) (hM : ModOk M R) {τ v t}
    (h : Enc R .elem τ v t) : Elt "__" (obs M t) := by
  cases h with
  | elemSeq _ _ => rw [obs_plain (plain_of hM "seq")]; exact elt_app (by decide) _
  | elemNat _ _ => rw [obs_plain (plain_of hM "#_")]; exact elt_app (by decide) _
  | elemOther hc h => exact own_elt hR hM h rfl hc

theorem elts_of {M : Module} {R : Rep} (hR : RepWF R) (hM : ModOk M R) {ts : List Term}
    (h : ∀ i (hi : i < ts.length), ∃ τ v, Enc R .elem τ v ts[i]) : ∀ x ∈ ts, Elt "__" (obs M x) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨τ, v, h⟩ := h i hi
  exact elem_elt hR hM h

theorem seq_decode {M : Module} {R : Rep} (hR : RepWF R) (hM : ModOk M R) {ts ts' : List Term}
    (h : ∀ i (hi : i < ts.length), ∃ τ v, Enc R .elem τ v ts[i])
    (h' : ∀ i (hi : i < ts'.length), ∃ τ v, Enc R .elem τ v ts'[i])
    (ho : obs M (seqT R ts) = obs M (seqT R ts')) :
    ts.length = ts'.length ∧ ∀ i (h₁ : i < ts.length) (h₂ : i < ts'.length), obs M ts[i] = obs M ts'[i] := by
  have e := elts_of hR hM h
  have e' := elts_of hR hM h'
  rw [obs_seqT hM e, obs_seqT hM e'] at ho
  exact map_get (seqO_inj (by simpa using e) (by simpa using e') ho)

theorem iterOf_fields : iterOf "_;_" = none := iterOf_none (by decide) (by decide)

theorem fields_decode {M : Module} {R : Rep} (hM : ModOk M R) {as : List Atom} {ts ts' : List Term}
    (hn : as.Nodup) (hl : ts.length = as.length) (hl' : ts'.length = as.length)
    (ho : obs M (fieldsT R (List.zipWith fieldT as ts)) = obs M (fieldsT R (List.zipWith fieldT as ts'))) :
    ∀ i (h₁ : i < ts.length) (h₂ : i < ts'.length), obs M ts[i] = obs M ts'[i] := by
  intro i h₁ h₂
  obtain h0 | h1 | h2 : as.length = 0 ∨ as.length = 1 ∨ 2 ≤ as.length := by omega
  · omega
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨t', rfl⟩ := List.length_eq_one_iff.mp hl'
    obtain rfl : i = 0 := by simp at h₁; omega
    simpa [fieldsT, obs_fieldT hM] using ho
  · have hL : ∀ us : List Term, us.length = as.length →
        ∀ x ∈ List.zipWith fieldT as us, Elt "_;_" (obs M x) := by
      intro us _ x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_zipWith, obs_fieldT hM]
      exact elt_app (by decide) _
    have hF : ∀ us : List Term, us.length = as.length →
        fieldsT R (List.zipWith fieldT as us) = .app "_;_" (List.zipWith fieldT as us) := by
      intro us hu
      generalize hz : List.zipWith fieldT as us = z
      have : 2 ≤ z.length := by rw [← hz]; simp; omega
      rcases z with _ | ⟨_, _ | ⟨_, _⟩⟩
      · simp at this
      · simp at this
      · rfl
    rw [hF ts hl, hF ts' hl', obs_multi iterOf_fields (hL ts hl) (by simp; omega),
      obs_multi iterOf_fields (hL ts' hl') (by simp; omega)] at ho
    simp only [Obs.app.injEq, true_and] at ho
    have hperm := (sortIf_perm M "_;_" ((List.zipWith fieldT as ts).map (obs M))).symm
    rw [ho] at hperm
    have hperm := hperm.trans (sortIf_perm M "_;_" _)
    have hmem := hperm.subset
      (List.getElem_mem (l := (List.zipWith fieldT as ts).map (obs M)) (n := i) (by simp; omega))
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
    simp [List.getElem_zipWith, obs_fieldT hM] at hje
    obtain ⟨ha, ht⟩ := hje
    have : j = i := (hn.getElem_inj_iff).mp ha
    subst this
    exact ht.symm

/-! ## The encoding is injective modulo the axioms -/

theorem enc_inj {M : Module} {R : Rep} (hR : RepWF R) (hM : ModOk M R) {mo τ v t}
    (h : Enc R mo τ v t) : ∀ {v' t'}, Enc R mo τ v' t' → obs M t = obs M t' → SameVal v v' := by
  induction h with
  | nat n =>
    intro v' t' h₂ ho
    cases h₂
    rw [obs_natLit hM, obs_natLit hM] at ho
    cases natO_inj ho
    exact .num _
  | bool b =>
    intro v' t' h₂ ho
    cases h₂ with
    | bool b' =>
      have hT : Term.const "true" "Bool" ∉ idElems M := fun he => (hM.lit _ he).2.1 rfl
      have hF : Term.const "false" "Bool" ∉ idElems M := fun he => (hM.lit _ he).2.2.1 rfl
      cases b <;> cases b' <;> first
        | exact .bool _
        | simp [boolTerm, obs_plain (plain_of hM "#_"), obs_const hT, obs_const hF] at ho
  | @list t vs ts hl h ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | list hl' h₂ =>
      obtain ⟨hlen, hp⟩ := seq_decode hR hM (fun i hi => ⟨_, _, h i (by omega) hi⟩)
        (fun i hi => ⟨_, _, h₂ i (by omega) hi⟩) ho
      exact .list (by omega) fun i h₁ h₂' =>
        ih i h₁ (by omega) (h₂ i h₂' (by omega)) (hp i (by omega) (by omega))
  | @plus t vs ts _ hl h ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | plus _ hl' h₂ =>
      obtain ⟨hlen, hp⟩ := seq_decode hR hM (fun i hi => ⟨_, _, h i (by omega) hi⟩)
        (fun i hi => ⟨_, _, h₂ i (by omega) hi⟩) ho
      exact .list (by omega) fun i h₁ h₂' =>
        ih i h₁ (by omega) (h₂ i h₂' (by omega)) (hp i (by omega) (by omega))
  | none =>
    intro v' t' h₂ ho
    cases h₂ with
    | none => exact .none
    | some _ =>
      rw [obs_unit hM.obsOk hM.nilId, obs_plain (plain_of hM "_?")] at ho
      cases ho
  | some _ ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | none =>
      rw [obs_unit hM.obsOk hM.nilId, obs_plain (plain_of hM "_?")] at ho
      cases ho
    | some h₂ =>
      rw [obs_plain (plain_of hM "_?"), obs_plain (plain_of hM "_?")] at ho
      simp at ho
      exact .some (ih h₂ ho)
  | @tup tbs vs ts hl₁ hl₂ h ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | tup hl₁' hl₂' h₂ =>
      rw [obs_plain (plain_of hM "tuple"), obs_plain (plain_of hM "tuple")] at ho
      simp at ho
      obtain ⟨hlen, hp⟩ := seq_decode hR hM (fun i hi => ⟨_, _, h i (by omega) (by omega) hi⟩)
        (fun i hi => ⟨_, _, h₂ i (by omega) (by omega) hi⟩) ho
      exact .tup (by omega) fun i h₁ h₂' =>
        ih i h₁ (by omega) (by omega) (h₂ i h₂' (by omega) (by omega)) (hp i (by omega) (by omega))
  | syn hx _ ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | syn hx' h₂ => rw [hx] at hx'; cases hx'; exact ih h₂ ho
    | ctor _ hx' => rw [hx] at hx'; cases hx'
    | transp _ hx' => rw [hx] at hx'; cases hx'
    | str _ hx' => rw [hx] at hx'; cases hx'
  | @ctor x cs m op srt args tupled e es ts t hx hc he hl₁ hl₂ h ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | syn hx' => rw [hx] at hx'; cases hx'
    | str _ hx' => rw [hx] at hx'; cases hx'
    | transp _ hx' hc' =>
      rw [hx] at hx'; cases hx'
      rw [hR.transpOnly _ _ hx _ _ hc'] at hc
      simp at hc
    | ctor _ hx' hc' he' hl₁' hl₂' h₂ =>
      rw [hx] at hx'; cases hx'
      obtain ⟨_, hp, hcn⟩ := hM.ctor _ _ hx _ _ _ _ _ hc
      obtain ⟨_, hp', hcn'⟩ := hM.ctor _ _ hx _ _ _ _ _ hc'
      rw [obs_ctorT hp hcn, obs_ctorT hp' hcn'] at ho
      obtain ⟨rfl, hos⟩ := ctorO_inj ho
      obtain rfl := hR.opUniq _ _ hx _ _ _ _ _ _ _ _ _ hc hc'
      cases hR.caseUniq _ _ hx _ hc _ hc' rfl
      obtain ⟨hl, hq⟩ := map_get hos
      refine .inj _ _ _ _ ?_
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨he', rfl⟩ | ⟨he', rfl⟩ <;>
        simp at he'
      · exact .tup (by omega) fun i h₁ h₂' =>
          ih i h₁ (by omega) (by omega) (h₂ i h₂' (by omega) (by omega)) (hq i (by omega) (by omega))
      · simp at hl₁ hl₂ hl₁' hl₂'
        exact ih 0 (by simp) (by omega) (by omega) (h₂ 0 (by simp) (by omega) (by omega))
          (hq 0 (by omega) (by omega))
  | @transp x cs m t₀ v u t hx hc h ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | syn hx' => rw [hx] at hx'; cases hx'
    | str _ hx' => rw [hx] at hx'; cases hx'
    | ctor _ hx' hc' =>
      rw [hx] at hx'; cases hx'
      rw [hR.transpOnly _ _ hx _ _ hc] at hc'
      simp at hc'
    | transp _ hx' hc' h₂ =>
      rw [hx] at hx'; cases hx'
      rw [hR.transpOnly _ _ hx _ _ hc] at hc'
      simp at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      refine .inj _ _ _ _ (.tup rfl fun i h₁ _ => ?_)
      obtain rfl : i = 0 := by simpa using h₁
      exact ih h₂ ho
  | @str x fs efs ts t hx hl₁ hl₂ ha h ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | syn hx' => rw [hx] at hx'; cases hx'
    | ctor _ hx' => rw [hx] at hx'; cases hx'
    | transp _ hx' => rw [hx] at hx'; cases hx'
    | str _ hx' hl₁' hl₂' ha' h₂ =>
      rw [hx] at hx'; cases hx'
      rw [obs_plain (plain_of hM "{_}"), obs_plain (plain_of hM "{_}")] at ho
      simp only [List.map_cons, List.map_nil, Obs.app.injEq, List.cons.injEq, and_true, true_and] at ho
      have hp := fields_decode hM (hR.atoms _ _ hx) (by simp; omega) (by simp; omega) ho
      refine .str _ _ (by omega) (fun i h₁ h₂' => ?_) fun i h₁ h₂' =>
        ih i h₁ (by omega) (by omega) (h₂ i h₂' (by omega) (by omega)) (hp i (by omega) (by omega))
      obtain ⟨a₁, q₁⟩ := ha i h₁ (by omega)
      obtain ⟨a₂, q₂⟩ := ha' i h₂' (by omega)
      exact ⟨a₁.trans a₂.symm, q₁.trans q₂.symm⟩
  | elemSeq hc _ ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | elemSeq _ h₂ =>
      rw [obs_plain (plain_of hM "seq"), obs_plain (plain_of hM "seq")] at ho
      simp at ho
      exact ih h₂ ho
    | elemNat hc' => rw [hc] at hc'; cases hc'
    | elemOther hc' => rw [hc] at hc'; cases hc'
  | elemNat hc _ ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | elemNat _ h₂ =>
      rw [obs_plain (plain_of hM "#_"), obs_plain (plain_of hM "#_")] at ho
      simp at ho
      exact ih h₂ ho
    | elemSeq hc' => rw [hc] at hc'; cases hc'
    | elemOther hc' => rw [hc] at hc'; cases hc'
  | elemOther hc _ ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | elemOther _ h₂ => exact ih h₂ ho
    | elemSeq hc' => rw [hc] at hc'; cases hc'
    | elemNat hc' => rw [hc] at hc'; cases hc'
  | fieldNat hc _ ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | fieldNat _ h₂ =>
      rw [obs_plain (plain_of hM "#_"), obs_plain (plain_of hM "#_")] at ho
      simp at ho
      exact ih h₂ ho
    | fieldOther hc' => exact absurd hc hc'
  | fieldOther hc _ ih =>
    intro v' t' h₂ ho
    cases h₂ with
    | fieldOther _ h₂ => exact ih h₂ ho
    | fieldNat hc' => exact absurd hc' hc

/-! ## Representations are canonical -/

/-- The operators of the constructor cases. -/
def Rep.ctorOps (R : Rep) : List Name :=
  R.shapes.flatMap fun p => match p.2 with
    | .variant cs => cs.filterMap fun | .ctor _ op .. => some op | _ => none
    | _ => []

def termName : Term → Name
  | .var x _ => x
  | .const c _ => c
  | .app f _ => f

def isQidName (g : Name) : Bool := "'".toList.isPrefixOf g.toList

/-- The operator and constant names that can occur in a representation. -/
def Rep.encName (R : Rep) (g : Name) : Bool :=
  !notNatName g || ["#_", "true", "false", "seq", "__", "_?", "tuple", "{_}", "field", "_;_"].contains g ||
    isQidName g || R.ctorOps.contains g || g == termName R.nilT || g == termName R.emptyT

theorem lookup_mem {Y : Type} {l : List (Id × Y)} {x : Id} {y : Y} (h : lookup l x = some y) :
    (x, y) ∈ l := by
  unfold lookup at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_reverse.mp (List.mem_of_find?_eq_some hp)
  have h2 := List.find?_some hp
  simp at h2
  rw [← h2]
  exact h1

theorem ctorOps_mem {R : Rep} {x : Id} {cs : List Case} (hx : R.shape x = some (.variant cs))
    {m : Mixop} {op srt : Name} {args : List Typ} {tp : Bool} (hc : Case.ctor m op srt args tp ∈ cs) :
    op ∈ R.ctorOps := by
  have := lookup_mem hx
  simp only [Rep.ctorOps, List.mem_flatMap]
  exact ⟨_, this, by simpa using ⟨_, hc, rfl⟩⟩

theorem allNamesL_iff {p : Name → Bool} (ts : List Term) :
    Maude.allNamesL p ts = true ↔ ∀ t ∈ ts, Maude.allNames p t = true := by
  induction ts with
  | nil => simp [Maude.allNamesL]
  | cons t ts ih => simp [Maude.allNamesL, ih]

theorem allNames_natLit {p : Name → Bool} (hp : ∀ g, notNatName g = false → p g = true) (n : Nat) :
    Maude.allNames p (natLit n) = true := by
  have h0 : p "0" = true := hp _ (by decide)
  have hs : p "s_" = true := hp _ (by decide)
  rcases n with _ | _ | n
  · simp [natLit, Maude.allNames, h0]
  · simp [natLit, Maude.allNames, Maude.allNamesL, h0, hs]
  · have : p (iterName "s_" (n + 2)) = true := hp _ (by simp [notNatName, iterPrefixed_iterName])
    simp [natLit, Maude.allNames, Maude.allNamesL, h0, this]

theorem enc_names {M : Module} {R : Rep} (hM : ModOk M R) {mo τ v t} (h : Enc R mo τ v t) :
    Maude.allNames R.encName t = true := by
  have hn : Maude.allNames R.encName R.nilT = true := by
    obtain ⟨c, s, he⟩ := hM.obsOk.idConst _ hM.nilId
    rw [he] at ⊢; simp [Maude.allNames, Rep.encName, termName, he]
  have he : Maude.allNames R.encName R.emptyT = true := by
    obtain ⟨c, s, he⟩ := hM.obsOk.idConst _ hM.emptyId
    rw [he] at ⊢; simp [Maude.allNames, Rep.encName, termName, he]
  have hseq : ∀ ts : List Term, (∀ t ∈ ts, Maude.allNames R.encName t = true) →
      Maude.allNames R.encName (seqT R ts) = true := by
    intro ts h
    match ts, h with
    | [], _ => exact hn
    | [t], h => exact h t (by simp)
    | a :: b :: r, h =>
      show Maude.allNames _ (.app "__" _) = true
      simp only [Maude.allNames, Bool.and_eq_true, allNamesL_iff]
      exact ⟨by simp [Rep.encName], h⟩
  induction h with
  | nat n => exact allNames_natLit (fun g hg => by simp [Rep.encName, hg]) n
  | bool b => cases b <;> simp [boolTerm, Maude.allNames, Maude.allNamesL, Rep.encName]
  | @list t vs ts hl h ih | @plus t vs ts _ hl h ih =>
    refine hseq _ fun u hu => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) hi
  | none => exact hn
  | some _ ih => simp [Maude.allNames, Maude.allNamesL, ih, Rep.encName]
  | @tup tbs vs ts hl₁ hl₂ h ih =>
    simp only [Maude.allNames, Maude.allNamesL, Bool.and_true, Bool.and_eq_true]
    refine ⟨by simp [Rep.encName], hseq _ fun u hu => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) (by omega) hi
  | syn _ _ ih => exact ih
  | @ctor x cs m op srt args tupled e es ts t hx hc he hl₁ hl₂ h ih =>
    have hop : R.encName op = true := by
      simp [Rep.encName, ctorOps_mem hx hc]
    have hts : ∀ u ∈ ts, Maude.allNames R.encName u = true := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ih i (by omega) (by omega) hi
    rcases ts with _ | ⟨u, ts⟩
    · simp [ctorT, Maude.allNames, hop]
    · simp only [ctorT, Maude.allNames, hop, Bool.true_and, allNamesL_iff]
      exact hts
  | transp _ _ _ _ ih => exact ih
  | @str x fs efs ts t hx hl₁ hl₂ ha h ih =>
    simp only [Maude.allNames, Maude.allNamesL, Bool.and_true, Bool.and_eq_true]
    refine ⟨by simp [Rep.encName], ?_⟩
    have hf : ∀ u ∈ List.zipWith fieldT (fs.map (·.1)) ts, Maude.allNames R.encName u = true := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      simp only [List.length_zipWith, List.length_map] at hi
      rw [List.getElem_zipWith]
      have hq : R.encName ("'" ++ fs[i].1) = true := by
        simp [Rep.encName, isQidName]
      have hi' := ih i (by omega) (by omega) (by omega)
      simp only [List.getElem_map]
      have hf : R.encName "field" = true := by simp [Rep.encName]
      simp [fieldT, qid, Maude.allNames, Maude.allNamesL, hq, hi', hf]
    generalize List.zipWith fieldT (fs.map (·.1)) ts = z at hf
    match z, hf with
    | [], _ => exact he
    | [u], hf => exact hf u (by simp)
    | a :: b :: r, hf =>
      show Maude.allNames _ (.app "_;_" _) = true
      simp only [Maude.allNames, Bool.and_eq_true, allNamesL_iff]
      exact ⟨by simp [Rep.encName], hf⟩
  | elemSeq _ _ ih | elemNat _ _ ih | fieldNat _ _ ih =>
    simp [Maude.allNames, Maude.allNamesL, ih, Rep.encName]
  | elemOther _ _ ih | fieldOther _ _ ih => exact ih

theorem enc_canonical {M : Module} {E : Engine} {R : Rep} (hM : ModOk M R) (hE : E.Sound M)
    (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none)
    (hh : ∀ g, EqHead M g → R.encName g = false) {mo τ v t} (h : Enc R mo τ v t) :
    Canonical M E t := by
  intro u hs
  obtain ⟨g, hg, hc⟩ := eqStep_head hE hp hr hs
  have := cnt_zero (μ := ind g) (p := R.encName) (fun x hx => by
    simp only [ind]
    split_ifs with hxg
    · subst hxg; simp [hh x hg] at hx
    · rfl) t (enc_names hM h)
  omega

/-! ## Every declared value of a covered type is represented -/

/-- Types built from `nat`, `bool`, `*`, `+`, `?`, tuples and the covered type names `C`. -/
inductive TypOk (C : List Id) : Typ → Prop where
  | nat : TypOk C natT
  | bool : TypOk C boolT
  | star {t : Typ} (h : TypOk C t) : TypOk C (.iter t .star)
  | plus {t : Typ} (h : TypOk C t) : TypOk C (.iter t .plus)
  | quest {t : Typ} (h : TypOk C t) : TypOk C (.iter t .quest)
  | tup {tbs : List TypBind} (h : ∀ tb ∈ tbs, TypOk C tb.t) : TypOk C (.tup tbs)
  | var {x : Id} (h : x ∈ C) : TypOk C (.var x [])

/-- The case `c` represents the declared case `m : t'`. -/
def CaseOk (C : List Id) (m : Mixop) (t' : Typ) : Case → Prop
  | .ctor m' _ _ args tp => m' = m ∧
      ((tp = true ∧ ∃ tbs : List TypBind, t' = .tup tbs ∧ args = tbs.map (·.t)) ∨
        (tp = false ∧ args = [t'])) ∧ ∀ a ∈ args, TypOk C a
  | .transp m' tt => m' = m ∧ (∃ tb : TypBind, t' = .tup [tb] ∧ tb.t = tt) ∧ TypOk C tt

/-- The shape `sh` of `x` agrees with the declaration of `x` in the store. -/
def ShapeOk (S : Store) (C : List Id) (x : Id) : Shape → Prop
  | .syn t => lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t)]⟩ ∧ TypOk C t
  | .variant cs => ∃ tcs, lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩ ∧
      ∀ m t' qp, TypCase.mk m (.mk t' qp) ∈ tcs → ∃ c ∈ cs, CaseOk C m t' c
  | .struct fs => ∃ tfs : List TypField, lookupTyp S x = some ⟨[], [.mk [] [] (.struct tfs)]⟩ ∧
      fs = tfs.map (fun f => (f.a, f.tp.t)) ∧ ∀ f ∈ fs, TypOk C f.2

/-- The table covers the type names `C`, as the store declares them. -/
def RepOk (S : Store) (R : Rep) (C : List Id) : Prop :=
  ∀ x ∈ C, ∃ sh, R.shape x = some sh ∧ ShapeOk S C x sh

theorem choose_list {β : Type} {n : Nat} {P : Nat → β → Prop} (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List β, ys.length = n ∧ ∀ i (hi : i < ys.length), P i ys[i] := by
  classical
  refine ⟨List.ofFn fun i : Fin n => Classical.choose (h i i.2), by simp, fun i hi => ?_⟩
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i (by simpa using hi))

theorem elem_of_own {R : Rep} {t : Typ} {v : Exp} {u : Term} (h : Enc R .own t v u) :
    ∃ u', Enc R .elem t v u' := by
  cases hc : R.clsOf t
  · exact ⟨_, .elemNat hc h⟩
  · exact ⟨_, .elemSeq hc h⟩
  · exact ⟨_, .elemOther hc h⟩

theorem field_of_own {R : Rep} {t : Typ} {v : Exp} {u : Term} (h : Enc R .own t v u) :
    ∃ u', Enc R .field t v u' := by
  by_cases hc : R.clsOf t = .native
  · exact ⟨_, .fieldNat hc h⟩
  · exact ⟨_, .fieldOther hc h⟩

theorem own_of_elem {R : Rep} {t : Typ} {v : Exp} {u : Term} (h : Enc R .elem t v u) :
    ∃ u', Enc R .own t v u' := by
  cases h with
  | elemSeq _ h | elemNat _ h | elemOther _ h => exact ⟨_, h⟩

theorem enc_total {S : Store} {R : Rep} {C : List Id} (hS : RepOk S R C) {τ v}
    (h : ValOf S τ v) : TypOk C τ → ∃ t, Enc R .own τ v t := by
  induction h with
  | nat n => intro _; exact ⟨_, .nat n⟩
  | int | rat | real | text | sup => intro ht; cases ht
  | bool b => intro _; exact ⟨_, .bool b⟩
  | @list t vs _ ih =>
    intro ht
    cases ht with
    | star ht =>
      obtain ⟨ts, hl, hts⟩ := choose_list (n := vs.length)
        (P := fun i u => ∀ hi : i < vs.length, Enc R .elem t vs[i] u) fun i hi => by
          obtain ⟨u, hu⟩ := ih _ (List.getElem_mem hi) ht
          obtain ⟨u', hu'⟩ := elem_of_own hu
          exact ⟨u', fun _ => hu'⟩
      exact ⟨_, .list hl.symm fun i h₁ h₂ => hts i h₂ h₁⟩
  | @plus t vs hn _ ih =>
    intro ht
    cases ht with
    | plus ht =>
      obtain ⟨ts, hl, hts⟩ := choose_list (n := vs.length)
        (P := fun i u => ∀ hi : i < vs.length, Enc R .elem t vs[i] u) fun i hi => by
          obtain ⟨u, hu⟩ := ih _ (List.getElem_mem hi) ht
          obtain ⟨u', hu'⟩ := elem_of_own hu
          exact ⟨u', fun _ => hu'⟩
      exact ⟨_, .plus hn hl.symm fun i h₁ h₂ => hts i h₂ h₁⟩
  | @opt t o _ ih =>
    intro ht
    cases ht with
    | quest ht =>
      rcases o with _ | v
      · exact ⟨_, .none⟩
      · obtain ⟨u, hu⟩ := ih v (by simp) ht
        obtain ⟨u', hu'⟩ := elem_of_own hu
        exact ⟨_, .some hu'⟩
  | @tup tbs vs hl _ ih =>
    intro ht
    cases ht with
    | tup ht =>
      obtain ⟨ts, hl', hts⟩ := choose_list (n := vs.length)
        (P := fun i u => ∀ (h₁ : i < vs.length) (h₂ : i < tbs.length), Enc R .elem tbs[i].t vs[i] u)
        fun i hi => by
          obtain ⟨u, hu⟩ := ih i hi (by omega) (ht _ (List.getElem_mem (by omega)))
          obtain ⟨u', hu'⟩ := elem_of_own hu
          exact ⟨u', fun _ _ => hu'⟩
      exact ⟨_, .tup hl hl'.symm fun i h₁ h₂ h₃ => hts i h₃ h₁ h₂⟩
  | @syn x t v hx _ ih =>
    intro ht
    cases ht with
    | var hC =>
      obtain ⟨sh, hsh, hok⟩ := hS x hC
      cases sh with
      | syn t₀ =>
        obtain ⟨h1, h2⟩ := hok
        rw [hx] at h1
        simp at h1
        subst h1
        obtain ⟨u, hu⟩ := ih h2
        exact ⟨_, .syn hsh hu⟩
      | variant cs => obtain ⟨_, h1, _⟩ := hok; rw [hx] at h1; simp at h1
      | struct fs => obtain ⟨_, h1, _⟩ := hok; rw [hx] at h1; simp at h1
  | @inj x tcs m t' qp e t hx hm _ ih =>
    intro ht
    cases ht with
    | var hC =>
      obtain ⟨sh, hsh, hok⟩ := hS x hC
      cases sh with
      | syn t₀ => obtain ⟨h1, _⟩ := hok; rw [hx] at h1; simp at h1
      | struct fs => obtain ⟨_, h1, _⟩ := hok; rw [hx] at h1; simp at h1
      | variant cs =>
        obtain ⟨tcs', h1, hcs⟩ := hok
        rw [hx] at h1
        simp at h1
        subst h1
        obtain ⟨c, hc, hco⟩ := hcs _ _ _ hm
        cases c with
        | ctor m' op srt args tp =>
          obtain ⟨rfl, hsh', hargs⟩ := hco
          rcases hsh' with ⟨rfl, tbs, rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨u, hu⟩ := ih (.tup fun tb htb => hargs _ (List.mem_map_of_mem htb))
            cases hu with
            | @tup _ vs ts hl₁ hl₂ hh =>
              obtain ⟨us, hl, hus⟩ := choose_list (n := vs.length)
                (P := fun i u => ∀ (h₁ : i < vs.length) (h₂ : i < tbs.length),
                  Enc R .own tbs[i].t vs[i] u) fun i hi => by
                  obtain ⟨u', hu'⟩ := own_of_elem (hh i hi (by omega) (by omega))
                  exact ⟨u', fun _ _ => hu'⟩
              exact ⟨_, .ctor t hsh hc (.inl ⟨rfl, rfl⟩) (by simp; omega) hl.symm
                fun i h₁ h₂ h₃ => by simpa using hus i h₃ h₁ (by simpa using h₂)⟩
          · obtain ⟨u, hu⟩ := ih (hargs _ (by simp))
            exact ⟨_, .ctor (es := [e]) (ts := [u]) t hsh hc (.inr ⟨rfl, rfl⟩) rfl rfl
              fun i h₁ _ _ => by obtain rfl : i = 0 := by simpa using h₁
                                 exact hu⟩
        | transp m' tt =>
          obtain ⟨rfl, ⟨tb, rfl, rfl⟩, htt⟩ := hco
          obtain ⟨u, hu⟩ := ih (.tup fun tb' htb => by simp at htb; subst htb; exact htt)
          cases hu with
          | @tup _ vs ts hl₁ hl₂ hh =>
            obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl₁
            obtain ⟨u', hu'⟩ := own_of_elem (hh 0 (by simp) (by simp) (by simp at hl₂; omega))
            exact ⟨_, .transp t hsh hc hu'⟩
  | @str x tfs efs t hx hl ha _ ih =>
    intro ht
    cases ht with
    | var hC =>
      obtain ⟨sh, hsh, hok⟩ := hS x hC
      cases sh with
      | syn t₀ => obtain ⟨h1, _⟩ := hok; rw [hx] at h1; simp at h1
      | variant cs => obtain ⟨_, h1, _⟩ := hok; rw [hx] at h1; simp at h1
      | struct fs =>
        obtain ⟨tfs', h1, rfl, hfs⟩ := hok
        rw [hx] at h1
        simp at h1
        subst h1
        obtain ⟨ts, hl', hts⟩ := choose_list (n := efs.length)
          (P := fun i u => ∀ (h₁ : i < efs.length) (h₂ : i < tfs.length),
            Enc R .field tfs[i].tp.t efs[i].e u) fun i hi => by
            obtain ⟨u, hu⟩ := ih i hi (by omega)
              (by simpa using hfs _ (List.mem_map_of_mem (List.getElem_mem (n := i) (by omega))))
            obtain ⟨u', hu'⟩ := field_of_own hu
            exact ⟨u', fun _ _ => hu'⟩
        refine ⟨_, .str t hsh (by simp; omega) hl'.symm (fun i h₁ h₂ => ?_) fun i h₁ h₂ h₃ => ?_⟩
        · simpa using ha i h₁ (by simpa using h₂)
        · simpa using hts i h₃ h₁ (by simpa using h₂)

/-! ## The encoding is faithful -/

/-- `EncOk` for the encoding `Enc R .own`, from the conditions that `check` tests. -/
theorem encOk {S : Store} {M : Module} {E : Engine} {R : Rep} {C : List Id} {c : Cert}
    (hc : c.enc = Enc R .own) (hR : RepWF R) (hM : ModOk M R) (hS : RepOk S R C)
    (hin : ∀ τ ∈ c.inputTypes, TypOk C τ) (hE : E.Sound M)
    (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none)
    (hh : ∀ g, EqHead M g → R.encName g = false) : EncOk S M E c where
  val := by intro τ v t h; rw [hc] at h; exact enc_val h
  fn := by
    intro τ v v' t t' hs h h'
    rw [hc] at h h'
    rw [enc_det hR h hs h']
    exact .refl
  inj := by
    intro τ v v' t t' h h' hax
    rw [hc] at h h'
    exact enc_inj hR hM h h' (axEq_obs hM.obsOk hax)
  canon := by intro τ v t h; rw [hc] at h; exact enc_canonical hM hE hp hr hh h
  total := by intro τ v hτ hv; rw [hc]; exact enc_total hS hv (hin _ hτ)

end Encode
