import Spec2MaudeLean.Goal
import Spec2MaudeLean.Maude.Invariant
import Spec2MaudeLean.Encode
import Spec2MaudeLean.DefMaude

/-!
# `check` (steps 7-9 of `PLAN.md`)

A checker with a complete soundness proof (`check_sound : CheckSound check`, no `sorry`).

* Values (step 8): the certificate encodes IL values as in `Encode.lean` (`Enc R .own`), over
  a representation table `R` read off the store and the module (`table`). The covered types
  (`cover`) are the certificate's input types. `encOkB` decides, with soundness lemmas, the
  conditions of `Encode.encOk`.
* Definitions (step 9): a definition whose clauses are closed (`CLAUSE [] p* => r`, no
  quantifiers, no premises) with patterns and results that `INJ` checks into values
  (`DefIL.Ck`, decided by `ckB`), translated to unconditional, non-`owise` equations
  `eq f(P*) = R .` whose sides are the representations `encOwn` computes, with no other
  equation for `f`, pairwise different left-hand sides, and `f` a plain operator that is no
  rule head (`closedEntry`, `closedEntry_sound`). The proof is `DefIL.callEval_sound`,
  `DefIL.callEval_complete` and `DefMaude.closed_correct`. Every other definition gets
  `defOp = none` (rejected, with a reason from `reason`); `relMode` is empty.

What makes the Maude side work for the whole module (`moduleOk`, decided by `Bool`
functions with soundness lemmas): every left-hand side has an operator on top, no equation,
rule or built-in starts at `0`, `s_`, `s_^k`, and no axiom can delete their occurrences
(`PosOk`) or change their `s_`-weight (`MeasureOk`). Then literals are canonical, no rule
applies to them, and different literals are different modulo `A`
(`Maude/Invariant.lean`). -/

namespace Check

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude Goal

/-! ## Decided conditions -/

def isOwiseB : Attr → Bool | .owise => true | _ => false
def isCtorB : Attr → Bool | .ctor => true | _ => false
def isSpecialB : Attr → Bool | .special _ => true | _ => false
def isAssocB : Attr → Bool | .assoc => true | _ => false
def isIterB : Attr → Bool | .iter => true | _ => false
def idElem? : Attr → Option Term
  | .id e | .leftId e | .rightId e => some e
  | _ => none

theorem idElem?_of {a : Attr} {e : Term} (h : a = .id e ∨ a = .leftId e ∨ a = .rightId e) :
    idElem? a = some e := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Neither `s_` nor `s_^k`. -/
def notS (g : Name) : Bool := g != "s_" && !iterPrefixed "s_" g

theorem sWeight_notS {g : Name} (h : notS g = true) : sWeight g = 0 := by
  simp [notS] at h
  exact sWeight_zero h.1 (by simpa using h.2)

/-- `PosOk M g`, decided. -/
def posOkB (M : Module) (g : Name) : Bool :=
  M.ops.all fun d =>
    (d.attrs.all fun a => match idElem? a with
      | some e => d.name != g && allNames (· != g) e
      | none => true) &&
    (!d.attrs.any isIterB || (d.name != g && !iterPrefixed d.name g))

theorem posOkB_sound {M : Module} {g : Name} (h : posOkB M g = true) : PosOk M g where
  idOp d hd e he := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, List.all_eq_true] at hd'
    obtain ⟨a, ha, hae⟩ : ∃ a ∈ d.attrs, idElem? a = some e := by
      rcases he with he | he | he
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
    have := hd'.1 a ha
    rw [hae] at this
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    refine ⟨this.1, cnt_zero (p := (· != g)) ?_ e this.2⟩
    intro x hx; simp at hx; simp [ind, hx]
  iter d hd hi := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd'
    have hany : d.attrs.any isIterB = true := List.any_eq_true.mpr ⟨_, hi, rfl⟩
    rcases hd'.2 with h' | h'
    · simp [hany] at h'
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h'
      exact ⟨h'.1, ne_iterName h'.2⟩

/-- `MeasureOk M sWeight`, decided: only `s_` is `iter`, and no `assoc` or identity operator
(or identity element) mentions `s_`, `s_^k`. -/
def measureOkB (M : Module) : Bool :=
  M.ops.all fun d =>
    (!d.attrs.any isAssocB || notS d.name) &&
    (d.attrs.all fun a => match idElem? a with
      | some e => notS d.name && allNames notS e
      | none => true) &&
    (!d.attrs.any isIterB || d.name == "s_")

theorem measureOkB_sound {M : Module} (h : measureOkB M = true) : MeasureOk M sWeight where
  assoc d hd ha := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd'
    have hany : d.attrs.any isAssocB = true := List.any_eq_true.mpr ⟨_, ha, rfl⟩
    rcases hd'.1.1 with h' | h'
    · simp [hany] at h'
    · exact sWeight_notS h'
  idOp d hd e he := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, List.all_eq_true] at hd'
    obtain ⟨a, ha, hae⟩ : ∃ a ∈ d.attrs, idElem? a = some e := by
      rcases he with he | he | he
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
    have := hd'.1.2 a ha
    rw [hae] at this
    simp only [Bool.and_eq_true] at this
    exact ⟨sWeight_notS this.1, cnt_zero (fun _ hx => sWeight_notS hx) e this.2⟩
  iter d hd hi := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd'
    have hany : d.attrs.any isIterB = true := List.any_eq_true.mpr ⟨_, hi, rfl⟩
    rcases hd'.2 with h' | h'
    · simp [hany] at h'
    · simp only [beq_iff_eq] at h'
      rw [h']
      refine ⟨?_, fun n => ?_⟩
      · rw [sWeight_iter, sWeight_s]
      · rw [sWeight_iter, sWeight_iter, sWeight_s]; omega

/-- Operators at which an equation or a built-in step can start. -/
def eqHeads (M : Module) : List Name :=
  M.eqs.filterMap (topOp ·.lhs) ++
    ((M.ops.filter fun d => d.attrs.any isSpecialB && !d.attrs.any isCtorB).map (·.name))

def rlHeads (M : Module) : List Name := M.rls.filterMap (topOp ·.lhs)

theorem eqHead_mem {M : Module} {g : Name} (h : EqHead M g) : g ∈ eqHeads M := by
  rcases h with ⟨st, hst, hg⟩ | ⟨d, hd, rfl, ⟨hs, hsp⟩, hc⟩
  · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨st, hst, hg⟩)
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩)
    have h1 : d.attrs.any isSpecialB = true := List.any_eq_true.mpr ⟨_, hsp, rfl⟩
    have h2 : d.attrs.any isCtorB = false := by
      cases h' : d.attrs.any isCtorB
      · rfl
      · obtain ⟨a, ha, hac⟩ := List.any_eq_true.mp h'
        cases a <;> simp [isCtorB] at hac
        exact absurd ha hc
    rw [h1, h2]; rfl

theorem rlHead_mem {M : Module} {g : Name} (h : RlHead M g) : g ∈ rlHeads M := by
  obtain ⟨r, hr, hg⟩ := h
  exact List.mem_filterMap.mpr ⟨r, hr, hg⟩

/-- The conditions on the whole module. -/
def moduleOk (M : Module) : Bool :=
  M.eqs.all (fun e => (topOp e.lhs).isSome) && M.rls.all (fun r => (topOp r.lhs).isSome) &&
    (eqHeads M ++ rlHeads M).all (fun g => notNatName g && posOkB M g) && measureOkB M

structure ModuleFacts (M : Module) : Prop where
  eqRooted : ∀ st ∈ M.eqs, topOp st.lhs ≠ none
  rlRooted : ∀ r ∈ M.rls, topOp r.lhs ≠ none
  eqPos : ∀ g, EqHead M g → PosOk M g
  rlPos : ∀ g, RlHead M g → PosOk M g
  eqNat : ∀ g, EqHead M g → notNatName g = true
  rlNat : ∀ g, RlHead M g → notNatName g = true
  measure : MeasureOk M sWeight

theorem moduleOk_sound {M : Module} (h : moduleOk M = true) : ModuleFacts M := by
  simp only [moduleOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨he, hr⟩, hh⟩, hm⟩ := h
  have hg : ∀ g ∈ eqHeads M ++ rlHeads M, notNatName g = true ∧ PosOk M g := fun g hg => by
    have := hh g hg
    exact ⟨this.1, posOkB_sound this.2⟩
  exact {
    eqRooted := fun st hst => by simpa [Option.isSome_iff_ne_none] using he st hst
    rlRooted := fun r hr' => by simpa [Option.isSome_iff_ne_none] using hr r hr'
    eqPos := fun g h => (hg g (List.mem_append_left _ (eqHead_mem h))).2
    rlPos := fun g h => (hg g (List.mem_append_right _ (rlHead_mem h))).2
    eqNat := fun g h => (hg g (List.mem_append_left _ (eqHead_mem h))).1
    rlNat := fun g h => (hg g (List.mem_append_right _ (rlHead_mem h))).1
    measure := measureOkB_sound hm }

/-! ## The representation table (step 8)

`table` reads the representation of IL values off the store and the module: a shape for each
type without type parameters (`rawShapes`; the instances of a type family are merged), the constructor operator of each variant
case (`findCtor`, by the translator's `Mixop.name` with its `spectec-`/`-type` fallbacks), the
classes `Nat`/sequence/other (`clsFix`), and the identities `nil`, `EMPTY`. Types that the
encoding cannot represent are dropped (`localOkB`, record fields with `hint(maude_array)` or
`hint(maude_map)`); `cover` keeps the types whose components are all kept. Whatever is dropped,
the soundness argument only uses the conditions decided by `encOkB` and the construction lemma
`shape_spec`. -/

open Encode

def atomName (a : Atom) : String := String.map (fun c => if c = '_' then '-' else c) a

def joinMix (m : Mixop) : Name := "_".intercalate (m.map fun g => String.join (g.map atomName))

/-- `Mixop.name` of the translator (`translator/mixop.ml`), on the flattened mixop. -/
def mixName (m : Mixop) : Name :=
  match m with
  | [a] :: rest => if !rest.isEmpty && rest.all List.isEmpty then atomName a else joinMix m
  | _ => joinMix m

def isHoleOnly (m : Mixop) : Bool := m.all List.isEmpty

/-- The constructor operator of a case with `n` arguments and its range sort: the translator
names it `name`, `spectec-name`, or `name-y` for the type `y` where the mixop first occurs
(`constructor_candidate` in `translator/prescan.ml`). -/
def findCtor (M : Module) (tys : List Id) (m : Mixop) (n : Nat) : Option (Name × Name) :=
  ([mixName m, "spectec-" ++ mixName m] ++ tys.map (mixName m ++ "-" ++ ·)).findSome? fun op =>
    match M.ops.filter (fun d => d.name == op && d.domain.length == n && d.attrs.any isCtorB) with
    | [] => none
    | d :: ds => if n == 0 && !(ds.all (·.range == d.range)) then none else some (op, d.range)

def caseArgs : Typ → List Typ × Bool
  | .tup tbs => (tbs.map (·.t), true)
  | t => ([t], false)

def mkCase (M : Module) (tys : List Id) : TypCase → Option Case
  | .mk m (.mk t' _) =>
    if isHoleOnly m then
      match t' with
      | .tup [tb] => some (.transp m tb.t)
      | t' => some (.whole m t')
    else
      (findCtor M tys m (caseArgs t').1.length).map fun (op, srt) =>
        .ctor m op srt (caseArgs t').1 (caseArgs t').2

def mkShape (M : Module) (tys : List Id) : DefTyp → Option Shape
  | .alias_ t => some (.syn t)
  | .struct tfs => some (.struct (tfs.map fun f => (f.a, f.tp.t)))
  | .variant tcs => (tcs.mapM (mkCase M tys)).map .variant

/-- A case of one instance of a type family: `%(n)` is represented as `# n`. -/
def famCase (M : Module) (tys : List Id) : TypCase → Option Case
  | .mk m (.mk t' qp) =>
    if isHoleOnly m then
      match t' with
      | .tup [.mk _ (.op (.num .nat))] => some (.natw m)
      | _ => none
    else mkCase M tys (.mk m (.mk t' qp))

/-- The cases of a type, through aliases and through all instances of a type family. -/
def famCases (M : Module) (tys : List Id) (st : Store) : Nat → Typ → Option (List Case)
  | 0, _ => none
  | k + 1, .var x _ =>
    match lookupTyp st x with
    | some ⟨ps, insts⟩ =>
      if ps.all isExpParam && !insts.isEmpty then
        (insts.mapM fun
          | Inst.mk _ _ (.alias_ t) => famCases M tys st k t
          | Inst.mk _ _ (.variant tcs) => tcs.mapM (famCase M tys)
          | Inst.mk _ _ (.struct _) => none).map List.flatten
      else none
    | none => none
  | _ + 1, _ => none

/-- The same case without arguments, declared by two instances (`ADD` of `binop_`). -/
def sameNull : Case → Case → Bool
  | .ctor m op srt [] tp, .ctor m' op' srt' [] tp' => m == m' && op == op' && srt == srt' && tp == tp'
  | .natw m, .natw m' => m == m'
  | _, _ => false

theorem sameNull_eq {c d : Case} (h : sameNull c d = true) : c = d := by
  unfold sameNull at h
  split at h <;> simp_all

def dedupC : List Case → List Case
  | [] => []
  | c :: cs => if (dedupC cs).any (sameNull c) then dedupC cs else c :: dedupC cs

theorem mem_dedupC {c : Case} : ∀ {cs : List Case}, c ∈ dedupC cs ↔ c ∈ cs
  | [] => by simp [dedupC]
  | d :: cs => by
    unfold dedupC
    split_ifs with h
    · rw [mem_dedupC, List.mem_cons]
      refine ⟨.inr, fun h' => h'.elim (fun e => ?_) id⟩
      obtain ⟨d', hd', hs⟩ := List.any_eq_true.mp h
      rw [e, sameNull_eq hs]; exact mem_dedupC.mp hd'
    · simp [mem_dedupC]

def typeIds (st : Store) : List Id := (st.typ.map (·.1)).eraseDups

def entryOf (st : Store) (M : Module) (x : Id) : Option Shape :=
  match lookupTyp st x with
  | some ⟨ps, [.mk _ _ dt]⟩ => if ps.all isExpParam then mkShape M (typeIds st) dt else none
  | some _ => (famCases M (typeIds st) st 10 (.var x [])).map fun cs => .variant (dedupC cs)
  | none => none

def rawShapes (st : Store) (M : Module) : List (Id × Shape) :=
  (typeIds st).filterMap fun x => (entryOf st M x).map (x, ·)

/-- Record types with a stored field (`hint(maude_array)`, `hint(maude_map)`, step 12). -/
partial def storedTypes : IL.Script → List Id
  | [] => []
  | .typD x _ insts _ :: ds =>
    let stored := insts.any fun
      | .instD _ _ (.structT fs) _ => fs.any fun
        | .mk _ _ _ _ hs => hs.any fun h => h.id == "maude_array" || h.id == "maude_map"
      | _ => false
    (if stored then [x] else []) ++ storedTypes ds
  | .recD inner _ :: ds => storedTypes inner ++ storedTypes ds
  | _ :: ds => storedTypes ds

def plainB (M : Module) (f : Name) : Bool :=
  !assocN M f && !commN M f && !idN M f && f != "s_" && !iterPrefixed "s_" f && f != "_;_"

def notConstB (op srt : Name) : Term → Bool
  | .const c s => !(c == op && s == srt)
  | _ => true

def ctorOkB (M : Module) : Case → Bool
  | .ctor _ op srt _ _ => op != "__" && op != "#_" && op != "-_" && op != "_;_!" &&
      (plainB M op || op == "_;_") && (idElems M).all (notConstB op srt)
  | _ => true

def isSoloB : Case → Bool | .transp .. => true | .whole .. => true | _ => false
def isCtorCaseB : Case → Bool | .ctor .. => true | _ => false
def isNatwB : Case → Bool | .natw _ => true | _ => false

def opsUniqB (cs : List Case) : Bool :=
  cs.all fun c₁ => cs.all fun c₂ => match c₁, c₂ with
    | .ctor m₁ op₁ .., .ctor m₂ op₂ .. => op₁ != op₂ || m₁ == m₂
    | .natw m₁, .natw m₂ => m₁ == m₂
    | _, _ => true

/-- The conditions of `RepWF` (and `ModOk.ctor`) on one entry. -/
def localOkB (M : Module) (stored : List Id) : Id × Shape → Bool
  | (_, .syn _) => true
  | (_, .variant cs) => decide (cs.map Case.m).Nodup && opsUniqB cs &&
      (!(cs.any isSoloB) || cs.length == 1) && cs.all (ctorOkB M)
  | (x, .struct fs) => !stored.contains x && decide (fs.map (·.1)).Nodup

/-- The heads whose terms are not record fields (`foreign`). -/
def foreignB (M : Module) (g : Name) : Bool :=
  let K := fieldKind M
  g == "_;_!" || (g != "_;_" && M.ops.all fun d => d.name != g || (!K.contains (baseSort d.range) && d.range != "Universal"))

/-- `Encode.SemiFirst`, decided. -/
def semiFirstB (M : Module) (R : Rep) : Typ → Bool
  | .var x _ =>
    match R.shape x with
    | some (.struct _) => foreignB M "{_}"
    | some (.variant cs) => cs.all fun
      | .ctor _ op _ (_ :: _) _ => op == "_;_" || foreignB M op
      | _ => false
    | _ => false
  | _ => false

/-- A constructor that shares the name `_;_` with record fields has a first argument that
tells them apart. -/
def semiShapeB (M : Module) (R : Rep) : Shape → Bool
  | .variant cs => cs.all fun
    | .ctor _ op _ args _ => op != "_;_" || (match args with | t :: _ => semiFirstB M R t | [] => false)
    | _ => true
  | _ => true

/-- Drop the types whose constructor `_;_` cannot be told from record fields. -/
def semiFix (M : Module) (shapes : List (Id × Shape)) : List (Id × Shape) :=
  (List.range 4).foldl (fun s _ => s.filter fun p => semiShapeB M ⟨s, [], default, default⟩ p.2) shapes

def clsStep (shapes : List (Id × Shape)) (cls : List (Id × Cls)) : List (Id × Cls) :=
  let R : Rep := ⟨shapes, cls, default, default⟩
  shapes.map fun (x, sh) => (x, match sh with
    | .syn t => R.clsOf t
    | .variant [.transp _ t] => R.clsOf t
    | .variant [.whole _ t] => R.clsOf t
    | _ => .other)

def clsFix (shapes : List (Id × Shape)) : List (Id × Cls) :=
  (List.range (shapes.length + 1)).foldl (fun c _ => clsStep shapes c) []

def idOf (M : Module) (f : Name) (range? : Option Name) : Option Term :=
  M.ops.findSome? fun d =>
    if d.name == f && range?.all (· == d.range) then d.attrs.findSome? idElemOf else none

def table (S : IL.Script) (st : Store) (M : Module) : Option Rep := do
  let nilT ← idOf M "__" none
  let recS ← (M.ops.find? (·.name == "{_}")).bind (·.domain.head?)
  let emptyT ← idOf M "_;_" (some recS)
  let shapes := semiFix M ((rawShapes st M).filter (localOkB M (storedTypes S)))
  pure ⟨shapes, clsFix shapes, nilT, emptyT⟩

mutual
def typOkB (C : List Id) : Typ → Bool
  | .op (.num .nat) => true
  | .op (.num .int) => true
  | .op .bool => true
  | .iter t .star => typOkB C t
  | .iter t .plus => typOkB C t
  | .iter t .quest => typOkB C t
  | .tup tbs => tbsOkB C tbs
  | .var x _ => C.contains x
  | _ => false
def tbsOkB (C : List Id) : List TypBind → Bool
  | [] => true
  | .mk _ t :: tbs => typOkB C t && tbsOkB C tbs
end

def caseCompsOkB (C : List Id) : Case → Bool
  | .ctor _ _ _ args _ => args.all (typOkB C)
  | .transp _ t => typOkB C t
  | .whole _ t => typOkB C t
  | .natw _ => true

def compsOkB (C : List Id) : Shape → Bool
  | .syn t => typOkB C t
  | .variant cs => cs.all (caseCompsOkB C)
  | .struct fs => fs.all fun f => typOkB C f.2

def shapeOkB (R : Rep) (C : List Id) (x : Id) : Bool :=
  match R.shape x with
  | some sh => compsOkB C sh
  | none => false

/-- The covered types: the greatest set whose components are covered. -/
def cover (R : Rep) : List Id :=
  (List.range (R.shapes.length + 1)).foldl (fun C _ => C.filter (shapeOkB R C)) (R.shapes.map (·.1))

def classOkB (R : Rep) : Bool :=
  R.shapes.all fun (x, sh) => match sh with
    | .syn t => R.clsOf (.var x []) == R.clsOf t
    | .variant cs =>
      cs.all (fun
        | .transp _ t => R.clsOf (.var x []) == R.clsOf t
        | .whole _ t => R.clsOf (.var x []) == R.clsOf t
        | _ => R.clsOf (.var x []) == .other)
    | .struct _ => R.clsOf (.var x []) == .other

def litB : Term → Bool
  | .const c s => !(c == "0" && s == "Zero") && !(c == "true" && s == "Bool") &&
      !(c == "false" && s == "Bool") && s != "Qid"
  | _ => true

def isConstB : Term → Bool | .const .. => true | _ => false

/-- The conditions of `ObsOk` on the overloaded `_;_`. -/
def semiModB (M : Module) : Bool :=
  let K := fieldKind M
  M.ops.all (fun d => d.name != "_;_!") && M.subsorts.all (fun p => K.contains p.1 == K.contains p.2 && (!isKind p.1 && !isKind p.2)) &&
    M.ops.all (fun d => d.name != "_;_" || !(d.attrs.any fun a => isAssocA a || isCommA a || isIdAttr a) ||
      K.contains (baseSort (d.domain.headD ""))) &&
    M.ops.all (fun d => !(K.contains (baseSort d.range) || d.range == "Universal") ||
      if d.name = "_;_" then d.range != "Universal" && !d.domain.isEmpty &&
        d.domain.all fun s => !isKind s && s != "Universal" && K.contains s
      else !idN M d.name)

def obsOkB (M : Module) : Bool :=
  (idElems M).all isConstB && M.ops.all (fun d => !(d.attrs.any isIterB) || d.name == "s_") &&
    M.ops.all (fun d => !(d.name == "s_" || iterPrefixed "s_" d.name) ||
      !(d.attrs.any fun a => isAssocA a || isCommA a || isIdAttr a)) && semiModB M &&
    M.mbs.all fun q => !(fieldKind M).contains (baseSort q.sort)

/-- The conditions of `NegMod`. -/
def negOkB (M : Module) : Bool :=
  M.ops.all (fun d => d.name != "-_" || !(d.attrs.any fun a => isAssocA a || isCommA a || isIdAttr a || isIterB a)) &&
    M.eqs.all fun st => match st.lhs with
      | .const c _ => c != "-_"
      | .app f as => f != "-_" || (!st.attrs.any isOwiseB && match as with
        | [.app g _] => g != "-_" && M.ops.any fun d => d.name == g && d.attrs.any isSpecialB && !d.attrs.any isCtorB
        | _ => false)
      | _ => true

/-- Everything the encoding needs (`EncOk`) beyond the construction of the table. -/
def encOkB (M : Module) (R : Rep) (C : List Id) : Bool :=
  obsOkB M && negOkB M && !foreignB M "field" && R.shapes.all (fun p => semiShapeB M R p.2) &&
    ["#_", "seq", "_?", "tuple", "{_}", "field", "-_"].all (plainB M) && !commN M "__" &&
    (idElems M).all litB && classOkB R && C.all (shapeOkB R C) &&
    (eqHeads M).all fun g => g == "-_" || !R.encName g

/-! ### Soundness of the table checks -/

theorem plainB_sound {M : Module} {f : Name} (h : plainB M f = true) : Plain M f := by
  simp only [plainB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hc⟩, hi⟩, hs⟩, hp⟩, hn⟩ := h
  exact ⟨ha, hc, hi, hs, hp, hn⟩

theorem foreignB_eq (M : Module) (g : Name) : foreignB M g = foreign M (.app g []) := rfl

theorem kind_closed {M : Module} {K : List Name}
    (h : ∀ p ∈ M.subsorts, K.contains p.1 = K.contains p.2) {s s' : Name} (hs : SameKind M s s') :
    s' ∈ K → s ∈ K := by
  induction hs with
  | refl => exact id
  | up h' _ ih => intro hk; have := h _ h'; have := ih hk; simp_all
  | down h' _ ih => intro hk; have := h _ h'; have := ih hk; simp_all

theorem idOf_mem {M : Module} {f : Name} {r : Option Name} {e : Term} (h : idOf M f r = some e) :
    e ∈ idElems M := by
  obtain ⟨d, hd, hde⟩ := List.exists_of_findSome?_eq_some h
  split at hde
  · obtain ⟨a, ha, hae⟩ := List.exists_of_findSome?_eq_some hde
    exact List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨a, ha, hae⟩⟩
  · cases hde

theorem obsOkB_sound {M : Module} (h : obsOkB M = true) : ObsOk M := by
  simp only [obsOkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hi⟩, hs⟩, hm⟩, hmb⟩ := h
  simp only [semiModB, Bool.and_eq_true, List.all_eq_true] at hm
  obtain ⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩ := hm
  refine ⟨fun e he => ?_, fun d hd ha => ?_, fun f hf => ?_, fun d hd => by simpa using hm1 d hd,
    fun s s' h => kind_closed (fun p hp => by simpa using (hm2 p hp).1) h, fun p hp => by simpa using (hm2 p hp).2, fun d hd hn ⟨a, ha, hax⟩ => ?_, fun d hd hr => ?_,
    fun q hq => by simpa using hmb q hq⟩
  rotate_left 3
  · have := hm3 d hd
    have hany : (d.attrs.any fun a => isAssocA a || isCommA a || isIdAttr a) = true := List.any_eq_true.mpr ⟨_, ha, hax⟩
    simpa [hn, hany] using this
  · have := hm4 d hd
    have hr' : ((fieldKind M).contains (baseSort d.range) || d.range == "Universal") = true := by
      rcases hr with hr | hr <;> simp [hr]
    rw [hr'] at this
    simp only [Bool.not_true, Bool.false_or] at this
    split_ifs at this ⊢ with hn
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
      exact ⟨this.1.1, this.1.2, fun s hs => ⟨(this.2 s hs).1.1, (this.2 s hs).1.2, (this.2 s hs).2⟩⟩
    · simpa using this
  · have := hc e he
    cases e <;> simp [isConstB] at this
    exact ⟨_, _, rfl⟩
  · have := hi d hd
    have hany : d.attrs.any isIterB = true := List.any_eq_true.mpr ⟨_, ha, rfl⟩
    simpa [hany] using this
  · have hno : ∀ d ∈ M.ops, d.name = f → ∀ a ∈ d.attrs, isAssocA a = false ∧ isCommA a = false ∧
        isIdAttr a = false := by
      intro d hd hn a ha
      have := hs d hd
      subst hn
      have hf' : (d.name == "s_" || iterPrefixed "s_" d.name) = true := by
        rcases hf with hf | hf <;> simp [hf]
      simp only [hf', Bool.not_true, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at this
      have := this a ha
      simpa [and_assoc] using this
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [assocN, commN, idN, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
      intro d hd hn
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
      intro a ha
      simp [hno d hd hn a ha]

theorem localOk_variant {M : Module} {st : List Id} {x : Id} {cs : List Case}
    (h : localOkB M st (x, .variant cs) = true) :
    (cs.map Case.m).Nodup ∧ opsUniqB cs = true ∧ (cs.any isSoloB = true → cs.length = 1) ∧
      ∀ c ∈ cs, ctorOkB M c = true := by
  simp only [localOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, fun ht => by rcases h3 with h3 | h3 <;> simp_all, h4⟩

theorem table_wf {M : Module} {stored : List Id} {R : Rep}
    (hs : ∀ p ∈ R.shapes, localOkB M stored p = true) (hc : classOkB R = true) : RepWF R where
  caseUniq := by
    intro x cs hx c₁ h₁ c₂ h₂ hm
    have := (localOk_variant (hs _ (lookup_mem hx))).1
    exact List.inj_on_of_nodup_map this h₁ h₂ hm
  opUniq := by
    intro x cs hx m₁ op srt₁ a₁ t₁ m₂ srt₂ a₂ t₂ h₁ h₂
    have := (localOk_variant (hs _ (lookup_mem hx))).2.1
    simp only [opsUniqB, List.all_eq_true] at this
    simpa using this _ h₁ _ h₂
  transpOnly := by
    intro x cs hx m t hc'
    have := (localOk_variant (hs _ (lookup_mem hx))).2.2.1 (List.any_eq_true.mpr ⟨_, hc', rfl⟩)
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp this
    simp at hc'
    rw [hc']
  wholeOnly := by
    intro x cs hx m t hc'
    have := (localOk_variant (hs _ (lookup_mem hx))).2.2.1 (List.any_eq_true.mpr ⟨_, hc', rfl⟩)
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp this
    simp at hc'
    rw [hc']
  natwUniq := by
    intro x cs hx m m' h₁ h₂
    have := (localOk_variant (hs _ (lookup_mem hx))).2.1
    simp only [opsUniqB, List.all_eq_true] at this
    simpa using this _ h₁ _ h₂
  atoms := by
    intro x fs hx
    have := hs _ (lookup_mem hx)
    simp only [localOkB, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  cls := by
    intro x sh hx
    simp only [classOkB, List.all_eq_true] at hc
    have := hc _ (lookup_mem hx)
    cases sh with
    | syn t => simpa using this
    | struct fs => simpa using this
    | variant cs =>
      simp only [List.all_eq_true] at this
      exact ⟨fun m t ht => by simpa using this _ ht, fun m t ht => by simpa using this _ ht,
        fun ⟨_, _, _, _, _, h⟩ => by simpa using this _ h, fun ⟨_, h⟩ => by simpa using this _ h⟩

theorem negOkB_sound {M : Module} (hO : ObsOk M) (h : negOkB M = true) : NegMod M := by
  simp only [negOkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun d hd hn => ?_, fun d hd e he => ?_, hO.iterS, fun st hst htop => ?_⟩
  · have := h1 d hd
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', List.any_eq_false,
      Bool.or_eq_true, not_or, Bool.not_eq_true] at this
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun e => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩ <;>
    · have := this _ h
      simp [isAssocA, isCommA, isIdAttr, isIterB] at this
  · exact hO.idConst e (idElem_mem hd he)
  · have := h2 st hst
    cases hl : st.lhs with
    | var => simp [hl, topOp] at htop
    | const c s => simp [hl, topOp] at htop; simp [hl, htop] at this
    | app f as =>
      simp only [hl, topOp, Option.some.injEq] at htop
      subst htop
      simp only [hl, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
      obtain ⟨ho, hm⟩ := this
      refine ⟨fun h => ?_, ?_⟩
      · have : st.attrs.any isOwiseB = true := List.any_eq_true.mpr ⟨_, h, rfl⟩
        simp [this] at ho
      · split at hm
        · rename_i g bs
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq,
            Bool.not_eq_true'] at hm
          obtain ⟨hg, d, hd, ⟨hn, a, ha, hsp⟩, hct⟩ := hm
          refine ⟨g, bs, rfl, ⟨d, hd, hn, ?_, fun h => ?_⟩, hg⟩
          · cases a <;> simp [isSpecialB] at hsp
            exact ⟨_, ha⟩
          · have : d.attrs.any isCtorB = true := List.any_eq_true.mpr ⟨_, h, rfl⟩
            simp [this] at hct
        · cases hm

theorem semiFirstB_sound {M : Module} {R : Rep} {t : Typ} (h : semiFirstB M R t = true) : SemiFirst M R t := by
  unfold semiFirstB at h
  split at h
  · split at h
    · rename_i hx; exact ⟨_, _, _, rfl, hx, by simpa [foreignB_eq] using h⟩
    · rename_i cs hx
      refine ⟨_, _, _, rfl, hx, fun c hc => ?_⟩
      have := List.all_eq_true.mp h c hc
      split at this
      · exact ⟨_, _, _, _, _, _, rfl, by simpa [foreignB_eq] using this⟩
      · cases this
    · cases h
  · cases h

theorem table_mod {M : Module} {stored : List Id} {R : Rep}
    (hs : ∀ p ∈ R.shapes, localOkB M stored p = true) (hn : R.nilT ∈ idElems M)
    (he : R.emptyT ∈ idElems M) (h : encOkB M R C = true) : ModOk M R := by
  simp only [encOkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, hng⟩, hfd⟩, hsm⟩, hp⟩, hcm⟩, hl⟩, _⟩, _⟩, _⟩ := h
  have hO := obsOkB_sound ho
  refine ⟨hO, fun f hf => plainB_sound (hp f hf), negOkB_sound hO hng, by rw [← foreignB_eq]; exact hfd, hcm, hn, he, fun e he' => ?_, ?_⟩
  · have := hl e he'
    cases e with
    | const c s =>
      simp only [litB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at this
      refine ⟨?_, ?_, ?_, fun a h => ?_⟩
      · intro h; cases h; simp at this
      · intro h; cases h; simp at this
      · intro h; cases h; simp at this
      · simp [qid] at h; exact this.2 h.2
    | _ => exact ⟨by simp, by simp, by simp, fun a h => by simp [qid] at h⟩
  · intro x cs hx m op srt args tp hc'
    have := (localOk_variant (hs _ (lookup_mem hx))).2.2.2 _ hc'
    simp only [ctorOkB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
    refine ⟨⟨h1, h2, h3, h4⟩, fun hm => ?_, ?_⟩
    · have := h6 _ hm
      simp [notConstB] at this
    · rcases h5 with h5 | rfl
      · exact .inl (plainB_sound h5)
      · have hsh := hsm _ (lookup_mem hx)
        simp only [semiShapeB, List.all_eq_true] at hsh
        have := hsh _ hc'
        simp only [bne_self_eq_false, Bool.false_or] at this
        split at this
        · exact .inr ⟨rfl, _, _, rfl, semiFirstB_sound this⟩
        · cases this

theorem table_names {M : Module} {R : Rep} (h : encOkB M R C = true) :
    ∀ g, EqHead M g → g ≠ "-_" → R.encName g = false := by
  simp only [encOkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  exact fun g hg hn => (h.2 g (eqHead_mem hg)).resolve_left hn

/-! ## The checker -/

section Closed
open DefIL DefMaude

/-- Enough fuel for `encOwn` on the patterns and results of a specification. -/
def fuel : Nat := 10000

def expArg? : Arg → Option Exp
  | .exp e => some e
  | _ => none

/-- A closed clause with checkable patterns and result, and their representations. -/
def entOf (st : Store) (R : Rep) (τs : List Typ) (t : Typ) : Clause → Option Ent
  | .mk [] as (.mk r []) =>
    match as.mapM expArg? with
    | none => none
    | some ps =>
      if ps.length = τs.length ∧ ckBL st ps = true ∧ ckB st r = true then
        match (ps.zip τs).mapM (fun p => encOwn R fuel p.2 (chk p.1)), encOwn R fuel t (chk r) with
        | some Ps, some Rt => some ⟨ps, r, Ps, Rt⟩
        | _, _ => none
      else none
  | _ => none

/-- The Maude equation of a clause: `eq f(P*) = R .`, unconditional, not `owise`. -/
def eqOkB (f : Name × Name) (e : Ent) (q : Stmt) : Bool :=
  decide (q.lhs = callTerm f e.Ps) && decide (q.rhs = e.Rt) && q.cond.isEmpty && !q.attrs.any isOwiseB

def paramOkB (C : List Id) : Param → Bool
  | .exp _ (.var y []) => C.contains y
  | .exp _ (.op (.num .nat)) => true
  | .exp _ (.op .bool) => true
  | _ => false

/-- The input types of the certificate: `nat`, `bool`, the covered type names, and lists of them. -/
def inputs (C : List Id) : List Typ := natT :: boolT :: .iter natT .star :: (C.map (.var · []) ++ C.map fun x => .iter (.var x []) .star)

/-- The conditions of `DefMaude.ClosedOk` beyond the clauses themselves. Every equation for
the operator is exactly the equation of a clause (`ClosedOk` asks only for the left-hand side;
two equations `f(P) = R` and `f(P) = R'` would make the module non-confluent, which the
assumption `Engine.Sound` excludes, so the check rejects them instead of relying on it). -/
def closedOkB (M : Module) (R : Rep) (x : Name) (f : Name × Name) (ps : List Param) (ents : List Ent) :
    Bool :=
  !ents.isEmpty && ps.all (paramOkB (cover R)) &&
    ents.all (fun e => noVarsL e.Ps && M.eqs.any (eqOkB f e)) &&
    decide (ents.map (·.Ps)).Nodup &&
    M.eqs.all (fun q => decide (topOp q.lhs ≠ some x) ||
      ents.any fun e => eqOkB f e q) &&
    plainB M x && x != "-_" && M.ops.all (fun o => o.name != x || !o.attrs.any isSpecialB) &&
    !(rlHeads M).contains x && (rlHeads M).all (fun g => !R.encName g)

/-- The Maude names the translator gives the IL name `x`: `_` becomes `-`, and a name taken by
the backend gets the prefix `spectec-` (`translator/prescan.ml`, `fresh_name`). Only a search
order: whichever operator passes `closedOkB` is proved correct. -/
def opNames (x : Id) : List Name := ["spectec-" ++ atomName x, atomName x]

/-- An operator `g` with `n` arguments, with the result sort of its declaration. -/
def opOf (M : Module) (n : Nat) (g : Name) : Option (Name × Name) :=
  (M.ops.find? (fun o => o.name == g && o.domain.length == n)).map (g, ·.range)

/-- The Maude operator of an accepted definition. -/
def closedEntry (st : Store) (M : Module) (R : Rep) (x : Id) : Option (Name × Name) :=
  match lookupFun st x with
  | none => none
  | some d =>
    match d.cls.mapM (entOf st R (paramTypes d.ps) d.t) with
    | none => none
    | some ents =>
      (opNames x).findSome? fun g =>
        (opOf M d.ps.length g).bind fun f => if closedOkB M R f.1 f d.ps ents then some f else none

/-- Why a clause is not accepted (for the report). -/
def clauseReason (st : Store) (R : Rep) (τs : List Typ) (t : Typ) : Clause → Option String
  | .mk (_ :: _) _ _ => some "a clause with variables (step 9c)"
  | .mk [] _ (.mk _ (_ :: _)) => some "a clause with premises"
  | .mk [] as (.mk r []) =>
    match as.mapM expArg? with
    | none => some "a non-expression argument"
    | some ps =>
      if ps.length ≠ τs.length then some "a non-expression parameter"
      else if !(ckBL st ps && ckB st r) then
        some "a pattern or result that is not data checked by INJ (records, operators, unchecked cases with premises)"
      else if ((ps.zip τs).mapM fun p => encOwn R fuel p.2 (chk p.1)).isNone then
        some "a pattern without a representation at its parameter type"
      else if (encOwn R fuel t (chk r)).isNone then some "a result without a representation at the result type"
      else none

/-- Why a definition is not accepted (for the report; not part of the proof). -/
def reason (st : Store) (M : Module) (R : Rep) (x : Id) : String :=
  match lookupFun st x with
  | none => "no definition"
  | some d =>
    if d.cls.isEmpty then "no clauses (hint(builtin))"
    else match d.cls.findSome? (clauseReason st R (paramTypes d.ps) d.t) with
    | some r => r
    | none =>
      match (opNames x).findSome? (opOf M d.ps.length) with
      | none => s!"no Maude operator {opNames x} with {d.ps.length} arguments"
      | some f =>
        let x := f.1
        match d.cls.mapM (entOf st R (paramTypes d.ps) d.t) with
        | none => "?"
        | some ents =>
          if !d.ps.all (paramOkB (cover R)) then "a parameter type without a value encoding"
          else if !ents.all (fun e => M.eqs.any (eqOkB f e)) then
            "a clause without its Maude equation `eq f(P*) = R .`"
          else if !ents.all (fun e => noVarsL e.Ps) then "?"
          else if !decide (ents.map (·.Ps)).Nodup then "two clauses with the same patterns"
          else if !M.eqs.all (fun q => decide (topOp q.lhs ≠ some x) ||
              ents.any fun e => eqOkB f e q) then
            "another Maude equation for the operator (not one of the clauses' equations)"
          else if !plainB M x then "the operator has axioms"
          else if !M.ops.all (fun o => o.name != x || !o.attrs.any isSpecialB) then "the operator is built in"
          else if (rlHeads M).contains x then "the operator heads a rule"
          else if !(rlHeads M).all (fun g => !R.encName g) then "a rule head is a constructor of the encoding"
          else "accepted"

end Closed

def cert (st : Store) (M : Module) (R : Rep) : Cert where
  enc := Enc R .own
  defOp := closedEntry st M R
  relMode := fun _ => none
  inputTypes := inputs (cover R)

def check (S : IL.Script) (M : Module) : Except String Cert :=
  match FromIL.script S with
  | .error e => .error s!"toFormal: {e}"
  | .ok F =>
    let st := FromIL.storeOf F
    if moduleOk M then
      match table S st M with
      | none => .error "no identity element for `__`, or for `_;_` at the argument sort of `{_}`"
      | some R =>
        if encOkB M R (cover R) then .ok (cert st M R)
        else .error "the Maude module violates the conditions of `encOkB`"
    else .error "the Maude module violates the conditions of `moduleOk`"

/-! ## Soundness -/

/-! ### The table is built from the store -/

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_some hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

mutual
theorem typOkB_sound {C : List Id} : ∀ t, typOkB C t = true → TypOk C t
  | .op (.num .nat), _ => .nat
  | .op (.num .int), _ => .int
  | .op .bool, _ => .bool
  | .op (.num .rat), h | .op (.num .real), h | .op .text, h => by
    simp [typOkB] at h
  | .iter t .star, h => .star (typOkB_sound t (by simpa [typOkB] using h))
  | .iter t .plus, h => .plus (typOkB_sound t (by simpa [typOkB] using h))
  | .iter t .quest, h => .quest (typOkB_sound t (by simpa [typOkB] using h))
  | .iter _ (.sup _ _), h => by simp [typOkB] at h
  | .tup tbs, h => .tup (tbsOkB_sound tbs (by simpa [typOkB] using h))
  | .var x _, h => .var (by simpa [typOkB] using h)
  | .match_ .., h => by simp [typOkB] at h
theorem tbsOkB_sound {C : List Id} : ∀ tbs, tbsOkB C tbs = true → ∀ tb ∈ tbs, TypOk C tb.t
  | [], _, _, hb => by simp at hb
  | .mk y t :: tbs, h, tb, hb => by
    simp only [tbsOkB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact typOkB_sound t h.1
    · exact tbsOkB_sound tbs h.2 tb hb
end

theorem mkCase_ok {M : Module} {tys : List Id} {C : List Id} {m : Mixop} {t' : Typ} {qp : QuantPrems}
    {c : Case} (h : mkCase M tys (.mk m (.mk t' qp)) = some c)
    (hc : caseCompsOkB C c = true) : CaseOk C m t' c := by
  simp only [mkCase] at h
  split_ifs at h
  · split at h
    · cases h
      exact ⟨rfl, ⟨_, rfl, rfl⟩, typOkB_sound _ hc⟩
    · cases h
      exact ⟨rfl, rfl, typOkB_sound _ hc⟩
  · obtain ⟨⟨op, srt⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [caseCompsOkB, List.all_eq_true] at hc
    refine ⟨rfl, ?_, fun a ha => typOkB_sound a (hc a ha)⟩
    cases t' <;> simp [caseArgs]

theorem famCase_ok {M : Module} {tys : List Id} {C : List Id} {m : Mixop} {t' : Typ} {qp : QuantPrems}
    {c : Case} (h : famCase M tys (.mk m (.mk t' qp)) = some c)
    (hc : caseCompsOkB C c = true) : CaseOk C m t' c := by
  simp only [famCase] at h
  split_ifs at h
  · split at h
    · cases h; exact ⟨rfl, _, rfl, rfl⟩
    · cases h
  · exact mkCase_ok h hc

theorem famCases_cov {M : Module} {tys : List Id} {st : Store} {C : List Id} {cs : List Case}
    (hC : ∀ c ∈ cs, caseCompsOkB C c = true) : ∀ (k : Nat) {t : Typ} {l : List Case},
    famCases M tys st k t = some l → (∀ c ∈ l, c ∈ cs) → Cov st C cs t
  | 0, _, _, h, _ => by simp [famCases] at h
  | k + 1, t, l, h, hl => by
    unfold famCases at h
    split at h
    · cases ‹_ = _›
    · rename_i x as hk
      cases hk
      split at h
      · rename_i ps insts hx
        split_ifs at h
        obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
        refine .var hx (fun qs ias t hi => ?_) (fun qs ias tcs hi m t' qp hm => ?_) fun qs ias tfs hi => ?_
        · obtain ⟨l', hl', he⟩ := mapM_some hls _ hi
          exact famCases_cov hC k he fun c hc => hl c (List.mem_flatten.mpr ⟨l', hl', hc⟩)
        · obtain ⟨l', hl', he⟩ := mapM_some hls _ hi
          obtain ⟨c, hc, hmk⟩ := mapM_some he _ hm
          have hcs := hl c (List.mem_flatten.mpr ⟨l', hl', hc⟩)
          exact ⟨c, hcs, famCase_ok hmk (hC c hcs)⟩
        · obtain ⟨l', _, he⟩ := mapM_some hls _ hi
          cases he
      · cases h
    · cases h

theorem shape_ok {st : Store} {M : Module} {C : List Id} {x : Id} {sh : Shape}
    (he : entryOf st M x = some sh) (hc : compsOkB C sh = true) : ShapeOk st C x sh := by
  unfold entryOf at he
  split at he
  · rename_i ps qs ias dt hl
    split_ifs at he
    cases dt with
    | alias_ t =>
      cases he
      exact ⟨⟨_, _, _, hl⟩, typOkB_sound _ hc⟩
    | struct tfs =>
      cases he
      simp only [compsOkB, List.all_eq_true] at hc
      exact ⟨tfs, ⟨_, _, _, hl⟩, rfl, fun f hf => typOkB_sound _ (hc f hf)⟩
    | variant tcs =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [compsOkB, List.all_eq_true] at hc
      refine .var hl (fun _ _ _ h => by simp at h) (fun _ _ tcs' h m t' qp hm => ?_) fun _ _ _ h => by simp at h
      simp at h
      obtain ⟨-, -, rfl⟩ := h
      obtain ⟨c, hc', hmk⟩ := mapM_some hcs _ hm
      exact ⟨c, hc', mkCase_ok hmk (hc c hc')⟩
  · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [compsOkB, List.all_eq_true] at hc
    exact famCases_cov hc 10 hcs fun c hc => mem_dedupC.mpr hc
  · cases he

theorem semiFix_sub {M : Module} {shapes : List (Id × Shape)} : ∀ p ∈ semiFix M shapes, p ∈ shapes := by
  unfold semiFix
  generalize List.range 4 = l
  induction l generalizing shapes with
  | nil => simp
  | cons a l ih => intro p hp; exact (List.mem_filter.mp (ih p hp)).1

theorem table_spec {S : IL.Script} {st : Store} {M : Module} {R : Rep} (h : table S st M = some R) :
    R.nilT ∈ idElems M ∧ R.emptyT ∈ idElems M ∧
      (∀ p ∈ R.shapes, localOkB M (storedTypes S) p = true) ∧
      ∀ x sh, R.shape x = some sh → entryOf st M x = some sh := by
  unfold table at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨nilT, hn, recS, _, emptyT, he, rfl⟩ := h
  refine ⟨idOf_mem hn, idOf_mem he, fun p hp => (List.mem_filter.mp (semiFix_sub p hp)).2, fun x sh hx => ?_⟩
  have hm := (List.mem_filter.mp (semiFix_sub _ (lookup_mem hx))).1
  obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hm
  obtain ⟨sh', hsh', hp⟩ := Option.map_eq_some_iff.mp hy
  cases hp
  exact hsh'

theorem table_repOk {st : Store} {M : Module} {R : Rep} {C : List Id}
    (hsh : ∀ x sh, R.shape x = some sh → entryOf st M x = some sh) (h : encOkB M R C = true) :
    RepOk st R C := by
  simp only [encOkB, Bool.and_eq_true, List.all_eq_true] at h
  intro x hx
  have := h.1.2 x hx
  unfold shapeOkB at this
  split at this
  · rename_i sh hs
    exact ⟨sh, hs, shape_ok (hsh x sh hs) this⟩
  · cases this

theorem encOkB_class {M : Module} {R : Rep} {C : List Id} (h : encOkB M R C = true) :
    classOkB R = true := by
  simp only [encOkB, Bool.and_eq_true] at h
  exact h.1.1.2

section ClosedSound
open DefIL DefMaude

theorem mapM_expArg {as : List Arg} {ps : List Exp} (h : as.mapM expArg? = some ps) : as = ps.map .exp := by
  obtain ⟨hl, hi⟩ := mapM_idx h
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  have := hi i h₁ (by omega)
  simp only [List.getElem_map]
  cases ha : as[i] <;> simp [ha, expArg?] at this
  rw [this]

theorem entOf_sound {st : Store} {R : Rep} {τs : List Typ} {t : Typ} {c : Clause} {e : Ent}
    (h : entOf st R τs t c = some e) :
    c = e.clause ∧ e.ps.length = τs.length ∧ (∀ p ∈ e.ps, Ck st p) ∧ Ck st e.r ∧
      e.Ps.length = e.ps.length ∧
      (∀ i (h₁ : i < τs.length) (h₂ : i < e.ps.length) (h₃ : i < e.Ps.length),
        Enc R .own τs[i] (chk e.ps[i]) e.Ps[i]) ∧ Enc R .own t (chk e.r) e.Rt := by
  unfold entOf at h
  split at h
  · rename_i as r
    split at h
    · cases h
    · rename_i ps hps
      split_ifs at h with hc
      split at h
      · rename_i Ps Rt hP hR
        cases h
        obtain ⟨hlen, hck, hckr⟩ := hc
        obtain ⟨hl, hi⟩ := mapM_idx hP
        simp only [List.length_zip, hlen, Nat.min_self] at hl
        refine ⟨by rw [mapM_expArg hps]; rfl, hlen, ckBL_sound _ hck, ckB_sound _ hckr, by simp; omega,
          fun i h₁ h₂ h₃ => ?_, encOwn_sound _ hR⟩
        have := hi i (by simp [hlen]; omega) h₃
        simp only [List.getElem_zip] at this
        exact encOwn_sound _ this
      · cases h
  · cases h

theorem mapM_mem {α β : Type} {g : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM g = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, g x = some y := by
  intro y hy
  obtain ⟨hl, hi⟩ := mapM_idx h
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hy
  exact ⟨xs[i], List.getElem_mem _, hi i (by omega) hi'⟩

theorem mapM_map_eq {α β : Type} {g : α → Option β} {k : β → α} {xs : List α} {ys : List β}
    (h : xs.mapM g = some ys) (hk : ∀ x y, g x = some y → x = k y) : xs = ys.map k := by
  obtain ⟨hl, hi⟩ := mapM_idx h
  exact List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simpa using hk _ _ (hi i h₁ (by omega))

theorem inputs_ok {C : List Id} {τ : Typ} (h : τ ∈ inputs C) : TypOk C τ := by
  simp only [inputs, List.mem_cons, List.mem_append, List.mem_map] at h
  rcases h with rfl | rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [.nat, .bool, .star .nat, .var hx, .star (.var hx)]

theorem closedEntry_sound {st : Store} {M : Module} {R : Rep} {x : Id} {f : Name × Name}
    (h : closedEntry st M R x = some f) :
    ∃ ps t ents, ClosedOk st M R (inputs (cover R)) x f ps t ents := by
  unfold closedEntry at h
  split at h
  · cases h
  · rename_i d hd
    split at h
    · cases h
    · rename_i ents hents
      obtain ⟨g, _, hg⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨f', _, hg⟩ := Option.bind_eq_some_iff.mp hg
      split_ifs at hg with hb
      cases hg
      simp only [closedOkB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
        List.contains_eq_mem, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hps⟩, hall⟩, hnodup⟩, hfeq⟩, hplain⟩, hneg⟩, hspec⟩, hrl⟩, hrlenc⟩ := hb
      have hcls : d.cls = ents.map Ent.clause :=
        mapM_map_eq hents fun c e he => (entOf_sound he).1
      refine ⟨d.ps, d.t, ents, ?_⟩
      refine
        { hl := by rw [hd, ← hcls]
          hne := hne
          hexp := fun p hp => ?_
          hin := fun y τ hp => ?_
          hent := fun e he => ?_
          hnodup := hnodup
          hfeq := fun q hq htop => ?_
          hplain := plainB_sound hplain
          hneg := hneg
          hspec := fun o' ho' hn hsp => ?_
          hrl := fun hr => ?_
          hrlenc := fun g hg => ?_ }
      · have := hps _ hp
        cases p <;> simp_all [paramOkB, isExpParam]
      · have := hps _ hp
        match τ, this with
        | .var y' [], hc => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨y', by simpa [paramOkB] using hc, rfl⟩))))
        | .op (.num .nat), _ => exact List.mem_cons_self
        | .op .bool, _ => exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain ⟨c, _, hc⟩ := mapM_mem hents e he
        obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := entOf_sound hc
        obtain ⟨hv, q, hq, hqb⟩ := hall e he
        simp only [eqOkB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at hqb
        obtain ⟨⟨⟨hl, hr⟩, hc'⟩, hoq⟩ := hqb
        refine ⟨h1, h2, h3, h4, h5, h6, hv, q, hq, hl, hr, hc', fun hio => ?_⟩
        have : q.attrs.any isOwiseB = true := List.any_eq_true.mpr ⟨_, hio, rfl⟩
        simp [this] at hoq
      · rcases hfeq q hq with h' | ⟨e, he, hqb⟩
        · exact absurd htop h'
        · simp only [eqOkB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
            Bool.not_eq_true'] at hqb
          obtain ⟨⟨⟨hl, _⟩, _⟩, hoq⟩ := hqb
          refine ⟨fun hio => ?_, e, he, hl⟩
          have : q.attrs.any isOwiseB = true := List.any_eq_true.mpr ⟨_, hio, rfl⟩
          simp [this] at hoq
      · obtain ⟨hs, hsp⟩ := hsp
        rcases hspec o' ho' with h' | h'
        · exact h' hn
        · have : o'.attrs.any isSpecialB = true := List.any_eq_true.mpr ⟨_, hsp, rfl⟩
          simp [this] at h'
      · exact hrl (rlHead_mem hr)
      · simpa using hrlenc g (rlHead_mem hg)

end ClosedSound

theorem check_sound : CheckSound check := by
  intro S M c hc E O V hE _ _
  unfold check at hc
  split at hc
  · cases hc
  · rename_i F hF
    simp only at hc
    split at hc
    · rename_i hok
      have hM := moduleOk_sound hok
      split at hc
      · cases hc
      · rename_i R hR
        split at hc
        · rename_i henc
          cases hc
          obtain ⟨hn, he, hs, hsh⟩ := table_spec hR
          have hwf := table_wf hs (encOkB_class henc)
          have hmo := table_mod hs hn he henc
          refine ⟨F, hF, ?_, ?_, ?_⟩
          · refine encOk rfl hwf hmo (table_repOk hsh henc) ?_ hE hM.eqPos hM.eqRooted
              (table_names henc)
            intro τ hτ
            exact inputs_ok hτ
          · intro x f hf _
            obtain ⟨ps, t, ents, hok⟩ := closedEntry_sound hf
            exact DefMaude.closed_correct hE hM.eqPos hM.eqRooted hM.rlPos hM.rlRooted hwf hmo
              (table_names henc) rfl hok O.fresh O.bi
          · intro x m hm; simp [cert] at hm
        · cases hc
    · cases hc

end Check
