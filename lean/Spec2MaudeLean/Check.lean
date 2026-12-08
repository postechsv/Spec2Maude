import Spec2MaudeLean.Goal
import Spec2MaudeLean.Maude.Invariant
import Spec2MaudeLean.Encode

/-!
# `check` (steps 7-8 of `PLAN.md`)

A checker with a complete soundness proof (`check_sound : CheckSound check`, no `sorry`).

* Values (step 8): the certificate encodes IL values as in `Encode.lean` (`Enc R .own`), over
  a representation table `R` read off the store and the module (`table`). The covered types
  (`cover`) are the certificate's input types. `encOkB` decides, with soundness lemmas, the
  conditions of `Encode.encOk`.
* Definitions (step 7): a nullary definition with one clause and no premises whose body is a
  natural number, `def $x : nat = n` (formal IL: `fun_ x [] nat [CLAUSE [] [] (NUM n) []]`),
  translated to an unconditional, non-`owise` equation `eq x = n` with `n` a natural number
  literal (`0`, `s_(0)`, `s_^k(0)`). In Wasm 1.0/2.0/3.0 this is `$Ki = 1024`. Every other
  definition gets `defOp = none` (rejected, with a reason from `reason`); `relMode` is empty.

What makes the Maude side work for the whole module (`moduleOk`, decided by `Bool`
functions with soundness lemmas): every left-hand side has an operator on top, no equation,
rule or built-in starts at `0`, `s_`, `s_^k`, and no axiom can delete their occurrences
(`PosOk`) or change their `s_`-weight (`MeasureOk`). Then literals are canonical, no rule
applies to them, and different literals are different modulo `A`
(`Maude/Invariant.lean`). The IL side is an inversion of the formal semantics: from
`CALL x` only `MATCH [] WITH [CLAUSE [] [] n]` and then `n` are reachable.
-/

namespace Check

open Formal Maude Goal

/-! ## IL side: `$x = n` evaluates to `n` and nothing else -/

section IL
variable {Fresh : Id → Prop} {Bi : Builtins}

/-- The only clause of `def $x = n`. -/
def cl (n : Nat) : Clause := .mk [] [] (.mk (.num (.nat n)) [])

theorem no_stepExp_num {S : Store} {m : Num} {r} : ¬ Holds Fresh Bi (.stepExp S (.num m) r) := by
  intro h; cases h

theorem no_plain_nil {S l r} (h : Holds Fresh Bi (.stepArgmatchPlain S l r)) (hl : l = []) : False := by
  cases h <;> simp at hl

theorem no_stepArgmatch_nil {S qs l s qs' r} (h : Holds Fresh Bi (.stepArgmatch S qs l s qs' r))
    (hl : l = []) : False := by
  cases h <;> (try simp at hl) <;> exact no_plain_nil (by assumption) hl

theorem no_stepPrems_nil {S l s r} (h : Holds Fresh Bi (.stepPrems S l s r)) (hl : l = []) : False := by
  cases h <;> simp at hl

theorem no_stepClause {S n r} : ¬ Holds Fresh Bi (.stepClause S (cl n) r) := by
  intro h
  generalize hc : cl n = c at h
  cases h with
  | stepClause_CLAUSE_ctx1 hn _ | stepClause_CLAUSE_ctx_fail1 hn _ =>
    simp [cl] at hc; simp [hc.1] at hn
  | stepClause_CLAUSE_ctx2 hn _ | stepClause_CLAUSE_ctx_fail2 hn _ =>
    simp [cl] at hc; simp [hc.2.1] at hn
  | stepClause_CLAUSE_ctx3 h | stepClause_CLAUSE_ctx_fail3 h =>
    simp [cl] at hc; exact no_stepExp_num (hc.2.2.1 ▸ h)
  | stepClause_CLAUSE_ctx4 h _ | stepClause_CLAUSE_ctx_fail4 h =>
    simp [cl] at hc; exact no_stepPrems_nil h hc.2.2.2

theorem substR_expprems_num {s m epr'} (h : SubstR Fresh (.expprems s (.mk (.num m) []) epr')) :
    epr' = .mk (.num m) [] := by
  cases h with
  | expprems h₁ h₂ hl _ =>
    cases h₁
    cases h₂
    simp at hl
    rw [List.length_eq_zero_iff.mp hl.symm]

/-- `MATCH [] WITH [CLAUSE [] [] n]` steps to itself (`MATCH-guess` with no quantifiers) or
to `n` (`MATCH-true`). -/
theorem step_match {S n e'} (h : Holds Fresh Bi (.stepExp S (.match_ [] [cl n]) (some e'))) :
    e' = .match_ [] [cl n] ∨ e' = .num (.nat n) := by
  generalize he : Exp.match_ [] [cl n] = e at h
  cases h <;> simp [cl] at he
  case stepExp_MATCH_match =>
    obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := he
    exact (no_stepArgmatch_nil ‹Holds _ _ (J.stepArgmatch _ _ _ _ _ _)› (by simp)).elim
  case stepExp_MATCH_match_fail =>
    obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := he
    exact (no_stepArgmatch_nil ‹Holds _ _ (J.stepArgmatch _ _ _ _ _ _)› (by simp)).elim
  case stepExp_MATCH_guess hl _ h₃ _ =>
    obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := he
    rw [substR_expprems_num h₃, List.length_eq_zero_iff.mp hl.symm]
    simp
  case stepExp_MATCH_true =>
    obtain ⟨rfl, rfl⟩ := he; simp
  case stepExp_MATCH_ctx1 hn _ =>
    obtain ⟨rfl, rfl⟩ := he; simp at hn
  case stepExp_MATCH_ctx2 k hn h =>
    obtain ⟨rfl, rfl⟩ := he
    match k, hn with
    | 0, hn => cases hn; exact (no_stepClause h).elim

theorem step_call {S x t n e'} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩)
    (h : Holds Fresh Bi (.stepExp S (.call x []) (some e'))) : e' = .match_ [] [cl n] := by
  generalize he : Exp.call x [] = e at h
  cases h <;> simp at he
  case stepExp_CALL_apply h =>
    obtain ⟨rfl, rfl⟩ := he; rw [hl] at h; cases h; rfl
  case stepExp_CALL_builtin =>
    obtain ⟨rfl, rfl⟩ := he; simp_all
  case stepExp_CALL_ctx hn _ =>
    obtain ⟨rfl, rfl⟩ := he; simp at hn

/-- What `CALL x` can reach. -/
def Reach (x : Id) (n : Nat) (e : Exp) : Prop :=
  e = .call x [] ∨ e = .match_ [] [cl n] ∨ e = .num (.nat n)

theorem reach_step {S x t n e e'} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩)
    (h : Holds Fresh Bi (.stepExp S e (some e'))) (hr : Reach x n e) : Reach x n e' := by
  rcases hr with rfl | rfl | rfl
  · exact .inr (.inl (step_call hl h))
  · rcases step_match h with h | h <;> simp [Reach, h]
  · exact (no_stepExp_num h).elim

theorem reach_reduce' {S x t n} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩) {j}
    (h : Holds Fresh Bi j) : ∀ {e w}, j = .reduceExp S e (some w) → Reach x n e → Reach x n w := by
  induction h with
  | reduceExp_refl => intro e w hj hr; cases hj; exact hr
  | reduceExp_step h₁ _ _ ih₂ => intro e w hj hr; cases hj; exact ih₂ rfl (reach_step hl h₁ hr)
  | _ => intro e w hj; cases hj

/-- `$x` evaluates to `n` and only to `n`. -/
theorem callEval_const {S x t n v} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩) :
    CallEval Fresh Bi S x [] v ↔ v = .num (.nat n) := by
  constructor
  · rintro ⟨h, hv⟩
    rcases reach_reduce' hl h rfl (.inl rfl) with rfl | rfl | rfl
    · cases hv
    · cases hv
    · rfl
  · rintro rfl
    exact ⟨.reduceExp_step (.stepExp_CALL_apply hl) (.reduceExp_step .stepExp_MATCH_true .reduceExp_refl),
      .num _⟩

end IL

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

/-- `def $x : nat = n`: the number `n`. -/
def constNat? : FunDef → Option Nat
  | ⟨[], .op (.num .nat), [.mk [] [] (.mk (.num (.nat n)) [])]⟩ => some n
  | _ => none

theorem constNat?_sound {d : FunDef} {n : Nat} (h : constNat? d = some n) : d = ⟨[], natT, [cl n]⟩ := by
  unfold constNat? at h
  split at h
  · cases h; rfl
  · cases h

def constOf? : Term → Option (Name × Name)
  | .const c s => some (c, s)
  | _ => none

/-- The number a Maude literal stands for. -/
def natLitOf? : Term → Option Nat
  | .const c s => if c = "0" ∧ s = "Zero" then some 0 else none
  | .app f [.const c s] =>
    if c = "0" ∧ s = "Zero" then
      if f = "s_" then some 1
      else match (f.drop 3).toNat? with
        | some k => if 2 ≤ k ∧ f = iterName "s_" k then some k else none
        | none => none
    else none
  | _ => none

theorem natLitOf?_sound {t : Term} {n : Nat} (h : natLitOf? t = some n) : t = natLit n := by
  unfold natLitOf? at h
  split at h
  · split_ifs at h with hc
    cases h; obtain ⟨rfl, rfl⟩ := hc; rfl
  · split_ifs at h with hc hf
    · cases h; obtain ⟨rfl, rfl⟩ := hc; subst hf; rfl
    · split at h
      · split_ifs at h with hk
        cases h; obtain ⟨rfl, rfl⟩ := hc; obtain ⟨hk, rfl⟩ := hk
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rfl
      · cases h
  · cases h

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
non-parametric type with one instance (`rawShapes`), the constructor operator of each variant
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
      | _ => none
    else
      (findCtor M tys m (caseArgs t').1.length).map fun (op, srt) =>
        .ctor m op srt (caseArgs t').1 (caseArgs t').2

def mkShape (M : Module) (tys : List Id) : DefTyp → Option Shape
  | .alias_ t => some (.syn t)
  | .struct tfs => some (.struct (tfs.map fun f => (f.a, f.tp.t)))
  | .variant tcs => (tcs.mapM (mkCase M tys)).map .variant

def typeIds (st : Store) : List Id := (st.typ.map (·.1)).eraseDups

def entryOf (st : Store) (M : Module) (x : Id) : Option Shape :=
  match lookupTyp st x with
  | some ⟨[], [.mk [] [] dt]⟩ => mkShape M (typeIds st) dt
  | _ => none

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
  !assocN M f && !commN M f && !idN M f && f != "s_" && !iterPrefixed "s_" f

def notConstB (op srt : Name) : Term → Bool
  | .const c s => !(c == op && s == srt)
  | _ => true

def ctorOkB (M : Module) : Case → Bool
  | .ctor _ op srt _ _ => op != "__" && plainB M op && (idElems M).all (notConstB op srt)
  | .transp .. => true

def isTranspB : Case → Bool | .transp .. => true | _ => false
def isCtorCaseB : Case → Bool | .ctor .. => true | _ => false

def opsUniqB (cs : List Case) : Bool :=
  cs.all fun c₁ => cs.all fun c₂ => match c₁, c₂ with
    | .ctor m₁ op₁ .., .ctor m₂ op₂ .. => op₁ != op₂ || m₁ == m₂
    | _, _ => true

/-- The conditions of `RepWF` (and `ModOk.ctor`) on one entry. -/
def localOkB (M : Module) (stored : List Id) : Id × Shape → Bool
  | (_, .syn _) => true
  | (_, .variant cs) => decide (cs.map Case.m).Nodup && opsUniqB cs &&
      (!(cs.any isTranspB) || cs.length == 1) && cs.all (ctorOkB M)
  | (x, .struct fs) => !stored.contains x && decide (fs.map (·.1)).Nodup

def clsStep (shapes : List (Id × Shape)) (cls : List (Id × Cls)) : List (Id × Cls) :=
  let R : Rep := ⟨shapes, cls, default, default⟩
  shapes.map fun (x, sh) => (x, match sh with
    | .syn t => R.clsOf t
    | .variant [.transp _ t] => R.clsOf t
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
  let shapes := (rawShapes st M).filter (localOkB M (storedTypes S))
  pure ⟨shapes, clsFix shapes, nilT, emptyT⟩

mutual
def typOkB (C : List Id) : Typ → Bool
  | .op (.num .nat) => true
  | .op .bool => true
  | .iter t .star => typOkB C t
  | .iter t .plus => typOkB C t
  | .iter t .quest => typOkB C t
  | .tup tbs => tbsOkB C tbs
  | .var x [] => C.contains x
  | _ => false
def tbsOkB (C : List Id) : List TypBind → Bool
  | [] => true
  | .mk _ t :: tbs => typOkB C t && tbsOkB C tbs
end

def caseCompsOkB (C : List Id) : Case → Bool
  | .ctor _ _ _ args _ => args.all (typOkB C)
  | .transp _ t => typOkB C t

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
      cs.all (fun | .transp _ t => R.clsOf (.var x []) == R.clsOf t | _ => true) &&
        (!(cs.all isCtorCaseB) || R.clsOf (.var x []) == .other)
    | .struct _ => R.clsOf (.var x []) == .other

def litB : Term → Bool
  | .const c s => !(c == "0" && s == "Zero") && !(c == "true" && s == "Bool") &&
      !(c == "false" && s == "Bool") && s != "Qid"
  | _ => true

def isConstB : Term → Bool | .const .. => true | _ => false

def obsOkB (M : Module) : Bool :=
  (idElems M).all isConstB && M.ops.all (fun d => !(d.attrs.any isIterB) || d.name == "s_") &&
    M.ops.all fun d => !(d.name == "s_" || iterPrefixed "s_" d.name) ||
      !(d.attrs.any fun a => isAssocA a || isCommA a || isIdAttr a)

/-- Everything the encoding needs (`EncOk`) beyond the construction of the table. -/
def encOkB (M : Module) (R : Rep) (C : List Id) : Bool :=
  obsOkB M && ["#_", "seq", "_?", "tuple", "{_}", "field"].all (plainB M) && !commN M "__" &&
    (idElems M).all litB && classOkB R && C.all (shapeOkB R C) &&
    (eqHeads M).all fun g => !R.encName g

/-! ### Soundness of the table checks -/

theorem plainB_sound {M : Module} {f : Name} (h : plainB M f = true) : Plain M f := by
  simp only [plainB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨ha, hc⟩, hi⟩, hs⟩, hp⟩ := h
  exact ⟨ha, hc, hi, hs, hp⟩

theorem idOf_mem {M : Module} {f : Name} {r : Option Name} {e : Term} (h : idOf M f r = some e) :
    e ∈ idElems M := by
  obtain ⟨d, hd, hde⟩ := List.exists_of_findSome?_eq_some h
  split at hde
  · obtain ⟨a, ha, hae⟩ := List.exists_of_findSome?_eq_some hde
    exact List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨a, ha, hae⟩⟩
  · cases hde

theorem obsOkB_sound {M : Module} (h : obsOkB M = true) : ObsOk M := by
  simp only [obsOkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hc, hi⟩, hs⟩ := h
  refine ⟨fun e he => ?_, fun d hd ha => ?_, fun f hf => ?_⟩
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
    (cs.map Case.m).Nodup ∧ opsUniqB cs = true ∧ (cs.any isTranspB = true → cs.length = 1) ∧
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
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at this
      obtain ⟨h1, h2⟩ := this
      refine ⟨fun m t ht => by simpa using h1 _ ht, fun hall => ?_⟩
      rcases h2 with h2 | h2
      · exfalso
        obtain ⟨c, hc', hcf⟩ := List.all_eq_false.mp h2
        obtain ⟨_, _, _, _, _, rfl⟩ := hall c hc'
        simp [isCtorCaseB] at hcf
      · exact h2

theorem table_mod {M : Module} {stored : List Id} {R : Rep}
    (hs : ∀ p ∈ R.shapes, localOkB M stored p = true) (hn : R.nilT ∈ idElems M)
    (he : R.emptyT ∈ idElems M) (h : encOkB M R C = true) : ModOk M R := by
  simp only [encOkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨ho, hp⟩, hcm⟩, hl⟩, _⟩, _⟩, _⟩ := h
  refine ⟨obsOkB_sound ho, fun f hf => plainB_sound (hp f hf), hcm, hn, he, fun e he' => ?_, ?_⟩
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
    simp only [ctorOkB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, plainB_sound h2, fun hm => ?_⟩
    have := h3 _ hm
    simp [notConstB] at this

theorem table_names {M : Module} {R : Rep} (h : encOkB M R C = true) :
    ∀ g, EqHead M g → R.encName g = false := by
  simp only [encOkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact fun g hg => h.2 g (eqHead_mem hg)

/-! ## The checker -/

/-- The Maude equation for `def $x = n`: `eq x = n`, unconditional, not `owise`. -/
def eqForB (x : Id) (n : Nat) (e : Stmt) : Bool :=
  (match constOf? e.lhs with | some (c, _) => c == x | none => false) &&
    e.cond.isEmpty && !e.attrs.any isOwiseB && natLitOf? e.rhs == some n

/-- The Maude constant of an accepted definition. -/
def defEntry (st : Store) (M : Module) (x : Id) : Option (Name × Name) := do
  let d ← lookupFun st x
  let n ← constNat? d
  let e ← M.eqs.find? (eqForB x n)
  constOf? e.lhs

/-- Why a definition is not accepted (for the report; not part of the proof). -/
def reason (st : Store) (M : Module) (x : Id) : String :=
  match lookupFun st x with
  | none => "no definition"
  | some d => match constNat? d with
    | none => "not of the form `def $x : nat = n` (steps 7-8 cover only these)"
    | some n => match M.eqs.find? (eqForB x n) with
      | none => s!"no unconditional Maude equation `eq {x} = {n}`"
      | some _ => "accepted"

def cert (st : Store) (M : Module) (R : Rep) : Cert where
  enc := Enc R .own
  defOp := defEntry st M
  relMode := fun _ => none
  inputTypes := (cover R).map (.var · [])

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
  | .op .bool, _ => .bool
  | .op (.num .int), h | .op (.num .rat), h | .op (.num .real), h | .op .text, h => by
    simp [typOkB] at h
  | .iter t .star, h => .star (typOkB_sound t (by simpa [typOkB] using h))
  | .iter t .plus, h => .plus (typOkB_sound t (by simpa [typOkB] using h))
  | .iter t .quest, h => .quest (typOkB_sound t (by simpa [typOkB] using h))
  | .iter _ (.sup _ _), h => by simp [typOkB] at h
  | .tup tbs, h => .tup (tbsOkB_sound tbs (by simpa [typOkB] using h))
  | .var x [], h => .var (by simpa [typOkB] using h)
  | .var _ (_ :: _), h => by simp [typOkB] at h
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
  · obtain ⟨⟨op, srt⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [caseCompsOkB, List.all_eq_true] at hc
    refine ⟨rfl, ?_, fun a ha => typOkB_sound a (hc a ha)⟩
    cases t' <;> simp [caseArgs]

theorem shape_ok {st : Store} {M : Module} {C : List Id} {x : Id} {sh : Shape}
    (he : entryOf st M x = some sh) (hc : compsOkB C sh = true) : ShapeOk st C x sh := by
  unfold entryOf at he
  split at he
  · rename_i dt hl
    cases dt with
    | alias_ t =>
      cases he
      exact ⟨hl, typOkB_sound _ hc⟩
    | struct tfs =>
      cases he
      simp only [compsOkB, List.all_eq_true] at hc
      exact ⟨tfs, hl, rfl, fun f hf => typOkB_sound _ (hc f hf)⟩
    | variant tcs =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp he
      refine ⟨tcs, hl, fun m t' qp hm => ?_⟩
      obtain ⟨c, hc', hmk⟩ := mapM_some hcs _ hm
      simp only [compsOkB, List.all_eq_true] at hc
      exact ⟨c, hc', mkCase_ok hmk (hc c hc')⟩
  · cases he

theorem table_spec {S : IL.Script} {st : Store} {M : Module} {R : Rep} (h : table S st M = some R) :
    R.nilT ∈ idElems M ∧ R.emptyT ∈ idElems M ∧
      (∀ p ∈ R.shapes, localOkB M (storedTypes S) p = true) ∧
      ∀ x sh, R.shape x = some sh → entryOf st M x = some sh := by
  unfold table at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨nilT, hn, recS, _, emptyT, he, rfl⟩ := h
  refine ⟨idOf_mem hn, idOf_mem he, fun p hp => (List.mem_filter.mp hp).2, fun x sh hx => ?_⟩
  have hm := (List.mem_filter.mp (lookup_mem hx)).1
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

theorem defEntry_sound {st : Store} {M : Module} {x : Id} {f : Name × Name}
    (h : defEntry st M x = some f) :
    ∃ n e, lookupFun st x = some ⟨[], natT, [cl n]⟩ ∧ e ∈ M.eqs ∧ e.lhs = .const f.1 f.2 ∧
      e.cond = [] ∧ ¬ IsOwise e ∧ e.rhs = natLit n := by
  simp only [defEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, n, hn, e, he, hf⟩ := h
  obtain rfl := constNat?_sound hn
  have hmem := List.mem_of_find?_eq_some he
  have hb := List.find?_some he
  simp only [eqForB, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨⟨⟨_, hc⟩, ho⟩, hr⟩ := hb
  refine ⟨n, e, hd, hmem, ?_, hc, ?_, natLitOf?_sound hr⟩
  · cases hl : e.lhs with
    | const c s => simp only [hl, constOf?, Option.some.injEq] at hf; subst hf; rfl
    | _ => simp [hl, constOf?] at hf
  · intro hio
    have : e.attrs.any isOwiseB = true := List.any_eq_true.mpr ⟨_, hio, rfl⟩
    simp [this] at ho

theorem natLit_subst (σ : Maude.Subst) (n : Nat) : (natLit n).subst σ = natLit n := by
  rcases n with _ | _ | n <;> simp [natLit, Term.subst, Term.substs]

/-- The Maude side of `def $x : nat = n`: `x` has exactly the result `n`. -/
theorem maude_const {st : Store} {M : Module} {E : Engine} {R : Rep} (hE : E.Sound M)
    (hM : ModuleFacts M) (hR : RepWF R) (hMo : ModOk M R)
    {e : Stmt} {c s : Name} {n : Nat} (he : e ∈ M.eqs) (hl : e.lhs = .const c s)
    (hc : e.cond = []) (ho : ¬ IsOwise e) (hr : e.rhs = natLit n) (v : Exp) :
    MaudeResults M E (cert st M R) natT (.const c s) v ↔ v = .num (.nat n) := by
  have hcan := natLit_canonical hE hM.eqPos hM.eqRooted hM.eqNat
  have hstep : EqStep M E (.const c s) (natLit n) := by
    have := EqStep.top (E := E) (EqTop.ordinary (σ := []) (σ' := []) he ho
      ⟨fun _ _ _ h => by simp at h, by rw [hl]; exact .refl⟩ (by rw [hc]; exact .nil))
    rwa [hr, natLit_subst] at this
  obtain ⟨t₀, hred, hax⟩ := hE.red_complete (.step hstep (.ax .refl)) (hcan n)
  constructor
  · rintro ⟨t₁, w, tv, hred', hstar, henc, hw⟩
    rw [hred] at hred'; cases hred'
    have hw' := natLit_star hM.rlPos hM.rlRooted hM.rlNat (.symm hax) hstar
    subst hw'
    have hs := enc_inj hR hMo (.nat n) henc (axEq_obs hMo.obsOk (.trans hax hw))
    cases hs
    rfl
  · rintro rfl
    exact ⟨t₀, t₀, natLit n, hred, .refl, .nat n, .symm hax⟩

theorem check_sound : CheckSound check := by
  intro S M c hc E O hE _ _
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
            simp only [cert, List.mem_map] at hτ
            obtain ⟨x, hx, rfl⟩ := hτ
            exact .var hx
          · intro x f hf _
            obtain ⟨n, e, hl, he', hlhs, hcond, ho, hr⟩ := defEntry_sound hf
            refine ⟨_, hl, by simp, ?_⟩
            rintro vs ts hlen ⟨_, hlen', _⟩ v
            have hvs : vs = [] := List.length_eq_zero_iff.mp hlen
            subst hvs
            have hts : ts = [] := List.length_eq_zero_iff.mp hlen'.symm
            subst hts
            obtain ⟨c', s'⟩ := f
            rw [show callTerm (c', s') [] = .const c' s' from rfl,
              maude_const hE hM hwf hmo he' hlhs hcond ho hr v, List.map_nil, callEval_const hl]
          · intro x m hm; simp [cert] at hm
        · cases hc
    · cases hc

end Check
