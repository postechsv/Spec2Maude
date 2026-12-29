import Spec2MaudeLean.Maude.Invariant
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.String.Basic

/-!
# A normal form modulo the axioms

`obs M t` is a normal form of the term `t` for the operator axioms of `M` (`assoc`, `comm`,
identities, `iter` of `s_`), and it is invariant under `AxEq` (`axEq_obs`). Two terms with
different normal forms are therefore different modulo `A`; `Encode.lean` uses this to show
that the value encoding is injective.

The normal form reads the axioms by operator *name* and ignores the kind conditions of
`AxEq`, so it identifies more than `AxEq` (e.g. it sorts the arguments of `_;_` because the
`ZeroArray` operator `_;_` is `comm`). That is enough for invariance. All identity elements
become one observation `unit`; this needs the identity elements to be constants (`ObsOk`).

* `assoc f`: nested `f` arguments are spliced into one argument list;
* identity of `f`: `unit` arguments are removed; no argument left gives `unit`, one gives
  that argument;
* `comm f`: the argument list is sorted (an order on observations from an injective
  serialization `ser`);
* `s_`, `s_^k`: a chain of `k` applications is `it (k - 1)`.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

/-! ## Observations -/

inductive Obs where
  | var (x s : Name)
  | const (c s : Name)
  /-- Every identity element. -/
  | unit
  /-- `s_^(n+1)(o)`. -/
  | it (n : Nat) (o : Obs)
  | app (f : Name) (os : List Obs)
  deriving Inhabited

mutual
def ser : Obs → List String
  | .var x s => ["v", x, s]
  | .const c s => ["c", c, s]
  | .unit => ["u"]
  | .it n o => "i" :: toString n :: ser o
  | .app f os => "a" :: f :: serL os ++ [")"]
def serL : List Obs → List String
  | [] => []
  | o :: os => ser o ++ serL os
end

theorem ser_head (o : Obs) : ∃ h r, ser o = h :: r ∧ h ≠ ")" := by
  cases o <;> simp [ser]

mutual
theorem ser_pre : ∀ (a b : Obs) (r r' : List String), ser a ++ r = ser b ++ r' → a = b ∧ r = r'
  | .var x s, b, r, r', h => by
    cases b <;> simp [ser] at h ⊢ <;> (try simp_all)
  | .const c s, b, r, r', h => by
    cases b <;> simp [ser] at h ⊢ <;> (try simp_all)
  | .unit, b, r, r', h => by
    cases b <;> simp [ser] at h ⊢ <;> (try simp_all)
  | .it n o, b, r, r', h => by
    cases b with
    | it m o' =>
      simp only [ser, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hn, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ser_pre o o' r r' h
      exact ⟨by rw [natToString_inj hn], rfl⟩
    | _ => simp [ser] at h
  | .app f os, b, r, r', h => by
    cases b with
    | app g os' =>
      simp only [ser, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := serL_pre os os' r r' h
      exact ⟨rfl, rfl⟩
    | _ => simp [ser] at h
theorem serL_pre : ∀ (as bs : List Obs) (r r' : List String),
    serL as ++ ")" :: r = serL bs ++ ")" :: r' → as = bs ∧ r = r'
  | [], [], r, r', h => by simpa [serL] using h
  | [], b :: bs, r, r', h => by
    obtain ⟨x, y, hx, hne⟩ := ser_head b
    simp [serL, hx] at h; exact absurd h.1.symm hne
  | a :: as, [], r, r', h => by
    obtain ⟨x, y, hx, hne⟩ := ser_head a
    simp [serL, hx] at h; exact absurd h.1 hne
  | a :: as, b :: bs, r, r', h => by
    simp only [serL, List.append_assoc] at h
    obtain ⟨rfl, h⟩ := ser_pre a b _ _ h
    obtain ⟨rfl, rfl⟩ := serL_pre as bs r r' (List.append_cancel_left h)
    exact ⟨rfl, rfl⟩
end

theorem ser_inj : Function.Injective ser := fun a b h =>
  (ser_pre a b [] [] (by simpa using h)).1

instance : LinearOrder Obs := LinearOrder.lift' ser ser_inj

/-- Sorting, for the arguments of `comm` operators. -/
def sortO (l : List Obs) : List Obs := l.insertionSort (· ≤ ·)

theorem sortO_perm (l : List Obs) : (sortO l).Perm l := List.perm_insertionSort _ _

theorem sortO_sorted (l : List Obs) : (sortO l).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _

theorem sortO_eq_of_perm {l₁ l₂ : List Obs} (h : l₁.Perm l₂) : sortO l₁ = sortO l₂ :=
  List.Perm.eq_of_pairwise' (sortO_sorted l₁) (sortO_sorted l₂)
    (((sortO_perm l₁).trans h).trans (sortO_perm l₂).symm)

theorem sortO_of_sorted {l : List Obs} (h : l.Pairwise (· ≤ ·)) : sortO l = l :=
  List.Pairwise.insertionSort_eq h

/-! ## Axioms by operator name -/

def isIdAttr : Attr → Bool
  | .id _ | .leftId _ | .rightId _ => true
  | _ => false

def idElemOf : Attr → Option Term
  | .id e | .leftId e | .rightId e => some e
  | _ => none

def isAssocA : Attr → Bool | .assoc => true | _ => false
def isCommA : Attr → Bool | .comm => true | _ => false

def assocN (M : Module) (f : Name) : Bool := M.ops.any fun d => d.name == f && d.attrs.any isAssocA
def commN (M : Module) (f : Name) : Bool := M.ops.any fun d => d.name == f && d.attrs.any isCommA
def idN (M : Module) (f : Name) : Bool := M.ops.any fun d => d.name == f && d.attrs.any isIdAttr

/-- The identity elements of all operators. -/
def idElems (M : Module) : List Term := M.ops.flatMap fun d => d.attrs.filterMap idElemOf


theorem assocN_of {M : Module} {d : OpDecl} {f : Name} (hd : d ∈ M.ops) (hn : d.name = f)
    (ha : Attr.assoc ∈ d.attrs) : assocN M f = true := by
  refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
  simp only [hn, beq_self_eq_true, Bool.true_and]
  exact List.any_eq_true.mpr ⟨_, ha, rfl⟩

theorem commN_of {M : Module} {d : OpDecl} {f : Name} (hd : d ∈ M.ops) (hn : d.name = f)
    (ha : Attr.comm ∈ d.attrs) : commN M f = true := by
  refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
  simp only [hn, beq_self_eq_true, Bool.true_and]
  exact List.any_eq_true.mpr ⟨_, ha, rfl⟩

theorem idN_of {M : Module} {d : OpDecl} {f : Name} {e : Term} (hd : d ∈ M.ops) (hn : d.name = f)
    (he : Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs) :
    idN M f = true := by
  refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
  simp only [hn, beq_self_eq_true, Bool.true_and]
  rcases he with he | he | he <;> exact List.any_eq_true.mpr ⟨_, he, rfl⟩

theorem idElem_mem {M : Module} {d : OpDecl} {e : Term} (hd : d ∈ M.ops)
    (he : Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs) :
    e ∈ idElems M := by
  refine List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ?_⟩
  rcases he with he | he | he <;> exact ⟨_, he, rfl⟩

/-- Sorts connected to those in `K` by one subsort declaration are added. -/
def growKind (M : Module) (K : List Name) : List Name :=
  M.subsorts.foldl (fun K p =>
    let K := if K.contains p.1 && !K.contains p.2 then p.2 :: K else K
    if K.contains p.2 && !K.contains p.1 then p.1 :: K else K) K

def kindSet (M : Module) (R : Name) : Nat → List Name
  | 0 => [R]
  | n + 1 => growKind M (kindSet M R n)

/-- `K` contains `R` and is closed under subsort declarations in both directions. -/
def kindClosedB (M : Module) (R : Name) (K : List Name) : Bool :=
  K.contains R && M.subsorts.all fun p => K.contains p.1 == K.contains p.2

theorem kindClosedB_sound {M : Module} {R s : Name} {K : List Name} (h : kindClosedB M R K = true)
    (hs : SameKind M R s) : s ∈ K := by
  simp only [kindClosedB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hR, hc⟩ := h
  have hR : R ∈ K := by simpa using hR
  clear * - hR hc hs
  induction hs with
  | refl => exact hR
  | up h _ ih => exact ih (by have := hc _ h; simp [hR] at this; exact this)
  | down h _ ih => exact ih (by have := hc _ h; simp [hR] at this; exact this)

/-! ### The overloaded operator `_;_`

`_;_` builds record fields (`assoc id: EMPTY`) and arrays (`assoc comm id: empty`), but a
SpecTec constructor can have the same name (`state ; instr*`). The axioms apply in the kinds of
record fields and arrays only, so `obs` looks at the first argument: outside those kinds, `_;_` is an ordinary operator, observed as `_;_!`. -/

/-- The sorts of the kinds in which `_;_` has axioms: record fields, and arrays (prelude
`ARRAY`). -/
def fieldKind (M : Module) : List Name :=
  (M.ops.filter fun d => d.name == "_;_" && d.attrs.any fun a => isAssocA a || isCommA a || isIdAttr a).flatMap
    fun d => kindSet M (d.domain.headD "") 8

/-- The observation of a term outside the kind of record fields, told by its head. -/
def foreign (M : Module) : Obs → Bool
  | .app g _ => g == "_;_!" ||
      (g != "_;_" && M.ops.all fun d => d.name != g || (!(fieldKind M).contains (baseSort d.range) && d.range != "Universal"))
  | _ => false

/-- The name under which `f(os)` is observed. -/
def tag (M : Module) (f : Name) (os : List Obs) : Name :=
  if f = "_;_" ∧ (os.head?.any (foreign M)) = true then "_;_!" else f

/-- The conditions under which `obs` is invariant. -/
structure ObsOk (M : Module) : Prop where
  /-- Identity elements are constants. -/
  idConst : ∀ e ∈ idElems M, ∃ c s, e = .const c s
  /-- `s_` is the only `iter` operator. -/
  iterS : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name = "s_"
  /-- `s_` and `s_^k` have no other axioms. -/
  sPlain : ∀ f, (f = "s_" ∨ iterPrefixed "s_" f = true) →
    assocN M f = false ∧ commN M f = false ∧ idN M f = false
  /-- `_;_!` is not an operator. -/
  tagNew : ∀ d ∈ M.ops, d.name ≠ "_;_!"
  /-- The kind of record fields is closed. -/
  kind : ∀ s s', SameKind M s s' → s' ∈ fieldKind M → s ∈ fieldKind M
  nk : NoKindSub M
  /-- `_;_` has axioms only on record fields. -/
  semiAx : ∀ d ∈ M.ops, d.name = "_;_" → (∃ a ∈ d.attrs, (isAssocA a || isCommA a || isIdAttr a) = true) →
    baseSort (d.domain.headD "") ∈ fieldKind M
  /-- An operator with a result in the kind of record fields (or of any kind) has no identity,
      except `_;_` on record fields. -/
  semiOps : ∀ d ∈ M.ops, baseSort d.range ∈ fieldKind M ∨ d.range = "Universal" →
    if d.name = "_;_" then d.range ≠ "Universal" ∧ d.domain ≠ [] ∧
        ∀ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal" ∧ s ∈ fieldKind M
    else idN M d.name = false
  /-- Membership axioms say nothing about record fields. -/
  mbs : ∀ q ∈ M.mbs, baseSort q.sort ∉ fieldKind M

/-! ## The normal form -/

open Classical in
/-- `some k` for the operator `s_^k` (`s_` is `s_^1`). -/
noncomputable def iterOf (f : Name) : Option Nat :=
  if f = "s_" then some 1 else if h : ∃ k, 1 ≤ k ∧ iterName "s_" k = f then some (Classical.choose h)
  else none

theorem iterOf_s : iterOf "s_" = some 1 := by simp [iterOf]

theorem iterOf_iterName {k : Nat} (hk : 1 ≤ k) : iterOf (iterName "s_" k) = some k := by
  have h : ∃ k', 1 ≤ k' ∧ iterName "s_" k' = iterName "s_" k := ⟨k, hk, rfl⟩
  rw [iterOf, if_neg (iterName_ne _ _), dif_pos h]
  exact congrArg some (iterName_inj (Classical.choose_spec h).2)

theorem iterOf_some {f : Name} {k : Nat} (h : iterOf f = some k) :
    f = "s_" ∨ iterPrefixed "s_" f = true := by
  unfold iterOf at h
  split_ifs at h with h1 h2
  · exact .inl h1
  · obtain ⟨k', _, rfl⟩ := h2
    exact .inr (iterPrefixed_iterName _ _)

theorem iterOf_none {f : Name} (h1 : f ≠ "s_") (h2 : iterPrefixed "s_" f = false) : iterOf f = none := by
  rw [iterOf, if_neg h1, dif_neg]
  rintro ⟨k, _, rfl⟩
  simp [iterPrefixed_iterName] at h2

/-- `k` more applications of `s_` (`k ≥ 1`). -/
def bump (k : Nat) : Obs → Obs
  | .it n o => .it (n + k) o
  | o => .it (k - 1) o

theorem bump_bump (k : Nat) (hk : 1 ≤ k) (o : Obs) : bump 1 (bump k o) = bump (k + 1) o := by
  cases o <;> simp [bump] <;> omega

def isUnit : Obs → Bool
  | .unit => true
  | _ => false

/-- The arguments `f` contributes when it appears as an argument of `f` (`assoc`). -/
def splice (f : Name) : Obs → List Obs
  | .app g os => if g = f then os else [.app g os]
  | o => [o]

/-- Flatten (`assoc`) and drop identities. -/
def prep (M : Module) (f : Name) (os : List Obs) : List Obs :=
  let os₁ := if assocN M f then os.flatMap (splice f) else os
  if idN M f then os₁.filter (fun o => !isUnit o) else os₁

def sortIf (M : Module) (f : Name) (os : List Obs) : List Obs := if commN M f then sortO os else os

def fin (M : Module) (f : Name) (os : List Obs) : Obs :=
  if idN M f then
    match os with
    | [] => .unit
    | [o] => o
    | _ => .app f os
  else .app f os

def norm (M : Module) (f : Name) (os : List Obs) : Obs := fin M f (sortIf M f (prep M f os))

/-- The observation of `f(as)` from the observations of `as`. -/
noncomputable def obsApp (M : Module) (f : Name) (os : List Obs) : Obs :=
  match iterOf f, os with
  | some k, [o] => bump k o
  | _, os => norm M (tag M f os) os

open Classical in
mutual
noncomputable def obs (M : Module) : Term → Obs
  | .var x s => .var x s
  | .const c s => if Term.const c s ∈ idElems M then .unit else .const c s
  | .app f as => obsApp M f (obsL M as)
noncomputable def obsL (M : Module) : List Term → List Obs
  | [] => []
  | t :: ts => obs M t :: obsL M ts
end

theorem obsL_eq_map (M : Module) (ts : List Term) : obsL M ts = ts.map (obs M) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [obsL, ih]

theorem obsL_append (M : Module) (xs ys : List Term) : obsL M (xs ++ ys) = obsL M xs ++ obsL M ys := by
  simp [obsL_eq_map]

/-! ## Normal observations -/

def IsAppOf (f : Name) : Obs → Prop
  | .app g _ => g = f
  | _ => False

/-- What `obs` produces: `app f os` is flattened, without identities, and sorted, as the
axioms of `f` require. -/
inductive NormalO (M : Module) : Obs → Prop where
  | var {x s : Name} : NormalO M (.var x s)
  | const {c s : Name} : NormalO M (.const c s)
  | unit : NormalO M .unit
  | it {n : Nat} {o : Obs} (h : NormalO M o) : NormalO M (.it n o)
  | app {f : Name} {os : List Obs} (hc : ∀ c ∈ os, NormalO M c) (ha : assocN M f = true → ∀ c ∈ os, ¬ IsAppOf f c)
      (hi : idN M f = true → (∀ c ∈ os, isUnit c = false) ∧ 2 ≤ os.length)
      (hs : commN M f = true → os.Pairwise (· ≤ ·)) : NormalO M (.app f os)

theorem normal_children {M : Module} {f : Name} {os : List Obs} (h : NormalO M (.app f os)) :
    ∀ c ∈ os, NormalO M c := by
  cases h; assumption

theorem bump_normal {M : Module} {k : Nat} {o : Obs} (h : NormalO M o) : NormalO M (bump k o) := by
  cases o with
  | it n o' => cases h with | it h' => exact .it h'
  | _ => exact .it h

theorem splice_normal {M : Module} {f : Name} {o : Obs} (h : NormalO M o) :
    ∀ c ∈ splice f o, NormalO M c := by
  intro c hc
  cases o with
  | app g os =>
    simp only [splice] at hc
    split_ifs at hc with hg
    · exact normal_children h c hc
    · simp at hc; subst hc; exact h
  | _ => simp [splice] at hc; subst hc; exact h

/-- Elements of `splice f o` for a normal `o` are not `f`-applications (if `f` is `assoc`). -/
theorem splice_notApp {M : Module} {f : Name} (hA : assocN M f = true) {o : Obs} (h : NormalO M o) :
    ∀ c ∈ splice f o, ¬ IsAppOf f c := by
  intro c hc
  cases o with
  | app g os =>
    simp only [splice] at hc
    split_ifs at hc with hg
    · subst hg; cases h with
      | app _ ha _ _ => exact ha hA c hc
    · simp at hc; subst hc; simpa [IsAppOf] using hg
  | _ => simp [splice] at hc; subst hc; simp [IsAppOf]

/-- Where the elements of `prep M f os` come from. -/
theorem mem_prep {M : Module} {f : Name} {os : List Obs} {c : Obs} (h : c ∈ prep M f os) :
    ∃ o ∈ os, c ∈ splice f o ∨ (assocN M f = false ∧ c = o) := by
  unfold prep at h
  have h' : c ∈ (if assocN M f then os.flatMap (splice f) else os) := by
    cases hI : idN M f <;> simp only [hI, Bool.false_eq_true, ↓reduceIte] at h
    · exact h
    · exact List.mem_of_mem_filter h
  cases hA : assocN M f <;> simp only [hA, Bool.false_eq_true, ↓reduceIte] at h'
  · exact ⟨c, h', .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨o, ho, hc⟩ := List.mem_flatMap.mp h'
    exact ⟨o, ho, .inl hc⟩

theorem prep_normal {M : Module} {f : Name} {os : List Obs} (h : ∀ o ∈ os, NormalO M o) :
    ∀ c ∈ prep M f os, NormalO M c := by
  intro c hc
  obtain ⟨o, ho, hc | ⟨_, rfl⟩⟩ := mem_prep hc
  · exact splice_normal (h o ho) c hc
  · exact h c ho

theorem prep_notApp {M : Module} {f : Name} (hA : assocN M f = true) {os : List Obs}
    (h : ∀ o ∈ os, NormalO M o) : ∀ c ∈ prep M f os, ¬ IsAppOf f c := by
  intro c hc
  obtain ⟨o, ho, hc | ⟨hA', _⟩⟩ := mem_prep hc
  · exact splice_notApp hA (h o ho) c hc
  · simp [hA] at hA'

theorem prep_noUnit {M : Module} {f : Name} (hI : idN M f = true) (os : List Obs) :
    ∀ c ∈ prep M f os, isUnit c = false := by
  intro c hc
  simp only [prep, hI, ↓reduceIte] at hc
  simpa using (List.mem_filter.mp hc).2

theorem sortIf_perm (M : Module) (f : Name) (os : List Obs) : (sortIf M f os).Perm os := by
  unfold sortIf; split_ifs
  · exact sortO_perm os
  · exact .refl _

theorem sortIf_sorted {M : Module} {f : Name} (hC : commN M f = true) (os : List Obs) :
    (sortIf M f os).Pairwise (· ≤ ·) := by
  simp only [sortIf, hC, ↓reduceIte]; exact sortO_sorted _

theorem norm_normal {M : Module} {f : Name} {os : List Obs} (h : ∀ o ∈ os, NormalO M o) :
    NormalO M (norm M f os) := by
  have hp := prep_normal (f := f) h
  have hs : ∀ c ∈ sortIf M f (prep M f os), NormalO M c :=
    fun c hc => hp c ((sortIf_perm M f _).subset hc)
  have hsA : assocN M f = true → ∀ c ∈ sortIf M f (prep M f os), ¬ IsAppOf f c :=
    fun hA c hc => prep_notApp hA h c ((sortIf_perm M f _).subset hc)
  have hsU : idN M f = true → ∀ c ∈ sortIf M f (prep M f os), isUnit c = false :=
    fun hI c hc => prep_noUnit hI _ c ((sortIf_perm M f _).subset hc)
  have hsS : commN M f = true → (sortIf M f (prep M f os)).Pairwise (· ≤ ·) :=
    fun hC => sortIf_sorted hC _
  unfold norm
  generalize sortIf M f (prep M f os) = L at hs hsA hsU hsS
  cases hI : idN M f
  · simp only [fin, hI, Bool.false_eq_true, ↓reduceIte]
    exact .app hs hsA (fun h => by simp [hI] at h) hsS
  · rcases L with _ | ⟨o, _ | ⟨o₂, l⟩⟩
    · simp only [fin, hI, ↓reduceIte]; exact .unit
    · simp only [fin, hI, ↓reduceIte]; exact hs o (by simp)
    · simp only [fin, hI, ↓reduceIte]
      exact .app hs hsA (fun _ => ⟨hsU hI, by simp⟩) hsS

mutual
theorem obs_normal (M : Module) : ∀ t, NormalO M (obs M t)
  | .var x s => by simp [obs]; exact .var
  | .const c s => by unfold obs; split_ifs <;> constructor
  | .app f as => by
    have h := obsL_normal M as
    simp only [obs, obsApp]
    split
    · rename_i k o _ heq
      exact bump_normal (h o (by rw [heq]; simp))
    · exact norm_normal h
theorem obsL_normal (M : Module) : ∀ ts, ∀ o ∈ obsL M ts, NormalO M o
  | [] => by simp [obsL]
  | t :: ts => by
    intro o ho
    simp only [obsL, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact obs_normal M t
    · exact obsL_normal M ts o ho
end

/-! ## Invariance -/

theorem obs_app (M : Module) (f : Name) (as : List Term) : obs M (.app f as) = obsApp M f (obsL M as) := by
  simp [obs]

theorem obsApp_tag {M : Module} {f : Name} (h : iterOf f = none) (os : List Obs) :
    obsApp M f os = norm M (tag M f os) os := by
  simp [obsApp, h]

theorem tag_ne {M : Module} {f : Name} (h : f ≠ "_;_") (os : List Obs) : tag M f os = f := by
  simp [tag, h]

theorem tag_own {M : Module} {f : Name} {os : List Obs} (h : ∀ o ∈ os.head?, foreign M o = false) :
    tag M f os = f := by
  cases os with
  | nil => simp [tag]
  | cons o os => simp [tag, h o rfl]

theorem obsApp_norm {M : Module} {f : Name} (h : iterOf f = none) (hf : f ≠ "_;_") (os : List Obs) :
    obsApp M f os = norm M f os := by
  rw [obsApp_tag h, tag_ne hf]

theorem prep_append (M : Module) (f : Name) (xs ys : List Obs) :
    prep M f (xs ++ ys) = prep M f xs ++ prep M f ys := by
  simp only [prep]; split_ifs <;> simp

theorem prep_mid (M : Module) (f : Name) (X : List Obs) (n : Obs) (Z : List Obs) :
    prep M f (X ++ n :: Z) = prep M f X ++ (prep M f [n] ++ prep M f Z) := by
  rw [show X ++ n :: Z = X ++ ([n] ++ Z) by simp, prep_append, prep_append]

theorem norm_congr_perm {M : Module} {f : Name} {xs ys : List Obs}
    (h : (prep M f xs).Perm (prep M f ys)) (hc : commN M f = false → prep M f xs = prep M f ys) :
    norm M f xs = norm M f ys := by
  unfold norm sortIf
  split_ifs with hC
  · rw [sortO_eq_of_perm h]
  · rw [hc (by simpa using hC)]

theorem prep_unit {M : Module} {f : Name} (hI : idN M f = true) : prep M f [.unit] = [] := by
  simp only [prep, hI, if_true]; split_ifs <;> simp [splice, isUnit]

/-- An identity operator applied to one normal observation gives it back. -/
theorem norm_single {M : Module} {f : Name} (hI : idN M f = true) {o : Obs} (h : NormalO M o) :
    norm M f [o] = o := by
  by_cases hfo : IsAppOf f o
  · obtain ⟨os, rfl⟩ : ∃ os, o = .app f os := by
      cases o with
      | app g os => exact ⟨os, by simp [IsAppOf] at hfo; rw [hfo]⟩
      | _ => simp [IsAppOf] at hfo
    obtain ⟨ha, hi, hs⟩ : (assocN M f = true → ∀ c ∈ os, ¬ IsAppOf f c) ∧
        (idN M f = true → (∀ c ∈ os, isUnit c = false) ∧ 2 ≤ os.length) ∧
        (commN M f = true → os.Pairwise (· ≤ ·)) := by
      cases h; exact ⟨‹_›, ‹_›, ‹_›⟩
    obtain ⟨hu, hl⟩ := hi hI
    have hf : os.filter (fun o => !isUnit o) = os :=
      List.filter_eq_self.mpr (fun c hc => by simp [hu c hc])
    have hsrt : sortIf M f os = os := by
      unfold sortIf; split_ifs with hC
      · exact sortO_of_sorted (hs hC)
      · rfl
    obtain ⟨a, b, l, rfl⟩ : ∃ a b l, os = a :: b :: l := by
      match os, hl with
      | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
    cases hA : assocN M f
    · simp [norm, prep, hA, hI, isUnit, sortIf, fin]
      cases hC : commN M f <;> simp [hC, sortO, List.insertionSort]
    · simp only [norm, prep, hA, hI, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, splice,
        List.append_nil, hf, hsrt, fin]
  · have hsp : splice f o = [o] := by
      cases o with
      | app g os => simp [IsAppOf] at hfo; simp [splice, hfo]
      | _ => rfl
    cases hu : isUnit o
    · have hp : prep M f [o] = [o] := by
        cases hA : assocN M f <;> simp [prep, hA, hI, hsp, hu]
      simp [norm, hp, sortIf, fin, hI, sortO, List.insertionSort]
    · have : o = .unit := by cases o <;> simp_all [isUnit]
      subst this
      simp [norm, prep_unit hI, sortIf, fin, hI, sortO, List.insertionSort]

/-- `assoc`: the `f`-observation of `Y`, spliced back as an argument of `f`, gives the
(sorted) prepared arguments of `Y`. -/
theorem prep_norm {M : Module} {f : Name} (hA : assocN M f = true) {Y : List Obs}
    (h : ∀ y ∈ Y, NormalO M y) : prep M f [norm M f Y] = sortIf M f (prep M f Y) := by
  have hL : ∀ c ∈ sortIf M f (prep M f Y), ¬ IsAppOf f c :=
    fun c hc => prep_notApp hA h c ((sortIf_perm M f _).subset hc)
  have hU : idN M f = true → ∀ c ∈ sortIf M f (prep M f Y), isUnit c = false :=
    fun hI c hc => prep_noUnit hI _ c ((sortIf_perm M f _).subset hc)
  unfold norm
  generalize sortIf M f (prep M f Y) = L at hL hU ⊢
  cases hI : idN M f
  · simp [fin, prep, hA, hI, splice]
  · have hf : L.filter (fun o => !isUnit o) = L :=
      List.filter_eq_self.mpr (fun c hc => by simp [hU hI c hc])
    rcases L with _ | ⟨o, _ | ⟨o₂, l⟩⟩
    · simp only [fin, hI, ↓reduceIte]; exact prep_unit hI
    · have h1 := hL o (by simp)
      have h2 := hU hI o (by simp)
      have hsp : splice f o = [o] := by
        cases o with
        | app g os => simp [IsAppOf] at h1; simp [splice, h1]
        | _ => rfl
      simp [fin, hI, prep, hA, hsp, h2]
    · simp only [fin, hI, ↓reduceIte, prep, hA, List.flatMap_cons, List.flatMap_nil, splice,
        List.append_nil]
      simpa using hf

theorem iterOf_none_of {M : Module} (hM : ObsOk M) {f : Name}
    (h : assocN M f = true ∨ commN M f = true ∨ idN M f = true) : iterOf f = none := by
  cases hk : iterOf f with
  | none => rfl
  | some k =>
    obtain ⟨h1, h2, h3⟩ := hM.sPlain f (iterOf_some hk)
    rcases h with h | h | h <;> simp_all

theorem obs_unit {M : Module} (hM : ObsOk M) {e : Term} (he : e ∈ idElems M) : obs M e = .unit := by
  obtain ⟨c, s, rfl⟩ := hM.idConst e he
  simp [obs, he]

theorem prep_sub {M : Module} {f : Name} {os : List Obs} (h : ∀ o ∈ os, ¬ IsAppOf f o) :
    ∀ c ∈ prep M f os, c ∈ os := by
  intro c hc
  obtain ⟨o, ho, hc | ⟨_, rfl⟩⟩ := mem_prep hc
  · have : splice f o = [o] := by
      have := h o ho
      cases o with
      | app g os' => simp [IsAppOf] at this; simp [splice, this]
      | _ => rfl
    rw [this] at hc
    exact List.mem_singleton.mp hc ▸ ho
  · exact ho

/-- `_;_` of observations that are not foreign is not foreign. -/
theorem norm_semi_own {M : Module} {os : List Obs} (hn : ∀ o ∈ os, NormalO M o)
    (h : ∀ o ∈ os, foreign M o = false) : foreign M (norm M "_;_" os) = false := by
  have happ : ∀ l, foreign M (.app "_;_" l) = false := fun l => by simp [foreign]
  unfold norm
  cases hI : idN M "_;_"
  · simp [fin, hI, happ]
  · -- a single argument that survives is one of `os`
    have key : ∀ o, sortIf M "_;_" (prep M "_;_" os) = [o] → foreign M o = false := by
      intro o ho
      have hp : prep M "_;_" os = [o] := by
        have := (sortIf_perm M "_;_" (prep M "_;_" os)).symm
        rw [ho] at this
        exact List.perm_singleton.mp this
      by_cases ha : ∃ x ∈ os, IsAppOf "_;_" x
      · obtain ⟨x, hx, hxa⟩ := ha
        cases x with
        | app g l =>
          obtain rfl : g = "_;_" := hxa
          cases hA : assocN M "_;_"
          · have : o ∈ prep M "_;_" os := by rw [hp]; simp
            obtain ⟨y, hy, hc | ⟨_, rfl⟩⟩ := mem_prep this
            · simp only [prep, hA, hI, Bool.false_eq_true, ↓reduceIte] at hp
              have : o ∈ os := List.mem_of_mem_filter (by rw [hp]; simp)
              exact h o this
            · exact h _ hy
          · obtain ⟨hu, hl⟩ : (∀ c ∈ l, isUnit c = false) ∧ 2 ≤ l.length := by
              cases hn _ hx with | app _ _ hi _ => exact hi hI
            obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hx
            rw [prep_mid] at hp
            have hq : prep M "_;_" [.app "_;_" l] = l := by
              simp only [prep, hA, hI, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, splice,
                List.append_nil]
              exact List.filter_eq_self.mpr fun c hc => by simp [hu c hc]
            rw [hq] at hp
            have := congrArg List.length hp
            simp at this; omega
        | _ => exact hxa.elim
      · push_neg at ha
        exact h o (prep_sub ha o (by rw [hp]; simp))
    generalize sortIf M "_;_" (prep M "_;_" os) = L at key
    rcases L with _ | ⟨o, _ | ⟨o₂, l⟩⟩
    · simp [fin, hI, foreign]
    · simpa [fin, hI] using key o rfl
    · simp [fin, hI, happ]

theorem foreign_app {M : Module} {f : Name} {os : List Obs} {d : OpDecl} (hd : d ∈ M.ops)
    (hn : d.name = f) (hr : baseSort d.range ∈ fieldKind M ∨ d.range = "Universal") (ht : f ≠ "_;_!") :
    foreign M (.app f os) = false := by
  simp only [foreign, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, ht, not_false_eq_true, true_and,
    Bool.and_eq_false_iff, bne_eq_false_iff_eq, List.all_eq_false]
  refine .inr ⟨d, hd, ?_⟩
  rcases hr with hr | hr <;> simp [hn, hr]

/-- The observation of an application whose operator can produce record fields. -/
theorem obs_app_own {M : Module} (hM : ObsOk M) {d : OpDecl} (hd : d ∈ M.ops)
    (hr : baseSort d.range ∈ fieldKind M ∨ d.range = "Universal") {as : List Term}
    (h : d.name = "_;_" → ∀ a ∈ as, foreign M (obs M a) = false) :
    foreign M (obs M (.app d.name as)) = false := by
  have hs := hM.semiOps d hd hr
  rw [obs_app]
  cases hk : iterOf d.name with
  | some k =>
    have hne : d.name ≠ "_;_" := by
      intro he; rw [he] at hk
      rcases iterOf_some hk with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    match hos : obsL M as with
    | [o] => simp only [obsApp, hk]; cases o <;> simp [bump, foreign]
    | [] =>
      simp only [obsApp, hk, tag_ne hne]
      simp only [hne, if_false] at hs
      simp only [Maude.norm, fin, hs]
      exact foreign_app hd rfl hr (hM.tagNew d hd)
    | _ :: _ :: _ =>
      simp only [obsApp, hk, tag_ne hne]
      simp only [hne, if_false] at hs
      simp only [Maude.norm, fin, hs]
      exact foreign_app hd rfl hr (hM.tagNew d hd)
  | none =>
    rw [obsApp_tag hk]
    by_cases hne : d.name = "_;_"
    · have h' : ∀ o ∈ obsL M as, foreign M o = false := by
        intro o ho; rw [obsL_eq_map] at ho
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho; exact h hne a ha
      rw [tag_own fun o ho => h' o (List.mem_of_mem_head? ho), hne]
      exact norm_semi_own (obsL_normal M as) h'
    · rw [tag_ne hne]
      simp only [hne, if_false] at hs
      simp only [Maude.norm, fin, hs]
      exact foreign_app hd rfl hr (hM.tagNew d hd)

theorem tag_assoc {M : Module} {f : Name} {xs ys zs : List Obs} {o : Obs}
    (h : f = "_;_" → (∀ c ∈ xs ++ o :: zs, foreign M c = false) ∧ ∀ c ∈ xs ++ ys ++ zs, foreign M c = false) :
    tag M f (xs ++ o :: zs) = f ∧ tag M f (xs ++ ys ++ zs) = f := by
  by_cases hf : f = "_;_"
  · obtain ⟨h1, h2⟩ := h hf
    exact ⟨tag_own fun c hc => h1 c (List.mem_of_mem_head? hc), tag_own fun c hc => h2 c (List.mem_of_mem_head? hc)⟩
  · exact ⟨tag_ne hf _, tag_ne hf _⟩

mutual
theorem axEq_obs {M : Module} (hM : ObsOk M) {t u : Term} : AxEq M t u → obs M t = obs M u
  | .refl => rfl
  | .symm h => (axEq_obs hM h).symm
  | .trans h₁ h₂ => (axEq_obs hM h₁).trans (axEq_obs hM h₂)
  | .cong (f := f) (xs := xs) (ys := ys) h => by
    simp only [obs_app, obsL_append, obsL, axEq_obs hM h]
  | .assoc (d := d) (f := f) (xs := xs) (ys := ys) (zs := zs) hd hn ha hk _ _ => by
    have hA := assocN_of hd hn ha
    have hi := iterOf_none_of hM (.inl hA)
    have hfor : f = "_;_" → ∀ t ∈ xs ++ ys ++ zs, foreign M (obs M t) = false := fun hf t ht =>
      inKind_obs hM (hk t ht) (hM.semiAx d hd (hn.trans hf) ⟨_, ha, rfl⟩)
    have hY' : f = "_;_" → ∀ c ∈ obsL M ys, foreign M c = false := fun hf c hc => by
      rw [obsL_eq_map] at hc; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact hfor hf t (by simp [ht])
    have hty : tag M f (obsL M ys) = f := by
      by_cases hf : f = "_;_"
      · exact tag_own fun c hc => hY' hf c (List.mem_of_mem_head? hc)
      · exact tag_ne hf _
    have hall : f = "_;_" → ∀ c ∈ obsL M xs ++ obsL M ys ++ obsL M zs, foreign M c = false := fun hf c hc => by
      simp only [obsL_eq_map, ← List.map_append] at hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc; exact hfor hf t ht
    simp only [obs_app, obsL_append, obsL, obsApp_tag hi, hty]
    obtain ⟨h1, h2⟩ := tag_assoc (M := M) (f := f) (xs := obsL M xs) (ys := obsL M ys) (zs := obsL M zs)
      (o := norm M f (obsL M ys)) fun hf => ⟨fun c hc => by
        rcases List.mem_append.mp hc with hc | hc
        · exact hall hf c (by simp [hc])
        · rcases List.mem_cons.mp hc with rfl | hc
          · subst hf; exact norm_semi_own (obsL_normal M ys) (hY' rfl)
          · exact hall hf c (by simp [hc]), hall hf⟩
    rw [h1, h2]
    have hY := obsL_normal M ys
    apply norm_congr_perm
    · rw [prep_mid, prep_norm hA hY]
      simp only [prep_append, List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_right _ (sortIf_perm M f _))
    · intro hC
      rw [prep_mid, prep_norm hA hY]
      simp only [prep_append, List.append_assoc, sortIf, hC, Bool.false_eq_true, ↓reduceIte]
  | .comm (d := d) (f := f) (a := a) (b := b) hd hn ha hka hkb => by
    have hC := commN_of hd hn ha
    have hi := iterOf_none_of hM (.inr (.inl hC))
    have ht : ∀ (x : Term) (l : List Obs), InKind M x (d.domain.headD "") → foreign M (obs M x) = false ∨ f ≠ "_;_" →
        tag M f (obs M x :: l) = f := fun x l _ h => by
      rcases h with h | h
      · exact tag_own (by simpa using h)
      · exact tag_ne h _
    have hq : ∀ {x : Term}, InKind M x (d.domain.headD "") → (f = "_;_" → foreign M (obs M x) = false) →
        foreign M (obs M x) = false ∨ f ≠ "_;_" := fun _ h => by
      by_cases hf : f = "_;_"
      · exact .inl (h hf)
      · exact .inr hf
    simp only [obs_app, obsL, obsApp_tag hi,
      ht a _ hka (hq hka fun hf => inKind_obs hM hka (hM.semiAx d hd (hn.trans hf) ⟨_, ha, rfl⟩)),
      ht b _ hkb (hq hkb fun hf => inKind_obs hM hkb (hM.semiAx d hd (hn.trans hf) ⟨_, ha, rfl⟩))]
    apply norm_congr_perm
    · rw [show [obs M a, obs M b] = [obs M a] ++ [obs M b] from rfl,
        show [obs M b, obs M a] = [obs M b] ++ [obs M a] from rfl, prep_append, prep_append]
      exact List.perm_append_comm
    · intro h; simp [hC] at h
  | .leftId (f := f) (a := a) hd hn he _ => by
    have hI := idN_of hd hn (he.elim .inl (.inr ∘ .inl))
    have hi := iterOf_none_of hM (.inr (.inr hI))
    simp only [obs_app, obsL, obsApp_tag hi, obs_unit hM (idElem_mem hd (he.elim .inl (.inr ∘ .inl)))]
    rw [tag_own (by simp [foreign])]
    calc norm M f [Obs.unit, obs M a] = norm M f [obs M a] := by
          unfold norm
          rw [show [Obs.unit, obs M a] = [Obs.unit] ++ [obs M a] from rfl, prep_append, prep_unit hI]
          rfl
      _ = obs M a := norm_single hI (obs_normal M a)
  | .rightId (d := d) (f := f) (a := a) hd hn he hk => by
    have hI := idN_of hd hn (he.elim .inl (.inr ∘ .inr))
    have hi := iterOf_none_of hM (.inr (.inr hI))
    have ht : tag M f [obs M a, Obs.unit] = f := by
      by_cases hf : f = "_;_"
      · exact tag_own (by simpa using inKind_obs hM hk (hM.semiAx d hd (hn.trans hf)
          (he.elim (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩)))
      · exact tag_ne hf _
    simp only [obs_app, obsL, obsApp_tag hi, obs_unit hM (idElem_mem hd (he.elim .inl (.inr ∘ .inr))), ht]
    calc norm M f [obs M a, Obs.unit] = norm M f [obs M a] := by
          unfold norm
          rw [show [obs M a, Obs.unit] = [obs M a] ++ [Obs.unit] from rfl, prep_append, prep_unit hI]
          simp
      _ = obs M a := norm_single hI (obs_normal M a)
  | .iter1 (d := d) hd hn ha _ => by
    have := hM.iterS d hd ha
    subst hn; rw [this]
    simp [obs_app, obsL, obsApp, iterOf_iterName (le_refl 1), iterOf_s]
  | .iterSucc (d := d) (n := n) hd hn ha _ => by
    have := hM.iterS d hd ha
    subst hn; rw [this]
    simp only [obs_app, obsL, obsApp, iterOf_iterName (by omega : 1 ≤ n + 2),
      iterOf_iterName (by omega : 1 ≤ n + 1), iterOf_s]
    rw [bump_bump _ (by omega)]

/-- A term in the kind of record fields is not observed as foreign. -/
theorem hasSort_obs {M : Module} (hM : ObsOk M) {t : Term} {s : Name} :
    HasSort M t s → baseSort s ∈ fieldKind M → foreign M (obs M t) = false
  | .const, _ => by unfold obs; split_ifs <;> simp [foreign]
  | .app (d := d) (f := f) (as := as) hd hn hl h _, hs => by
    subst hn
    refine obs_app_own hM hd (.inl hs) fun hf a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : i < d.domain.length := hl ▸ hi
    have hso := hM.semiOps d hd (.inl hs)
    simp only [hf, if_true] at hso
    obtain ⟨h1, h2, h3⟩ := hso.2.2 _ (List.getElem_mem hi')
    exact fits_obs hM (h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')) h1 h2 h3
  | .poly (d := d) hd hn _ _ _ hr, _ => by
    subst hn
    refine obs_app_own hM hd (.inr hr) fun hf => ?_
    have hso := hM.semiOps d hd (.inr hr)
    simp only [hf, if_true] at hso
    exact (hso.1 hr).elim
  | .sub h hs', hs => hasSort_obs hM h (hM.kind _ _ ((SameKind.up hs' .refl).base hM.nk) hs)
  | .mb hq _, hs => (hM.mbs _ hq hs).elim
  | .ax h h', hs => by rw [axEq_obs hM h]; exact hasSort_obs hM h' hs
theorem fits_obs {M : Module} (hM : ObsOk M) {t : Term} {s : Name} :
    Fits M t s → isKind s = false → s ≠ "Universal" → s ∈ fieldKind M → foreign M (obs M t) = false
  | .sort hk _ h, _, _, hs => hasSort_obs hM h (by rwa [baseSort_sort hk])
  | .kind hk _ _ _, h1, _, _ => by simp [h1] at hk
  | .universal, _, h2, _ => (h2 rfl).elim
theorem inKind_obs {M : Module} (hM : ObsOk M) {t : Term} {s : Name} :
    InKind M t s → baseSort s ∈ fieldKind M → foreign M (obs M t) = false
  | .mk h hs', hs => hasSort_obs hM h (hM.kind _ _ hs' hs)
end

end Maude
