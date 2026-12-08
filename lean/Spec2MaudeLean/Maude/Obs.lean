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

/-- The conditions under which `obs` is invariant. -/
structure ObsOk (M : Module) : Prop where
  /-- Identity elements are constants. -/
  idConst : ∀ e ∈ idElems M, ∃ c s, e = .const c s
  /-- `s_` is the only `iter` operator. -/
  iterS : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name = "s_"
  /-- `s_` and `s_^k` have no other axioms. -/
  sPlain : ∀ f, (f = "s_" ∨ iterPrefixed "s_" f = true) →
    assocN M f = false ∧ commN M f = false ∧ idN M f = false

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
  | _, os => norm M f os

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

theorem obsApp_norm {M : Module} {f : Name} (h : iterOf f = none) (os : List Obs) :
    obsApp M f os = norm M f os := by
  simp [obsApp, h]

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

theorem axEq_obs {M : Module} (hM : ObsOk M) {t u : Term} : AxEq M t u → obs M t = obs M u
  | .refl => rfl
  | .symm h => (axEq_obs hM h).symm
  | .trans h₁ h₂ => (axEq_obs hM h₁).trans (axEq_obs hM h₂)
  | .cong (f := f) (xs := xs) (ys := ys) h => by
    simp only [obs_app, obsL_append, obsL, axEq_obs hM h]
  | .assoc (f := f) (xs := xs) (ys := ys) (zs := zs) hd hn ha _ _ _ => by
    have hA := assocN_of hd hn ha
    have hi := iterOf_none_of hM (.inl hA)
    simp only [obs_app, obsL_append, obsL, obsApp_norm hi]
    have hY := obsL_normal M ys
    apply norm_congr_perm
    · rw [prep_mid, prep_norm hA hY]
      simp only [prep_append, List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_right _ (sortIf_perm M f _))
    · intro hC
      rw [prep_mid, prep_norm hA hY]
      simp only [prep_append, List.append_assoc, sortIf, hC, Bool.false_eq_true, ↓reduceIte]
  | .comm (f := f) (a := a) (b := b) hd hn ha _ _ => by
    have hC := commN_of hd hn ha
    have hi := iterOf_none_of hM (.inr (.inl hC))
    simp only [obs_app, obsL, obsApp_norm hi]
    apply norm_congr_perm
    · rw [show [obs M a, obs M b] = [obs M a] ++ [obs M b] from rfl,
        show [obs M b, obs M a] = [obs M b] ++ [obs M a] from rfl, prep_append, prep_append]
      exact List.perm_append_comm
    · intro h; simp [hC] at h
  | .leftId (f := f) (a := a) hd hn he _ => by
    have hI := idN_of hd hn (he.elim .inl (.inr ∘ .inl))
    have hi := iterOf_none_of hM (.inr (.inr hI))
    simp only [obs_app, obsL, obsApp_norm hi, obs_unit hM (idElem_mem hd (he.elim .inl (.inr ∘ .inl)))]
    calc norm M f [Obs.unit, obs M a] = norm M f [obs M a] := by
          unfold norm
          rw [show [Obs.unit, obs M a] = [Obs.unit] ++ [obs M a] from rfl, prep_append, prep_unit hI]
          rfl
      _ = obs M a := norm_single hI (obs_normal M a)
  | .rightId (f := f) (a := a) hd hn he _ => by
    have hI := idN_of hd hn (he.elim .inl (.inr ∘ .inr))
    have hi := iterOf_none_of hM (.inr (.inr hI))
    simp only [obs_app, obsL, obsApp_norm hi, obs_unit hM (idElem_mem hd (he.elim .inl (.inr ∘ .inr)))]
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

end Maude
