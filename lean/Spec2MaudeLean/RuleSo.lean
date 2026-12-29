import Spec2MaudeLean.RuleTh
import Spec2MaudeLean.Semi

/-!
# Sorts of encoded values, and tests on the module (step 13 of `PLAN.md`)

* `seqModB`: the test for `SeqMod`.
* `enc_sort`: the term of a value of type `τ` has the sort `T.own τ`, for a checked table `T`.
* `maOkB`: the test for `MaOk`.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true
open DefMaude

/-! ## Subsorts -/

/-- `a ≤ b`, by a search of depth `n`. -/
def subB (M : Module) : ℕ → Name → Name → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || M.subsorts.any fun p => p.1 == a && subB M n p.2 b

theorem subB_sound {M : Module} : ∀ {n a b}, subB M n a b = true → SubsortStar M a b
  | 0, _, _, h => by simp [subB] at h; subst h; exact .refl
  | n + 1, a, b, h => by
    simp only [subB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with rfl | ⟨⟨a', c⟩, hp, rfl, h⟩
    · exact .refl
    · exact .step hp (subB_sound h)

/-! ## Free operators -/

/-- `f` is declared, without axioms, with a result in the kind `K`. -/
def freeB (M : Module) (K : List Name) (h f : Name) : Bool :=
  (f != h && M.mbs.all (Mb.appB (· != f))) && M.ops.any (·.name == f) && M.ops.all fun d => d.name != f ||
    (!(d.attrs.any fun a => a.isAssoc || a.isComm || a.isId || a.isIter) && d.range != "Universal" && K.contains (baseSort d.range))

def isIterOp (d : OpDecl) : Bool := d.attrs.any Attr.isIter

/-- The tests for `SeqMod`. `K`: sorts in the kind of `R`. -/
def seqTests (M : Module) (K : List Name) (R h : Name) (e : Term) : List (String × Bool) :=
  [("iter", M.ops.all fun d => !isIterOp d || (d.name != h && !iterPrefixed d.name h && M.ops.all fun d' => !iterPrefixed d.name d'.name)),
   ("hcomm", M.ops.all fun d => d.name != h || !d.attrs.any Attr.isComm),
   ("econst", match e with | .const _ s => K.contains s && subB M 6 s R | _ => false),
   ("idOp", M.ops.all fun d => !d.attrs.any Attr.isId ||
      if d.name == h then d.attrs.all (idElemsOk e) else !K.contains (baseSort (d.domain.headD ""))),
   ("hsorts", M.ops.all fun d => d.name != h || (d.range != "Universal" && K.contains d.range &&
      d.domain.all fun s => !isKind s && s != "Universal" && K.contains s)),
   ("hdecl", M.ops.any fun d => d.name == h && d.attrs.any Attr.isAssoc && d.attrs.any (isIdOf e) && d.domain == [R, R] && d.range == R),
   ("sort", !isKind R && R != "Universal"),
   ("mbs", M.mbs.all (Mb.appB fun f => !freeB M K h f && f != h)),
   ("kind", M.subsorts.all fun p => K.contains p.1 == K.contains p.2 && (!isKind p.1 && !isKind p.2))]

def seqModB (M : Module) (K : List Name) (R h : Name) (e : Term) : Bool := (seqTests M K R h e).all (·.2)

theorem kind_closed {M : Module} {K : List Name} (h : ∀ p ∈ M.subsorts, K.contains p.1 = K.contains p.2) (hs : SameKind M a b) :
    a ∈ K ↔ b ∈ K := by
  induction hs with
  | refl => exact Iff.rfl
  | up h' _ ih =>
    have h2 := h _ h'
    simp only [List.contains_eq_mem, decide_eq_decide] at h2
    exact h2.trans ih
  | down h' _ ih =>
    have h2 := h _ h'
    simp only [List.contains_eq_mem, decide_eq_decide] at h2
    exact h2.symm.trans ih

theorem seqModB_sound {M : Module} {K : List Name} {R h : Name} {e : Term} (hK : ∀ s ∈ K, SameKind M R s) (hR : R ∈ K)
    (hb : seqModB M K R h e = true) : SeqMod M R h e (freeB M K h · = true) := by
  simp only [seqModB, seqTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hb
  simp only [List.all_eq_true] at h9
  have hnk : NoKindSub M := fun p hp => by have := h9 p hp; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.2
  replace h9 : ∀ p ∈ M.subsorts, K.contains p.1 = K.contains p.2 := fun p hp => by have := h9 p hp; rw [Bool.and_eq_true] at this; exact beq_iff_eq.mp this.1
  have isI : ∀ {d : OpDecl}, Attr.iter ∈ d.attrs → isIterOp d = true := fun h =>
    List.any_eq_true.mpr ⟨_, h, rfl⟩
  have hfr : ∀ d ∈ M.ops, freeB M K h d.name = true →
      (∀ a ∈ d.attrs, a.isAssoc = false ∧ a.isComm = false ∧ a.isId = false ∧ a.isIter = false) ∧
        d.range ≠ "Universal" ∧ baseSort d.range ∈ K := by
    intro d hd hf
    simp only [freeB, Bool.and_eq_true, List.all_eq_true] at hf
    have := hf.2 d hd
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or,
      Bool.not_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at this
    exact ⟨fun a ha => by have := this.1.1 a ha; tauto, this.1.2, this.2⟩
  refine ⟨fun d hd hf => ?_, hnk, by simp [freeB], fun d hd hi => ?_, fun d hd hn hc => ?_, ?_, fun d hd e' he hc => ?_, fun d hd hn => ?_, ?_, ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hfr d hd hf
    refine ⟨fun h => ?_, fun h => ?_, fun e => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, h2, hK _ h3⟩ <;>
      have := h1 _ h <;> simp [Attr.isAssoc, Attr.isComm, Attr.isId] at this
  · simp only [List.all_eq_true] at h1
    have := h1 d hd
    simp only [isI hi, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true] at this
    obtain ⟨⟨h10, h11⟩, h12⟩ := this
    refine ⟨fun hf => ?_, h10, fun n => ⟨fun hf => ?_, ne_iterName h11 n⟩⟩
    · have := (hfr d hd hf).1 _ hi; simp [Attr.isIter] at this
    · simp only [freeB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨-, d', hd', hn⟩, -⟩ := hf
      have := h12 d' hd'
      rw [hn, iterPrefixed_iterName] at this; cases this
  · simp only [List.all_eq_true] at h2
    have := h2 d hd
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at this
    exact this _ hc rfl
  · split at h3
    · rename_i c s
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h3
      exact ⟨c, s, rfl, hK _ h3.1, subB_sound h3.2⟩
    · cases h3
  · simp only [List.all_eq_true] at h4
    have hx : ∃ a ∈ d.attrs, a.isId = true ∧ (idElemsOk e a = true → e' = e) := by
      rcases he with h | h | h <;> exact ⟨_, h, rfl, by simp [idElemsOk, tEq_iff]⟩
    obtain ⟨a, ha, h10, h11⟩ := hx
    have := h4 d hd
    rw [show d.attrs.any Attr.isId = true from List.any_eq_true.mpr ⟨a, ha, h10⟩] at this
    simp only [Bool.not_true, Bool.false_or] at this
    split at this
    · rename_i hn
      exact ⟨by simpa using hn, h11 (List.all_eq_true.mp this _ ha)⟩
    · rename_i hn
      rcases hc with hc | hc
      · simp [hc] at hn
      · have h12 := (kind_closed h9 hc).mp hR
        rw [show K.contains (baseSort (d.domain.headD "")) = true from by rw [List.contains_eq_mem]; exact decide_eq_true h12] at this
        cases this
  · simp only [List.all_eq_true] at h5
    have := h5 d hd
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨h10, h11⟩, h12⟩ := this
    exact ⟨h10, fun s hs => ⟨(h12 s hs).1.1, (h12 s hs).1.2, (hK _ (h12 s hs).2).symm'.trans' (hK _ h11)⟩⟩
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h6
    obtain ⟨d, hd, ⟨⟨⟨h10, a, ha, h11⟩, b, hb', h12⟩, h13⟩, h14⟩ := h6
    refine ⟨d, hd, h10, ?_, ?_, h13, h14⟩
    · cases a <;> simp_all [Attr.isAssoc]
    · cases b <;> simp [isIdOf, tEq_iff] at h12; subst h12; exact hb'
  · simpa using h7
  · simp only [List.all_eq_true] at h8
    obtain ⟨f, as, h10, h11⟩ := Mb.appB_sound (h8 q hq)
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h11
    exact ⟨f, as, h10, by simp [h11.1], h11.2⟩

/-! ## Sorts of literals and flat applications -/

section
variable {M : Module}

/-- A flat application of an associative operator on arguments of its sort. -/
theorem flatSort (hd : d ∈ M.ops) (hn : d.name = h) (ha : Attr.assoc ∈ d.attrs) (hdom : d.domain = [R, R]) (hr : d.range = R)
    (hk : isKind R = false) (hu : R ≠ "Universal") : ∀ (n : ℕ) (ts : List Term), ts.length = n + 2 → (∀ t ∈ ts, HasSort M t R) →
    HasSort M (.app h ts) R := by
  have two : ∀ a b, HasSort M a R → HasSort M b R → HasSort M (.app h [a, b]) R := by
    intro a b ha hb
    have := HasSort.app (M := M) (as := [a, b]) hd hn (by simp [hdom]) ?_ (by rw [hr]; exact hu)
    · rwa [hr] at this
    · intro i x s hx hs
      rw [hdom] at hs
      match i with
      | 0 => simp at hx hs; subst hx hs; exact .sort hk hu ha
      | 1 => simp at hx hs; subst hx hs; exact .sort hk hu hb
      | n + 2 => simp at hx
  intro n
  induction n with
  | zero =>
    intro ts hl hs
    match ts, hl with
    | [a, b], _ => exact two a b (hs a (by simp)) (hs b (by simp))
  | succ n ih =>
    intro ts hl hs
    match ts, hl with
    | a :: ts, hl =>
      have h1 := ih ts (by simpa using hl) fun t ht => hs t (by simp [ht])
      refine .ax (.symm ?_) (two a _ (hs a (by simp)) h1)
      have := AxEq.assoc (M := M) (f := h) (xs := [a]) (ys := ts) (zs := []) hd hn ha ?_ (by simp at hl; omega) (by simp)
      · simpa using this
      · intro t ht
        refine .mk (hs t (by simpa using ht)) ?_
        rw [hdom]; simp [baseSort, hk]; exact .refl

/-- `0` and `s_` build natural numbers. -/
def natB (M : Module) : Bool :=
  !isKind "Nat" && subB M 6 "Zero" "Nat" && subB M 6 "NzNat" "Nat" &&
    M.ops.any fun d => d.name == "s_" && isIterOp d && d.domain == ["Nat"] && d.range == "NzNat"

theorem natLit_sorts (hb : natB M = true) : (∀ n, HasSort M (natLit n) "Nat") ∧ ∀ n, HasSort M (natLit (n + 1)) "NzNat" := by
  simp only [natB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, d, hd, ⟨⟨hn, hi⟩, hdom⟩, hr⟩ := hb
  have hi : Attr.iter ∈ d.attrs := by
    obtain ⟨a, ha, h⟩ := List.any_eq_true.mp hi
    cases a <;> simp_all [Attr.isIter]
  have one : ∀ t, HasSort M t "Nat" → HasSort M (.app "s_" [t]) "NzNat" := by
    intro t ht
    rw [← hr]
    refine HasSort.app (M := M) (as := [t]) hd hn (by simp [hdom]) ?_ (by rw [hr]; decide)
    intro i x s hx hs
    rw [hdom] at hs
    match i with
    | 0 => simp at hx hs; subst hx hs; exact .sort h0 (by decide) ht
    | n + 1 => simp at hx
  have h3 : HasSort M (.const "0" "Zero") "Nat" := .up .const (subB_sound h1)
  have hk : InKind M (.const "0" "Zero") (d.domain.headD "") := by
    rw [hdom]; exact .mk h3 .refl
  have many : ∀ n, HasSort M (.app (iterName "s_" (n + 1)) [.const "0" "Zero"]) "NzNat" := by
    intro n
    induction n with
    | zero => exact .ax (.iter1 hd hn hi hk) (one _ h3)
    | succ n ih => exact .ax (.iterSucc hd hn hi hk) (one _ (.up ih (subB_sound h2)))
  have h4 : ∀ n, HasSort M (natLit (n + 1)) "NzNat" := fun n => match n with
    | 0 => one _ h3
    | n + 1 => many (n + 1)
  exact ⟨fun n => match n with
    | 0 => h3
    | n + 1 => .up (h4 n) (subB_sound h2), h4⟩

/-- `f` applied to one argument of sort `s` has sort `r`. -/
def unB (M : Module) (f s r : Name) : Bool :=
  !isKind s && s != "Universal" && M.ops.any fun d => d.name == f && d.domain == [s] && d.range != "Universal" && subB M 6 d.range r

theorem unB_sound (h : unB M f s r = true) (ht : HasSort M t s) : HasSort M (.app f [t]) r := by
  simp only [unB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, d, hd, ⟨⟨hn, hdom⟩, hu⟩, hr⟩ := h
  refine .up (HasSort.app (M := M) (as := [t]) hd hn (by simp [hdom]) ?_ hu) (subB_sound hr)
  intro i x s' hx hs
  rw [hdom] at hs
  match i with
  | 0 => simp at hx hs; subst hx hs; exact .sort h1 h2 ht
  | n + 1 => simp at hx

/-- `f` applied to arguments of sorts `ss` has sort `r`. -/
def appB (M : Module) (f : Name) (ss : List Name) (r : Name) : Bool :=
  M.ops.any fun d => d.name == f && d.domain.length == ss.length && d.range != "Universal" && subB M 6 d.range r &&
    (List.zipWith (fun a b => !isKind b && b != "Universal" && subB M 6 a b) ss d.domain).all id

theorem appB_sound (h : appB M f ss r = true) {ts : List Term} (hl : ts.length = ss.length)
    (ht : ∀ i (h₁ : i < ts.length) (h₂ : i < ss.length), HasSort M ts[i] ss[i]) : HasSort M (.app f ts) r := by
  simp only [appB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨d, hd, ⟨⟨⟨hn, hdom⟩, hu⟩, hr⟩, hz⟩ := h
  refine .up (HasSort.app hd hn (by omega) ?_ hu) (subB_sound hr)
  intro i x s hx hs
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  have := List.all_eq_true.mp hz _ (List.getElem_mem (l := List.zipWith _ ss d.domain) (n := i) (by simp; omega))
  simp only [List.getElem_zipWith, id, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at this
  exact .sort this.1.1 this.1.2 (.up (ht i h1 (by omega)) (subB_sound this.2))

end

end Maude

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## The sorts of encoded values -/

/-- The sorts of the types, and the list sort of an element sort. -/
structure SrtT where
  ty : List (Id × Name)
  ls : List (Name × Name)

def ST : Name := "SpectecTerminal"
def STs : Name := "SpectecTerminals"

def SrtT.lst (T : SrtT) (s : Name) : Name := (lookup T.ls s).getD STs

/-- The sort of the terms of type `τ`. -/
def SrtT.own (T : SrtT) (R : Rep) : Typ → Name
  | .op (.num .nat) => "Nat"
  | .op (.num .int) => "Int"
  | .iter t .quest => STs
  | .iter t _ => T.lst (if R.clsOf t = .other then T.own R t else ST)
  | .var x _ => (lookup T.ty x).getD ST
  | _ => ST

def SrtT.elem (T : SrtT) (R : Rep) (t : Typ) : Name := if R.clsOf t = .other then T.own R t else ST

/-- `l` is a sort of lists. -/
def lsB (M : Module) (e : Term) (l : Name) : Bool :=
  !isKind l && l != "Universal" && subB M 8 l STs && (match e with | .const _ s => subB M 6 s l | _ => false) &&
    M.ops.any fun d => d.name == "__" && d.attrs.any Attr.isAssoc && d.domain == [l, l] && d.range == l

def srtCase (M : Module) (R : Rep) (T : SrtT) (s : Name) : Case → Bool
  | .ctor _ _ srt [] _ => subB M 8 srt s
  | .ctor _ op _ args _ => appB M op (args.map (T.own R)) s
  | .transp _ t | .whole _ t => subB M 8 (T.own R t) s
  | .natw _ => subB M 8 ST s

def recB (M : Module) (e : Term) : Bool :=
  (match e with | .const _ s => s == "RecordFields" | _ => false) && unB M "{_}" "RecordFields" ST &&
    appB M "field" ["Qid", STs] "RecordFields" && !isKind "RecordFields" &&
    M.ops.any fun d => d.name == "_;_" && d.attrs.any Attr.isAssoc && d.domain == ["RecordFields", "RecordFields"] && d.range == "RecordFields"

/-! Construction of the table (`srtB` tests the result). -/

/-- The least member above all of `ss`, of `cands`. -/
def least (M : Module) (cands ss : List Name) : Name :=
  let up := cands.filter fun c => ss.all fun s => subB M 8 s c
  (up.find? fun c => up.all fun d => subB M 8 c d).getD ST

def srtOf (M : Module) (R : Rep) (T : SrtT) : Shape → Name
  | .syn t => T.own R t
  | .struct _ => ST
  | .variant cs =>
    let ss := (cs.map fun
      | .ctor _ _ srt [] _ => srt
      | .ctor _ op _ args _ =>
        let ds := M.ops.filter fun d => d.name == op && d.domain.length == args.length
        (((ds.find? fun d => (List.zipWith (fun a b => subB M 8 (T.own R a) b) args d.domain).all id).orElse
          fun _ => ds.head?).map (·.range)).getD ST
      | .transp _ t | .whole _ t => T.own R t
      | .natw _ => ST).eraseDups
    least M (ss ++ [ST]) ss

def mkSrt (M : Module) (R : Rep) (n : ℕ) : SrtT :=
  let lists := (M.ops.filter fun d => d.name == "__" && d.domain == [d.range, d.range]).map (·.range)
  let elems := (M.subsorts.map (·.1)).eraseDups.filter fun s => subB M 8 s ST && s != ST
  let ls := elems.map fun s => (s, least M lists [s])
  (List.range n).foldl (fun T _ => ⟨R.shapes.map fun p => (p.1, srtOf M R T p.2), ls⟩) ⟨[], ls⟩

/-- The tests on the entry `x ↦ sh`. -/
def srtEntry (M : Module) (R : Rep) (T : SrtT) (x : Id) (sh : Shape) : Bool :=
  let s := T.own R (.var x [])
  (match R.clsOf (.var x []) with
    | .native => subB M 8 s "Rat"
    | .seq => subB M 8 s STs
    | .other => subB M 8 s ST) &&
  match sh with
  | .syn t => subB M 8 (T.own R t) s
  | .variant cs => cs.all (srtCase M R T s)
  | .struct _ => subB M 8 ST s

def srtTests (M : Module) (R : Rep) (T : SrtT) : List (String × Bool) :=
  [("nat", natB M && !isKind STs && !isKind ST && subB M 8 "Nat" "Rat" && subB M 8 "Int" "Rat" && subB M 8 "Nat" "Int" && subB M 8 ST STs),
   ("int", unB M "-_" "NzNat" "Int"),
   ("bool", unB M "#_" "Bool" ST),
   ("num", unB M "#_" "Rat" ST),
   ("quest", unB M "_?" ST ST),
   ("seq", unB M "seq" STs ST),
   ("tuple", unB M "tuple" STs ST),
   ("lists", lsB M R.nilT STs && T.ls.all fun p => subB M 8 p.1 p.2 && lsB M R.nilT p.2),
   ("record", recB M R.emptyT),
   ("entries", R.shapes.all fun p => srtEntry M R T p.1 p.2)]

def srtB (M : Module) (R : Rep) (T : SrtT) : Bool := (srtTests M R T).all (·.2)

section
variable {M : Module} {R : Rep} {T : SrtT}

theorem lsB_sort {e : Term} {l : Name} (h : lsB M e l = true) (he : R.nilT = e) {ts : List Term} (ht : ∀ t ∈ ts, HasSort M t l) :
    HasSort M (seqT R ts) l := by
  simp only [lsB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, h3⟩, d, hd, ⟨⟨hn, a, ha, h4⟩, hdom⟩, hr⟩ := h
  match ts with
  | [] =>
    show HasSort M R.nilT l
    rw [he]
    split at h3
    · exact .up .const (subB_sound h3)
    · cases h3
  | [t] => exact ht t (by simp)
  | t :: u :: ts =>
    refine flatSort hd hn (by cases a <;> simp_all [Attr.isAssoc]) hdom hr h1 h2 ts.length _ (by simp) ht

theorem recB_sort (h : recB M R.emptyT = true) {fs : List Term} (hf : ∀ t ∈ fs, HasSort M t "RecordFields") :
    HasSort M (.app "{_}" [fieldsT R fs]) ST := by
  simp only [recB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, h3⟩, d, hd, ⟨⟨hn, a, ha, h4⟩, hdom⟩, hr⟩ := h
  refine unB_sound h2 ?_
  match fs with
  | [] =>
    show HasSort M R.emptyT _
    split at h1
    · rename_i c s he; rw [he]; simp at h1; subst h1; exact .const
    · cases h1
  | [t] => exact hf t (by simp)
  | t :: u :: ts =>
    exact flatSort hd hn (by cases a <;> simp_all [Attr.isAssoc]) hdom hr h3 (by decide) ts.length _ (by simp) hf

theorem lookup_mem {α : Type} {l : List (Id × α)} {x : Id} {a : α} (h : lookup l x = some a) : (x, a) ∈ l := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨p, h1, rfl⟩ := h
  have := List.find?_some h1
  simp at this
  rw [← this]
  exact List.mem_reverse.mp (List.mem_of_find?_eq_some h1)

/-- The sort by the class of the type. -/
def ClsSort (M : Module) (R : Rep) (τ : Typ) (t : Term) : Prop :=
  match R.clsOf τ with
  | .native => HasSort M t "Rat"
  | .seq => HasSort M t STs
  | .other => HasSort M t ST

def SrtP (M : Module) (R : Rep) (T : SrtT) (τ : Typ) (t : Term) : Mode → Prop
  | .own => HasSort M t (T.own R τ) ∧ ClsSort M R τ t
  | .elem => HasSort M t (T.elem R τ) ∧ HasSort M t ST
  | .field => HasSort M t STs

/-- **The term of a value has the sort of its type.** -/
theorem enc_sort (hb : srtB M R T = true) (h : Enc R mo τ v t) : SrtP M R T τ t mo := by
  simp only [srtB, srtTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨hnat, hk1⟩, hk2⟩, hnr⟩, hir⟩, hni⟩, hst⟩, hint, hbool, hnum, hquest, hseq, htup, ⟨hls, hlst⟩, hrec, hent⟩ := hb
  obtain ⟨n1, n2⟩ := natLit_sorts hnat
  have up : ∀ {t}, HasSort M t ST → HasSort M t STs := fun h => .up h (subB_sound hst)
  have lst : ∀ {t : Typ} {ts : List Term}, (∀ u ∈ ts, HasSort M u (T.elem R t) ∧ HasSort M u ST) →
      HasSort M (seqT R ts) (T.lst (T.elem R t)) ∧ HasSort M (seqT R ts) STs := by
    intro t ts h
    refine ⟨?_, lsB_sort hls rfl fun u hu => up (h u hu).2⟩
    unfold SrtT.lst
    cases hl : lookup T.ls (T.elem R t) with
    | none => exact lsB_sort hls rfl fun u hu => up (h u hu).2
    | some l =>
      have := List.all_eq_true.mp hlst _ (lookup_mem hl)
      simp only [Bool.and_eq_true] at this
      exact lsB_sort this.2 rfl fun u hu => .up (h u hu).1 (subB_sound this.1)
  -- the sort of `x` is enough
  have ent : ∀ {x sh} {as : List Arg}, R.shape x = some sh → srtEntry M R T x sh = true ∧ T.own R (.var x as) = T.own R (.var x []) ∧
      ∀ t, HasSort M t (T.own R (.var x [])) → ClsSort M R (.var x as) t := by
    intro x sh as hx
    have h1 := List.all_eq_true.mp hent _ (lookup_mem hx)
    refine ⟨h1, by simp [SrtT.own], fun t ht => ?_⟩
    simp only [srtEntry, Bool.and_eq_true] at h1
    have h2 := h1.1
    unfold ClsSort
    rw [show R.clsOf (.var x as) = R.clsOf (.var x []) from rfl]
    cases hc : R.clsOf (.var x []) <;> simp only [hc] at h2 ⊢ <;> exact .up ht (subB_sound h2)
  have fin : ∀ {x sh} {as : List Arg} {t}, R.shape x = some sh → (srtEntry M R T x sh = true → HasSort M t (T.own R (.var x []))) →
      SrtP M R T (.var x as) t .own := by
    intro x sh as t hx h
    obtain ⟨h1, h2, h3⟩ := ent (as := as) hx
    exact ⟨h2 ▸ h h1, h3 _ (h h1)⟩
  have cse : ∀ {x cs c}, srtEntry M R T x (.variant cs) = true → c ∈ cs → srtCase M R T (T.own R (.var x [])) c = true := by
    intro x cs c h hc
    simp only [srtEntry, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.2 _ hc
  induction h with
  | nat n => exact ⟨n1 n, .up (n1 n) (subB_sound hnr)⟩
  | int i =>
    have h : HasSort M (intLit i) "Int" := by
      cases i with
      | ofNat n => exact .up (n1 n) (subB_sound hni)
      | negSucc n => exact unB_sound hint (n2 n)
    exact ⟨h, .up h (subB_sound hir)⟩
  | bool b =>
    have h : HasSort M (boolTerm b) ST := unB_sound hbool .const
    exact ⟨h, h⟩
  | @list t vs ts hl _ ih | @plus t vs ts _ hl _ ih =>
    have := lst (t := t) (ts := ts) fun u hu => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ih i (by omega) hi
    exact this
  | none => have := lsB_sort hls (R := R) rfl (ts := []) (by simp); exact ⟨this, this⟩
  | some _ ih => have := up (unB_sound hquest ih.2); exact ⟨this, this⟩
  | tup hl₁ hl₂ _ ih =>
    have : HasSort M _ ST := unB_sound htup (lsB_sort hls (R := R) rfl fun u hu => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact up (ih i (by omega) (by omega) hi).2)
    exact ⟨this, this⟩
  | syn hx _ ih =>
    refine fin hx fun h => ?_
    simp only [srtEntry, Bool.and_eq_true] at h
    exact .up ih.1 (subB_sound h.2)
  | @ctor x as cs m op srt args tupled e es ts _ hx hc _ hl₁ hl₂ _ ih =>
    refine fin hx fun h => ?_
    have h1 := cse h hc
    match args, ts with
    | [], [] => exact .up .const (subB_sound (by simpa [srtCase] using h1))
    | [], _ :: _ => simp at hl₁; subst hl₁; simp at hl₂
    | _ :: _, [] => simp at hl₂; subst hl₂; simp at hl₁
    | a :: args, u :: ts =>
      simp only [srtCase] at h1
      refine appB_sound h1 (by simp at hl₁ hl₂ ⊢; omega) fun i h₁ h₂ => ?_
      simp only [List.length_map] at h₂
      have := (ih i (by omega) h₂ h₁).1
      simp only [List.getElem_map]
      exact this
  | transp _ hx hc _ ih | whole _ hx hc _ ih =>
    exact fin hx fun h => .up ih.1 (subB_sound (by simpa [srtCase] using cse h hc))
  | natw _ n hx hc =>
    exact fin hx fun h => .up (unB_sound hnum (.up (n1 n) (subB_sound hnr))) (subB_sound (by simpa [srtCase] using cse h hc))
  | @str x as fs efs ts _ hx hl₁ hl₂ _ _ ih =>
    refine fin hx fun h => ?_
    simp only [srtEntry, Bool.and_eq_true] at h
    refine .up (recB_sort hrec fun u hu => ?_) (subB_sound h.2)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    simp only [List.length_zipWith, List.length_map] at hi
    simp only [List.getElem_zipWith, fieldT]
    simp only [recB, Bool.and_eq_true] at hrec
    refine appB_sound hrec.1.1.2 rfl fun j h₁ h₂ => ?_
    match j with
    | 0 => exact .const
    | 1 => exact ih i (by omega) (by omega) (by omega)
    | j + 2 => simp at h₁
  | elemSeq hc _ ih =>
    have h1 := ih.2; simp only [ClsSort, hc] at h1
    have := unB_sound hseq h1
    simp [SrtP, SrtT.elem, hc, this]
  | elemNat hc _ ih =>
    have h1 := ih.2; simp only [ClsSort, hc] at h1
    have := unB_sound hnum h1
    simp [SrtP, SrtT.elem, hc, this]
  | elemOther hc _ ih =>
    have h1 := ih.2; simp only [ClsSort, hc] at h1
    simp [SrtP, SrtT.elem, hc, h1, ih.1]
  | fieldNat hc _ ih =>
    have h1 := ih.2; simp only [ClsSort, hc] at h1
    exact up (unB_sound hnum h1)
  | @fieldOther t _ _ hc _ ih =>
    have h1 := ih.2
    unfold ClsSort at h1
    cases h : R.clsOf t <;> simp only [h] at h1 hc
    · exact absurd rfl hc
    · exact h1
    · exact up h1

/-! ## The test for `MaOk` -/

/-- The terms of type `t` are elements, if those of the types in `A` are. -/
def atTyp (A : List Id) : Typ → Bool
  | .var x _ => A.contains x
  | _ => true

/-- The terms of the type `x` are elements with a free head. -/
def atEntry (M : Module) (R : Rep) (K : List Name) (A : List Id) (x : Id) : Bool :=
  match R.shape x with
  | some (.syn t) => atTyp A t
  | some (.struct _) => true
  | some (.variant cs) => cs.all fun
    | .ctor _ op srt args _ => op != "#_" && if args.isEmpty then K.contains srt && !tEq (.const op srt) R.nilT else freeB M K "__" op
    | .transp _ t | .whole _ t => atTyp A t
    | .natw _ => true
  | none => true

/-- The types that satisfy `atEntry`. -/
def atoms (M : Module) (R : Rep) (K : List Name) : List Id :=
  (List.range 8).foldl (fun A _ => A.filter (atEntry M R K A)) (R.shapes.map (·.1))

/-- `SemiOp` for the operator `g`. `K`: the sorts in the kind of the sequences. -/
def semiOpB (M : Module) (K : List Name) (g : Name) : Bool :=
  g != "__" && (M.ops.all fun d => d.name != g ||
    ((!(d.attrs.any fun a => a.isAssoc || a.isComm || a.isId) || !K.contains (baseSort (d.domain.headD ""))) && d.range != "Universal" &&
      (K.contains (baseSort d.range) || d.domain.any fun s => !isKind s && s != "Universal" && !K.contains s))) &&
  (M.ops.all fun d => !isIterOp d || (d.name != g && !iterPrefixed d.name g)) && M.mbs.all (Mb.appB fun f => f != g)

theorem semiOpB_sound {K : List Name} (hK : ∀ s ∈ K, SameKind M STs s) (hs : STs ∈ K) (hk : ∀ p ∈ M.subsorts, K.contains p.1 = K.contains p.2)
    (h : semiOpB M K g = true) : SemiOp M STs "__" g := by
  have hn : ∀ {s}, K.contains s = false → ¬ SameKind M STs s := fun {s} h h' => by
    have := (kind_closed hk h').mp hs
    simp [this] at h
  simp only [semiOpB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have k : ∀ d ∈ M.ops, d.name = g → _ := fun d hd hn => (Bool.or_eq_true _ _ ▸ h2 d hd).resolve_left (by simp [hn])
  refine ⟨h1, fun d hd he hx => ?_, fun d hd he => ?_, fun d hd hi => ?_, fun q hq => ?_⟩
  · have := k d hd he
    simp only [Bool.and_eq_true] at this
    refine hn ?_
    have h5 : (d.attrs.any fun a => a.isAssoc || a.isComm || a.isId) = true := by
      rcases hx with h | h | ⟨e, h | h | h⟩ <;> exact List.any_eq_true.mpr ⟨_, h, rfl⟩
    rw [h5] at this; simpa using this.1.1
  · have := k d hd he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true'] at this
    refine ⟨this.1.2, this.2.imp (fun h => hK _ (by simpa using h)) ?_⟩
    rintro ⟨s, a, ⟨b, c⟩, e⟩; exact ⟨s, a, b, c, hn e⟩
  · have := h3 d hd
    rw [show isIterOp d = true from List.any_eq_true.mpr ⟨_, hi, rfl⟩] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    exact ⟨this.1, ne_iterName this.2⟩
  · obtain ⟨f, as, h5, h6⟩ := Mb.appB_sound (h4 q hq)
    exact ⟨f, as, h5, by simpa using h6⟩

/-- The terms of type `τ` are in the kind of the sequences only. -/
def okC (R : Rep) (A B : List Id) : Typ → Bool
  | .var x as => (A.contains x && match R.clsOf (.var x as) with | .other => true | _ => false) || B.contains x
  | .iter (.var x _) .star => A.contains x
  | _ => false

def semiEntry (M : Module) (R : Rep) (K : List Name) (A B : List Id) (x : Id) : Bool :=
  match R.shape x with
  | some (.variant cs) => cs.all fun
    | .ctor _ op _ args _ => op != "#_" && !args.isEmpty && args.all (okC R A B) && semiOpB M K op
    | _ => false
  | _ => false

/-- The types that satisfy `semiEntry`. -/
def semis (M : Module) (R : Rep) (K : List Name) (A : List Id) : List Id :=
  (List.range 6).foldl (fun B _ => B.filter (semiEntry M R K A B)) ((R.shapes.map (·.1)).filter (!A.contains ·))

def maTests (M : Module) (R : Rep) (T : SrtT) (K : List Name) (A : List Id) : List (String × Bool) :=
  seqTests M K STs "__" R.nilT ++ srtTests M R T ++
  [("free", (["#_", "seq", "tuple", "{_}"] : List Name).all (freeB M K "__")),
   ("atoms", A.all (atEntry M R K A)), ("semis", (semis M R K A).all (semiEntry M R K A (semis M R K A)))]

def maOkB (M : Module) (R : Rep) (T : SrtT) (K : List Name) (A : List Id) : Bool := (maTests M R T K A).all (·.2)

theorem semis_sound {K : List Name} {A B : List Id} (hK : ∀ s ∈ K, SameKind M STs s) (hs : STs ∈ K)
    (hk : ∀ p ∈ M.subsorts, K.contains p.1 = K.contains p.2) (hg : SeqMod M STs "__" R.nilT (freeB M K "__" · = true))
    (hel : ∀ x as v t, x ∈ A → Enc R .elem (.var x as) v t → Maude.Atom M STs R.nilT (freeB M K "__" · = true) t)
    (hB : ∀ x ∈ B, semiEntry M R K A B x = true) :
    (∀ x cs, x ∈ B → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → op ≠ "#_" ∧ args ≠ []) ∧
    (∀ x cs, x ∈ B → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → ∀ as v t ts, ts ≠ [] →
      Enc R .own (.var x as) v t → AxEq M (.app op ts) t → ∃ us, t = .app op us ∧ List.Forall₂ (AxEq M) ts us) ∧
    ∀ x cs, x ∈ B → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → SemiOp M STs "__" op ∧
      ∀ a ∈ args, ∀ v t, Enc R .own a v t → OnlyK M STs t := by
  have ent : ∀ {x cs}, x ∈ B → R.shape x = some (.variant cs) → ∀ c ∈ cs, ∃ m op srt args tp, c = .ctor m op srt args tp ∧
      op ≠ "#_" ∧ args ≠ [] ∧ (∀ a ∈ args, okC R A B a = true) ∧ SemiOp M STs "__" op := by
    intro x cs hx hsh c hc
    have := hB x hx
    simp only [semiEntry, hsh] at this
    have := List.all_eq_true.mp this c hc
    cases c with
    | ctor m op srt args tp =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at this
      exact ⟨_, _, _, _, _, rfl, this.1.1.1, this.1.1.2, this.1.2, semiOpB_sound hK hs hk this.2⟩
    | _ => cases this
  -- a value of `x ∈ B` is a constructor term with arguments in the kind of the sequences
  have key : ∀ {mo τ v t}, Enc R mo τ v t → mo = .own → okC R A B τ = true → OnlyK M STs t ∧
      ∀ x as, τ = .var x as → x ∈ B → ∃ op us, t = .app op us ∧ SemiOp M STs "__" op ∧ ∀ a ∈ us, OnlyK M STs a := by
    have fromA : ∀ {x as v t}, x ∈ A → R.clsOf (.var x as) = .other → Enc R .own (.var x as) v t → OnlyK M STs t := by
      intro x as v t hA hc he
      exact Seq.onlyK hg (.atom (hel _ _ _ _ hA (.elemOther hc he)))
    have varA : ∀ {x as v t}, Enc R .own (.var x as) v t → okC R A B (.var x as) = true → x ∉ B → OnlyK M STs t := by
      intro x as v t he ho hn
      simp only [okC, Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ho
      obtain ⟨h1, h2⟩ := ho.resolve_right hn
      refine fromA h1 ?_ he
      split at h2 <;> simp_all
    intro mo τ v t h
    induction h with
    | nat | int | bool | plus | none | some | tup => intro _ h; simp [okC] at h
    | @list t vs ts hl he _ =>
      intro _ h
      refine ⟨?_, by simp⟩
      cases t with
      | var x as =>
        rw [seqT_seqOf]
        refine Seq.onlyK hg (seq_seqOf fun u hu => ?_)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact hel _ _ _ _ (by simpa [okC] using h) (he i (by omega) hi)
      | _ => simp [okC] at h
    | @ctor x as cs m op srt args tupled e es ts t₁ hx hc hp hl₁ hl₂ hcomp ih =>
      intro _ ho
      by_cases hb : x ∈ B
      · obtain ⟨_, _, _, _, _, h1, -, h3, h4, h5⟩ := ent hb hx _ hc
        cases h1
        have h6 : ∀ a ∈ ts, OnlyK M STs a := by
          intro a ha
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          exact (ih i (by omega) (by omega) hi rfl (h4 _ (List.getElem_mem _))).1
        have h7 : ctorT op srt ts = .app op ts := by
          cases ts with
          | nil => exact (h3 (lnil (hl₂.symm.trans hl₁) rfl)).elim
          | cons => rfl
        rw [h7]
        exact ⟨h5.onlyK hg h6, fun _ _ _ _ => ⟨_, _, rfl, h5, h6⟩⟩
      · exact ⟨varA (.ctor t₁ hx hc hp hl₁ hl₂ hcomp) ho hb, fun y _ hy h => by cases hy; exact (hb h).elim⟩
    | @syn x as t v u hx he _ =>
      intro _ ho
      by_cases hb : x ∈ B
      · have := hB x hb; simp [semiEntry, hx] at this
      · exact ⟨varA (.syn hx he) ho hb, fun y _ hy h => by cases hy; exact (hb h).elim⟩
    | @transp x _ _ _ _ _ _ t₁ hx hc he _ =>
      intro _ ho
      by_cases hb : x ∈ B
      · obtain ⟨_, _, _, _, _, h1, -⟩ := ent hb hx _ hc; cases h1
      · exact ⟨varA (.transp t₁ hx hc he) ho hb, fun y _ hy h => by cases hy; exact (hb h).elim⟩
    | @whole x _ _ _ _ _ _ t₁ hx hc he _ =>
      intro _ ho
      by_cases hb : x ∈ B
      · obtain ⟨_, _, _, _, _, h1, -⟩ := ent hb hx _ hc; cases h1
      · exact ⟨varA (.whole t₁ hx hc he) ho hb, fun y _ hy h => by cases hy; exact (hb h).elim⟩
    | @natw x _ _ _ t₁ n hx hc =>
      intro _ ho
      by_cases hb : x ∈ B
      · obtain ⟨_, _, _, _, _, h1, -⟩ := ent hb hx _ hc; cases h1
      · exact ⟨varA (.natw t₁ n hx hc) ho hb, fun y _ hy h => by cases hy; exact (hb h).elim⟩
    | @str x as fs efs ts t₁ hx hl₁ hl₂ ha he _ =>
      intro _ ho
      by_cases hb : x ∈ B
      · have := hB x hb; simp [semiEntry, hx] at this
      · exact ⟨varA (.str t₁ hx hl₁ hl₂ ha he) ho hb, fun y _ hy h => by cases hy; exact (hb h).elim⟩
    | _ => intro h; cases h
  refine ⟨fun x cs hx hsh m op srt args tp hc => ?_, fun x cs hx hsh m op srt args tp hc as v t ts _ he hax => ?_, fun x cs hx hsh m op srt args tp hc => ?_⟩
  · obtain ⟨_, _, _, _, _, h1, h2, h3, -⟩ := ent hx hsh _ hc
    cases h1; exact ⟨h2, h3⟩
  · obtain ⟨_, _, _, _, _, h1, -, -, -, h5⟩ := ent hx hsh _ hc
    cases h1
    obtain ⟨op', us, rfl, h6, h7⟩ := (key he rfl (by simp [okC, hx])).2 _ _ rfl hx
    obtain ⟨rfl, h8⟩ := h6.inv hg h7 h5.ne hax
    exact ⟨us, rfl, h8⟩
  · obtain ⟨_, _, _, _, _, h1, -, -, h4, h5⟩ := ent hx hsh _ hc
    cases h1
    exact ⟨h5, fun a ha v t he => (key he rfl (h4 a ha)).1⟩

theorem maOkB_sound {K : List Name} {A : List Id} (hR : RepWF R) (hK : ∀ s ∈ K, SameKind M STs s) (hs : STs ∈ K)
    (h : maOkB M R T K A = true) : MaOk M R STs (freeB M K "__" · = true) (· ∈ A) (· ∈ semis M R K A) ∧ srtB M R T = true := by
  simp only [maOkB, maTests, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨h1, h2⟩, ⟨hf1, hf2, hf3, hf4⟩, h4, hB⟩ := h
  have hsrt : srtB M R T = true := h2
  have hsm := seqModB_sound hK hs h1
  have hct : ∀ x cs, x ∈ A → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs →
      op ≠ "#_" ∧ (args ≠ [] → freeB M K "__" op = true) ∧ (args = [] → SameKind M STs srt ∧ Term.const op srt ≠ R.nilT) := by
    intro x cs hA hx m op srt args tp hc
    have := List.all_eq_true.mp h4 _ hA
    simp only [atEntry, hx] at this
    have := List.all_eq_true.mp this _ hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨h5, h6⟩ := this
    refine ⟨h5, fun h => ?_, fun h => ?_⟩
    · cases args with
      | nil => exact absurd rfl h
      | cons => simpa using h6
    · subst h
      simp only [List.isEmpty_nil, if_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true'] at h6
      refine ⟨hK _ h6.1, fun h => ?_⟩
      rw [(tEq_iff _ _).mpr h] at h6; cases h6.2
  suffices hall : (∀ τ v t, Enc R .elem τ v t → HasSort M t STs) ∧
      ∀ x as v t, x ∈ A → Enc R .elem (.var x as) v t → Maude.Atom M STs R.nilT (freeB M K "__" · = true) t by
    obtain ⟨hB1, hB2, -⟩ := semis_sound hK hs (by
      have := h1; simp only [seqModB, seqTests, List.all_cons, Bool.and_eq_true] at this
      have := this.2.2.2.2.2.2.2.2.1
      simp only [List.all_eq_true, Bool.and_eq_true] at this
      exact fun p hp => beq_iff_eq.mp (this p hp).1) hsm hall.2 (fun x hx => List.all_eq_true.mp hB x hx)
    exact ⟨⟨hsm, hall.1, hall.2, hf1, hct, hB1, hB2⟩, hsrt⟩
  refine ⟨fun τ v t h => ?_, fun x as v t hA h => ?_⟩
  · have := (enc_sort hsrt h).2
    simp only [srtB, srtTests, List.all_cons, Bool.and_eq_true] at hsrt
    exact .up this (subB_sound hsrt.1.2)
  · have key : ∀ {mo τ v t}, Enc R mo τ v t → (mo = .own → atTyp A τ = true → R.clsOf τ = .other →
        Maude.Atom M STs R.nilT (freeB M K "__" · = true) t) := by
      intro mo τ v t h
      induction h with
      | nat | int => intro _ _ h; simp [Rep.clsOf] at h
      | bool => intro _ _ _; exact .app hf1
      | list | plus | none | some => intro _ _ h; simp [Rep.clsOf] at h
      | tup => intro _ _ _; exact .app hf3
      | @syn x as t v u hx _ ih =>
        intro _ hA h
        have h5 := List.all_eq_true.mp h4 x (by simpa [atTyp] using hA)
        simp only [atEntry, hx] at h5
        exact ih rfl h5 ((hR.cls x _ hx).symm.trans h)
      | @ctor x as cs m op srt args tupled e es ts _ hx hc _ hl₁ hl₂ _ _ =>
        intro _ hA _
        obtain ⟨-, h1, h2⟩ := hct _ _ (by simpa [atTyp] using hA) hx _ _ _ _ _ hc
        exact ctorT_atom (fun h => h1 fun h' => h (lnil (hl₁.symm.trans hl₂) h')) (fun h => h2 (lnil (hl₂.symm.trans hl₁) h))
      | @transp x _ _ _ _ _ _ _ hx hc _ ih =>
        intro _ hA h
        have h5 := List.all_eq_true.mp h4 x (by simpa [atTyp] using hA)
        simp only [atEntry, hx] at h5
        exact ih rfl (List.all_eq_true.mp h5 _ hc) (((hR.cls _ _ hx).1 _ _ hc).symm.trans h)
      | @whole x _ _ _ _ _ _ _ hx hc _ ih =>
        intro _ hA h
        have h5 := List.all_eq_true.mp h4 x (by simpa [atTyp] using hA)
        simp only [atEntry, hx] at h5
        exact ih rfl (List.all_eq_true.mp h5 _ hc) (((hR.cls _ _ hx).2.1 _ _ hc).symm.trans h)
      | natw => intro _ _ _; exact .app hf1
      | str => intro _ _ _; exact .app hf4
      | _ => intro h; cases h
    cases h with
    | elemSeq => exact .app hf2
    | elemNat => exact .app hf1
    | elemOther hc h => exact key h rfl (by simpa [atTyp] using hA) hc

theorem maOkB_sem {K : List Name} {A : List Id} (hm : MaOk M R STs (freeB M K "__" · = true) (· ∈ A) (· ∈ semis M R K A)) (hK : ∀ s ∈ K, SameKind M STs s)
    (hs : STs ∈ K) (h : maOkB M R T K A = true) : ∀ x cs, x ∈ semis M R K A → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs →
      SemiOp M STs "__" op ∧ ∀ a ∈ args, ∀ v t, Enc R .own a v t → OnlyK M STs t := by
  simp only [maOkB, maTests, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨h1, h2⟩, -, h4, hB⟩ := h
  exact (semis_sound hK hs (by
      have := h1; simp only [seqModB, seqTests, List.all_cons, Bool.and_eq_true] at this
      have := this.2.2.2.2.2.2.2.2.1
      simp only [List.all_eq_true, Bool.and_eq_true] at this
      exact fun p hp => beq_iff_eq.mp (this p hp).1) hm.sm hm.el (fun x hx => List.all_eq_true.mp hB x hx)).2.2

end

end RuleTr
