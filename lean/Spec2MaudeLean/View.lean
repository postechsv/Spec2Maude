import Spec2MaudeLean.RelRules

/-!
# Sequences modulo the axioms (step 13 of `PLAN.md`)

A Maude term of the kind of terminal sequences is a list of atoms, written with `h` (`__`) and
its identity `e` (`nil`) in some grouping. `Seq t ts` reads off the atoms `ts` of `t`; atoms are
constants and applications of operators without axioms (`F`). `SeqMod.axEq`: terms that are
equal modulo the axioms have the same atoms, up to the axioms inside the arguments. This is
how a pattern such as `VAL* (TRAP ADMININSTR*)` is matched against an encoded value.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- `h` (identity `e`) is the concatenation of the kind of `R`; the operators in `F` have no
axioms and a result in this kind. All fields are decidable tests on the module. -/
structure SeqMod (M : Module) (R h : Name) (e : Term) (F : Name → Prop) : Prop where
  free : ∀ d ∈ M.ops, F d.name → Attr.assoc ∉ d.attrs ∧ Attr.comm ∉ d.attrs ∧
    (∀ e, Attr.id e ∉ d.attrs ∧ Attr.leftId e ∉ d.attrs ∧ Attr.rightId e ∉ d.attrs) ∧
    d.range ≠ "Universal" ∧ SameKind M R (baseSort d.range)
  nk : NoKindSub M
  fh : ¬ F h
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → ¬ F d.name ∧ d.name ≠ h ∧
    ∀ n, ¬ F (iterName d.name n) ∧ iterName d.name n ≠ h
  hcomm : ∀ d ∈ M.ops, d.name = h → Attr.comm ∉ d.attrs
  econst : ∃ c s, e = .const c s ∧ SameKind M R s ∧ SubsortStar M s R
  idOp : ∀ d ∈ M.ops, ∀ e', Attr.id e' ∈ d.attrs ∨ Attr.leftId e' ∈ d.attrs ∨ Attr.rightId e' ∈ d.attrs →
    (d.name = h ∨ SameKind M R (baseSort (d.domain.headD ""))) → d.name = h ∧ e' = e
  hsorts : ∀ d ∈ M.ops, d.name = h → d.range ≠ "Universal" ∧
    ∀ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal" ∧ SameKind M s d.range
  hdecl : ∃ d ∈ M.ops, d.name = h ∧ Attr.assoc ∈ d.attrs ∧ Attr.id e ∈ d.attrs ∧ d.domain = [R, R] ∧ d.range = R
  sort : isKind R = false ∧ R ≠ "Universal"
  mbs : ∀ q ∈ M.mbs, q.AppOf fun f => ¬ F f ∧ f ≠ h

/-- An element of a sequence. -/
inductive Atom (M : Module) (R : Name) (e : Term) (F : Name → Prop) : Term → Prop
  | app (hf : F f) : Atom M R e F (.app f as)
  | const (hs : SameKind M R s) (he : Term.const c s ≠ e) : Atom M R e F (.const c s)

mutual
/-- `t` is the sequence of the atoms `ts`. -/
inductive Seq (M : Module) (R h : Name) (e : Term) (F : Name → Prop) : Term → List Term → Prop
  | unit : Seq M R h e F e []
  | atom (ha : Atom M R e F t) : Seq M R h e F t [t]
  | app (hl : 2 ≤ l.length) (ha : SeqL M R h e F l ts) : Seq M R h e F (.app h l) ts
inductive SeqL (M : Module) (R h : Name) (e : Term) (F : Name → Prop) : List Term → List Term → Prop
  | nil : SeqL M R h e F [] []
  | cons (h₁ : Seq M R h e F t ts) (h₂ : SeqL M R h e F l us) : SeqL M R h e F (t :: l) (ts ++ us)
end

/-- Equal atoms: the same operator on arguments equal modulo the axioms. -/
inductive AtEq (M : Module) (F : Name → Prop) : Term → Term → Prop
  | app (hf : F f) (h : List.Forall₂ (AxEq M) as bs) : AtEq M F (.app f as) (.app f bs)
  | const : AtEq M F (.const c s) (.const c s)

section
variable {M : Module} {R h : Name} {e : Term} {F : Name → Prop}

theorem Atom.refl' (ha : Atom M R e F t) : AtEq M F t t := by
  cases ha with
  | app hf => exact .app hf (List.forall₂_same.mpr fun _ _ => .refl)
  | const => exact .const

theorem AtEq.trans (h₁ : AtEq M F t u) (h₂ : AtEq M F u v) : AtEq M F t v := by
  have key : ∀ {as bs cs : List Term}, List.Forall₂ (AxEq M) as bs → List.Forall₂ (AxEq M) bs cs →
      List.Forall₂ (AxEq M) as cs := by
    intro as bs cs h
    induction h generalizing cs with
    | nil => exact id
    | cons h _ ih => intro h₂; cases h₂ with | cons h' h'' => exact .cons (h.trans h') (ih h'')
  cases h₁ with
  | app hf h₁ => cases h₂ with
    | app _ h₂ => exact .app hf (key h₁ h₂)
  | const => exact h₂

theorem AtEq.axEq (h : AtEq M F t u) : AxEq M t u := by
  cases h with
  | app _ h => exact axEq_app h
  | const => exact .refl

theorem Seq.atoms : ∀ {t ts}, Seq M R h e F t ts → ∀ x ∈ ts, Atom M R e F x := by
  intro t ts hs
  refine Seq.rec (motive_1 := fun _ ts _ => ∀ x ∈ ts, Atom M R e F x)
    (motive_2 := fun _ ts _ => ∀ x ∈ ts, Atom M R e F x) ?_ ?_ ?_ ?_ ?_ hs
  · simp
  · intro t ha x hx; obtain rfl := List.mem_singleton.mp hx; exact ha
  · intro l ts _ _ ih; exact ih
  · simp
  · intro t ts l us _ _ ih₁ ih₂ x hx
    rcases List.mem_append.mp hx with hx | hx
    exacts [ih₁ x hx, ih₂ x hx]

theorem seqL_append : ∀ {l₁ l₂ ts}, SeqL M R h e F (l₁ ++ l₂) ts ↔
    ∃ ts₁ ts₂, ts = ts₁ ++ ts₂ ∧ SeqL M R h e F l₁ ts₁ ∧ SeqL M R h e F l₂ ts₂
  | [], l₂, ts => ⟨fun h => ⟨[], ts, rfl, .nil, h⟩, by rintro ⟨_, _, rfl, h, h'⟩; cases h; exact h'⟩
  | t :: l₁, l₂, ts => by
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ =>
        obtain ⟨a, b, rfl, h3, h4⟩ := seqL_append.mp h₂
        exact ⟨_, b, (List.append_assoc _ _ _).symm, .cons h₁ h3, h4⟩
    · rintro ⟨_, b, rfl, h, h'⟩
      cases h with
      | cons h₁ h₂ =>
        rw [List.append_assoc]
        exact .cons h₁ (seqL_append.mpr ⟨_, _, rfl, h₂, h'⟩)

theorem seqL_one : SeqL M R h e F [t] ts ↔ Seq M R h e F t ts :=
  ⟨fun h => by cases h with | cons h h' => cases h'; simpa using h, fun h => by simpa using SeqL.cons h .nil⟩

theorem seqL_cons : SeqL M R h e F (t :: l) ts ↔
    ∃ ts₁ ts₂, ts = ts₁ ++ ts₂ ∧ Seq M R h e F t ts₁ ∧ SeqL M R h e F l ts₂ := by
  rw [show t :: l = [t] ++ l from rfl, seqL_append]
  simp only [seqL_one]

theorem Seq.app_inv (hg : SeqMod M R h e F) (hs : Seq M R h e F (.app f l) ts) :
    (F f ∧ ts = [.app f l]) ∨ (f = h ∧ 2 ≤ l.length ∧ SeqL M R h e F l ts) := by
  obtain ⟨c, s, rfl, -, -⟩ := hg.econst
  generalize ht : Term.app f l = t at hs
  cases hs with
  | unit => cases ht
  | atom ha => subst ht; cases ha with | app hf => exact .inl ⟨hf, rfl⟩
  | app hl ha => cases ht; exact .inr ⟨rfl, hl, ha⟩

/-- `e` is the empty sequence only. -/
theorem Seq.unit_inv (hg : SeqMod M R h e F) (hs : Seq M R h e F e ts) : ts = [] := by
  obtain ⟨c, s, rfl, -, -⟩ := hg.econst
  generalize ht : Term.const c s = t at hs
  cases hs with
  | unit => rfl
  | atom ha => cases ha with
    | app => cases ht
    | const _ he => exact absurd ht.symm (by simpa using he)
  | app => cases ht

/-- The atoms of `t` are atoms of `u`. -/
def Keep (M : Module) (R h : Name) (e : Term) (F : Name → Prop) (t u : Term) : Prop :=
  ∀ ts, Seq M R h e F t ts → ∃ us, Seq M R h e F u us ∧ List.Forall₂ (AtEq M F) ts us

theorem at_refl {ts : List Term} (h : ∀ x ∈ ts, Atom M R e F x) : List.Forall₂ (AtEq M F) ts ts :=
  List.forall₂_same.mpr fun x hx => (h x hx).refl'

theorem seqL_atoms {l ts} (hs : SeqL M R h e F l ts) (hl : 2 ≤ l.length) : ∀ x ∈ ts, Atom M R e F x :=
  Seq.atoms (.app hl hs)

theorem seqL_atoms' : ∀ {l ts}, SeqL M R h e F l ts → ∀ x ∈ ts, Atom M R e F x
  | [], _, .nil => by simp
  | _ :: _, _, .cons h₁ h₂ => by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    exacts [h₁.atoms x hx, seqL_atoms' h₂ x hx]

theorem forall₂_app {α β : Type} {P : α → β → Prop} {a a' : List α} {b b' : List β}
    (h : List.Forall₂ P a b) (h' : List.Forall₂ P a' b') : List.Forall₂ P (a ++ a') (b ++ b') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem keep_cong (hg : SeqMod M R h e F) (hx : AxEq M a b) (ih : Keep M R h e F a b) :
    Keep M R h e F (.app f (xs ++ a :: ys)) (.app f (xs ++ b :: ys)) := by
  intro ts hs
  rcases hs.app_inv hg with ⟨hf, rfl⟩ | ⟨rfl, hl, hL⟩
  · exact ⟨_, .atom (.app hf), .cons (.app hf (forall₂_app (List.forall₂_same.mpr fun _ _ => .refl)
      (.cons hx (List.forall₂_same.mpr fun _ _ => .refl)))) .nil⟩
  · obtain ⟨t₁, t₂, rfl, h1, h2⟩ := seqL_append.mp hL
    obtain ⟨t₃, t₄, rfl, h3, h4⟩ := seqL_cons.mp h2
    obtain ⟨us, h5, h6⟩ := ih _ h3
    exact ⟨_, .app (by simpa using hl) (seqL_append.mpr ⟨_, _, rfl, h1, .cons h5 h4⟩),
      forall₂_app (at_refl (seqL_atoms' h1)) (forall₂_app h6 (at_refl (seqL_atoms' h4)))⟩

theorem keep_same (h' : ∀ ts, Seq M R h e F t ts → Seq M R h e F u ts) : Keep M R h e F t u :=
  fun ts hs => ⟨ts, h' ts hs, at_refl hs.atoms⟩

theorem SeqMod.base (hg : SeqMod M R h e F) (hs : SameKind M R s) : SameKind M R (baseSort s) := by
  have := SameKind.base hg.nk hs; rwa [baseSort_sort hg.sort.1] at this

mutual
theorem SeqMod.keep (hg : SeqMod M R h e F) : AxEq M t u → Keep M R h e F t u ∧ Keep M R h e F u t
  | .refl => ⟨keep_same fun _ h => h, keep_same fun _ h => h⟩
  | .symm h' => (hg.keep h').symm
  | .trans h₁ h₂ => by
    have i₁ := hg.keep h₁
    have i₂ := hg.keep h₂
    have comp : ∀ {a b c}, Keep M R h e F a b → Keep M R h e F b c → Keep M R h e F a c := by
      intro a b c h h' ts hs
      obtain ⟨us, h1, h2⟩ := h ts hs
      obtain ⟨vs, h3, h4⟩ := h' us h1
      refine ⟨vs, h3, ?_⟩
      clear h1 h3 hs
      induction h2 generalizing vs with
      | nil => cases h4; exact .nil
      | cons h _ ih => cases h4 with | cons h' h'' => exact .cons (h.trans h') (ih _ h'')
    exact ⟨comp i₁.1 i₂.1, comp i₂.2 i₁.2⟩
  | .cong h' => ⟨keep_cong hg h' (hg.keep h').1, keep_cong hg h'.symm (hg.keep h').2⟩
  | .assoc (d := d) (f := f) (xs := xs) (ys := ys) (zs := zs) hd hn ha _ hy hxz => by
    have hF : ¬ F f := fun h => (hg.free _ hd (hn ▸ h)).1 ha
    have hne : 0 < xs.length + zs.length := by
      have := List.length_pos_iff.mpr hxz; simpa using this
    constructor <;> refine keep_same fun ts hs => ?_
    · rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨rfl, hl, hL⟩
      · exact absurd h1 hF
      obtain ⟨t₁, t₂, rfl, h1, h2⟩ := seqL_append.mp hL
      obtain ⟨t₃, t₄, rfl, h3, h4⟩ := seqL_cons.mp h2
      rcases h3.app_inv hg with ⟨h5, -⟩ | ⟨-, -, h5⟩
      · exact absurd h5 hF
      refine .app (by simp; omega) ?_
      rw [List.append_assoc]
      exact seqL_append.mpr ⟨_, _, rfl, h1, seqL_append.mpr ⟨_, _, rfl, h5, h4⟩⟩
    · rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨rfl, hl, hL⟩
      · exact absurd h1 hF
      rw [List.append_assoc] at hL
      obtain ⟨t₁, t₂, rfl, h1, h2⟩ := seqL_append.mp hL
      obtain ⟨t₃, t₄, rfl, h3, h4⟩ := seqL_append.mp h2
      exact .app (by simp; omega) (seqL_append.mpr ⟨_, _, rfl, h1, .cons (.app hy h3) h4⟩)
  | .comm (d := d) (f := f) (a := x) (b := y) hd hn ha _ _ => by
    have key : ∀ x y ts, ¬ Seq M R h e F (.app f [x, y]) ts := by
      intro x y ts hs
      rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (hg.free _ hd (hn ▸ h1)).2.1 ha
      · exact hg.hcomm _ hd (hn.trans h1) ha
    exact ⟨fun ts hs => (key _ _ _ hs).elim, fun ts hs => (key _ _ _ hs).elim⟩
  | .leftId (d := d) (f := f) (e := e') (a := x) hd hn he hk => by
    have hF : ¬ F f := fun h => by have := (hg.free _ hd (hn ▸ h)).2.2.1 e'; tauto
    have hcase := hg.idOp _ hd e' (by tauto)
    constructor <;> refine keep_same fun ts hs => ?_
    · rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨rfl, -, hL⟩
      · exact absurd h1 hF
      obtain ⟨-, rfl⟩ := hcase (.inl hn)
      obtain ⟨t₁, t₂, rfl, h1, h2⟩ := seqL_cons.mp hL
      obtain rfl := h1.unit_inv hg
      exact seqL_one.mp h2
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hg.inKind hk hs))
      obtain rfl := hn.symm.trans h1
      exact .app (by simp) (seqL_cons.mpr ⟨[], ts, rfl, .unit, seqL_one.mpr hs⟩)
  | .rightId (d := d) (f := f) (e := e') (a := x) hd hn he hk => by
    have hF : ¬ F f := fun h => by have := (hg.free _ hd (hn ▸ h)).2.2.1 e'; tauto
    have hcase := hg.idOp _ hd e' (by tauto)
    constructor <;> refine keep_same fun ts hs => ?_
    · rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨rfl, -, hL⟩
      · exact absurd h1 hF
      obtain ⟨-, rfl⟩ := hcase (.inl hn)
      obtain ⟨t₁, t₂, rfl, h1, h2⟩ := seqL_cons.mp hL
      obtain rfl := (seqL_one.mp h2).unit_inv hg
      simpa using h1
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hg.inKind hk hs))
      obtain rfl := hn.symm.trans h1
      exact .app (by simp) (seqL_cons.mpr ⟨ts, [], by simp, hs, seqL_one.mpr .unit⟩)
  | .iter1 hd hn ha _ => by
    obtain ⟨h1, h2, h3⟩ := hg.iter _ hd ha
    subst hn
    constructor <;> intro ts hs <;> rcases hs.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    exacts [((h3 1).1 h').elim, ((h3 1).2 h').elim, (h1 h').elim, (h2 h').elim]
  | .iterSucc (n := n) hd hn ha _ => by
    obtain ⟨h1, h2, h3⟩ := hg.iter _ hd ha
    subst hn
    constructor <;> intro ts hs <;> rcases hs.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    exacts [((h3 _).1 h').elim, ((h3 _).2 h').elim, (h1 h').elim, (h2 h').elim]
theorem SeqMod.hasSort (hg : SeqMod M R h e F) : HasSort M t s → Seq M R h e F t ts → SameKind M R (baseSort s)
  | .const, hs => by
    obtain ⟨c₀, s₀, he₀, hs₀, -⟩ := hg.econst
    generalize ht : Term.const _ _ = t at hs
    cases hs with
    | unit => rw [he₀] at ht; cases ht; exact hg.base hs₀
    | atom ha => cases ha with
      | app => cases ht
      | const h' _ => cases ht; exact hg.base h'
    | app => cases ht
  | .app (d := d) (as := as) hd hn hl hfit _, hs => by
    rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨hfh, hl', hL⟩
    · exact (hg.free _ hd (hn ▸ h1)).2.2.2.2
    · have hi : 0 < as.length := by omega
      have hi' : 0 < d.domain.length := hl ▸ hi
      obtain ⟨ts₁, h1⟩ : ∃ ts₁, Seq M R h e F as[0] ts₁ := by
        clear hfit
        cases as with
        | nil => simp at hi
        | cons a as => obtain ⟨t₁, _, -, h1, -⟩ := seqL_cons.mp hL; exact ⟨t₁, h1⟩
      obtain ⟨h2, h3, h4⟩ := (hg.hsorts _ hd (hn.trans hfh)).2 _ (List.getElem_mem hi')
      exact hg.base ((hg.fits (hfit 0 _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')) h1 h2 h3).trans' h4)
  | .poly hd hn _ _ _ hr, hs => by
    rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd hr (hg.free _ hd (hn ▸ h1)).2.2.2.1
    · exact absurd hr (hg.hsorts _ hd (hn.trans h1)).1
  | .sub h' hs', hs => (hg.hasSort h' hs).trans' ((SameKind.up hs' .refl).base hg.nk)
  | .mb hq _, hs => by
    obtain ⟨f, as, ht, h1, h2⟩ := hg.mbs _ hq
    rw [ht] at hs
    rcases hs.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    · exact absurd h' h1
    · exact absurd h' h2
  | .ax h' h'', hs => by
    obtain ⟨us, h1, -⟩ := (hg.keep h').1 _ hs
    exact hg.hasSort h'' h1
theorem SeqMod.fits (hg : SeqMod M R h e F) :
    Fits M t s → Seq M R h e F t ts → isKind s = false → s ≠ "Universal" → SameKind M R s
  | .sort hk _ h', hs, _, _ => by have := hg.hasSort h' hs; rwa [baseSort_sort hk] at this
  | .kind hk _ _ _, _, h1, _ => by simp [h1] at hk
  | .universal, _, _, h2 => (h2 rfl).elim
theorem SeqMod.inKind (hg : SeqMod M R h e F) : InKind M t s → Seq M R h e F t ts → SameKind M R (baseSort s)
  | .mk h' hs', hs => (hg.hasSort h' hs).trans' hs'
end

/-! ## From the atoms back to the term -/

/-- The sequence with atoms `ts`. -/
def seqOf (h : Name) (e : Term) : List Term → Term
  | [] => e
  | [t] => t
  | ts => .app h ts

theorem seq_seqOf {ts : List Term} (ha : ∀ x ∈ ts, Atom M R e F x) : Seq M R h e F (seqOf h e ts) ts := by
  have hL : ∀ ts : List Term, (∀ x ∈ ts, Atom M R e F x) → SeqL M R h e F ts ts := by
    intro ts
    induction ts with
    | nil => intro _; exact .nil
    | cons t ts ih =>
      intro h; exact seqL_cons.mpr ⟨[t], ts, rfl, .atom (h t (by simp)), ih fun x hx => h x (by simp [hx])⟩
  match ts, ha with
  | [], _ => exact .unit
  | [t], ha => exact .atom (ha t (by simp))
  | t :: u :: ts, ha => exact .app (by simp) (hL _ ha)

theorem seqOf_cong {ts us : List Term} (h' : List.Forall₂ (AxEq M) ts us) : AxEq M (seqOf h e ts) (seqOf h e us) := by
  match h' with
  | .nil => exact .refl
  | .cons h .nil => exact h
  | .cons h (.cons h1 h2) => exact axEq_app (.cons h (.cons h1 h2))

theorem AtEq.list {ts us : List Term} (h' : List.Forall₂ (AtEq M F) ts us) : List.Forall₂ (AxEq M) ts us :=
  h'.imp fun _ _ h => h.axEq

theorem HasSort.up {M : Module} (h : HasSort M t s) (h' : SubsortStar M s s') : HasSort M t s' := by
  induction h' with
  | refl => exact h
  | step h₁ _ ih => exact ih (.sub h h₁)

theorem baseSort_of {s : Name} (h : isKind s = false) : baseSort s = s := baseSort_sort h

theorem SeqMod.unitSort (hg : SeqMod M R h e F) : HasSort M e R := by
  obtain ⟨c, s, rfl, -, hs⟩ := hg.econst
  exact .up .const hs

theorem SeqMod.pairSort (hg : SeqMod M R h e F) (ha : HasSort M a R) (hb : HasSort M b R) :
    HasSort M (.app h [a, b]) R := by
  obtain ⟨d, hd, hn, -, -, hdom, hr⟩ := hg.hdecl
  have := HasSort.app (M := M) (as := [a, b]) hd hn (by simp [hdom]) ?_ (by rw [hr]; exact hg.sort.2)
  · rwa [hr] at this
  · intro i x s hx hs
    rw [hdom] at hs
    match i with
    | 0 => simp at hx hs; subst hx hs; exact .sort hg.sort.1 hg.sort.2 ha
    | 1 => simp at hx hs; subst hx hs; exact .sort hg.sort.1 hg.sort.2 hb
    | i + 2 => simp at hx

theorem SeqMod.axioms (hg : SeqMod M R h e F) : ∃ d ∈ M.ops, d.name = h ∧ Attr.assoc ∈ d.attrs ∧
    Attr.id e ∈ d.attrs ∧ ∀ x, HasSort M x R → InKind M x (d.domain.headD "") := by
  obtain ⟨d, hd, hn, ha, hi, hdom, -⟩ := hg.hdecl
  refine ⟨d, hd, hn, ha, hi, fun x hx => ?_⟩
  rw [hdom]
  exact .mk hx (by rw [List.headD_cons, baseSort_of hg.sort.1]; exact .refl)

/-- `h(t, ts)` is `h(t, h(ts))`. -/
theorem seqOf_cons (hg : SeqMod M R h e F) (ht : HasSort M t R) : ∀ {ts : List Term}, (∀ x ∈ ts, HasSort M x R) →
    AxEq M (.app h [t, seqOf h e ts]) (seqOf h e (t :: ts))
  | [], _ => by
    obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.axioms
    exact .rightId hd hn (.inl hi) (hk _ ht)
  | [u], _ => .refl
  | u :: u' :: us, hs => by
    obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.axioms
    have := AxEq.assoc (M := M) (f := h) (xs := [t]) (ys := u :: u' :: us) (zs := []) hd hn ha
      (fun x hx => hk x (by
        simp only [List.append_nil, List.singleton_append, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ht
        · exact hs x (by simpa using hx))) (by simp) (by simp)
    exact (by simpa using this : AxEq M (.app h [t, .app h (u :: u' :: us)]) (.app h (t :: u :: u' :: us)))

theorem SeqMod.seqSort (hg : SeqMod M R h e F) : ∀ {ts : List Term}, (∀ x ∈ ts, HasSort M x R) → HasSort M (seqOf h e ts) R
  | [], _ => hg.unitSort
  | t :: ts, hs => .ax (seqOf_cons hg (hs t (by simp)) fun x hx => hs x (by simp [hx])).symm
      (hg.pairSort (hs t (by simp)) (hg.seqSort fun x hx => hs x (by simp [hx])))

theorem axEq_two {f : Name} {a a' b b' : Term} (h₁ : AxEq M a a') (h₂ : AxEq M b b') :
    AxEq M (.app f [a, b]) (.app f [a', b']) := axEq_app (.cons h₁ (.cons h₂ .nil))

theorem SeqMod.assoc₂ (hg : SeqMod M R h e F) (ha : HasSort M a R) (hb : HasSort M b R) (hc : HasSort M c R) :
    AxEq M (.app h [.app h [a, b], c]) (.app h [a, .app h [b, c]]) := by
  obtain ⟨d, hd, hn, has, hi, hk⟩ := hg.axioms
  have hall : ∀ x ∈ [a, b, c], InKind M x (d.domain.headD "") := fun x hx => hk x (by
    simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have h1 := AxEq.assoc (M := M) (f := h) (xs := []) (ys := [a, b]) (zs := [c]) hd hn has (by simpa using hall)
    (by simp) (by simp)
  have h2 := AxEq.assoc (M := M) (f := h) (xs := [a]) (ys := [b, c]) (zs := []) hd hn has (by simpa using hall)
    (by simp) (by simp)
  exact .trans (by simpa using h1) (.symm (by simpa using h2))

/-- Grouping does not matter: concatenating two sequences. -/
theorem seqOf_append (hg : SeqMod M R h e F) {us : List Term} (hu : ∀ x ∈ us, HasSort M x R) :
    ∀ {ts : List Term}, (∀ x ∈ ts, HasSort M x R) →
    AxEq M (.app h [seqOf h e ts, seqOf h e us]) (seqOf h e (ts ++ us))
  | [], _ => by
    obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.axioms
    exact .leftId hd hn (.inl hi) (hk _ (hg.seqSort hu))
  | t :: ts, ht => by
    have ht₀ := ht t (by simp)
    have hts : ∀ x ∈ ts, HasSort M x R := fun x hx => ht x (by simp [hx])
    refine .trans (axEq_two (seqOf_cons hg ht₀ hts).symm .refl) ?_
    refine .trans (hg.assoc₂ ht₀ (hg.seqSort hts) (hg.seqSort hu)) ?_
    refine .trans (axEq_two .refl (seqOf_append hg hu hts)) ?_
    exact seqOf_cons hg ht₀ fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      exacts [hts x hx, hu x hx]

/-- A sequence is the concatenation of its atoms (atoms are well-sorted). -/
theorem Seq.axEq (hg : SeqMod M R h e F) : ∀ {t ts}, Seq M R h e F t ts → (∀ x ∈ ts, HasSort M x R) →
    AxEq M t (seqOf h e ts) := by
  have many : ∀ l : List Term, 2 ≤ l.length → (∀ x ∈ l, HasSort M x R) → seqOf h e l = .app h l := by
    intro l hl _
    match l, hl with
    | _ :: _ :: _, _ => rfl
  intro t ts hs
  refine Seq.rec (motive_1 := fun t ts _ => (∀ x ∈ ts, HasSort M x R) → AxEq M t (seqOf h e ts))
    (motive_2 := fun l ts _ => (∀ x ∈ ts, HasSort M x R) →
      (∀ x ∈ l, HasSort M x R) ∧ AxEq M (seqOf h e l) (seqOf h e ts)) ?_ ?_ ?_ ?_ ?_ hs
  · intro _; exact .refl
  · intro t _ _; exact .refl
  · intro l ts hl _ ih hs
    obtain ⟨h1, h2⟩ := ih hs
    rwa [many l hl h1] at h2
  · intro _; exact ⟨by simp, .refl⟩
  · intro t ts l us _ _ ih₁ ih₂ hs
    have h1 : ∀ x ∈ ts, HasSort M x R := fun x hx => hs x (by simp [hx])
    have h2 : ∀ x ∈ us, HasSort M x R := fun x hx => hs x (by simp [hx])
    have e1 := ih₁ h1
    obtain ⟨h3, e2⟩ := ih₂ h2
    have ht : HasSort M t R := .ax e1 (hg.seqSort h1)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      exacts [ht, h3 x hx]
    · exact .trans (seqOf_cons hg ht h3).symm (.trans (axEq_two e1 e2) (seqOf_append hg h2 h1))

end

end Maude
