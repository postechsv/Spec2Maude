import Spec2MaudeLean.RuleEm

/-!
# Operators that have axioms only at other sorts (step H7 of `PLAN.md`)

`_;_` is the state `S ; F`, and also the concatenation of record fields (associative, with an
identity). `SemiOp`: every declaration of `g` with axioms is at sorts of another kind than `R`.
`SemiOp.inv`: `g(as)` with arguments of the kind of `R` equals `g(bs)` only for equal arguments.
A term of this kind may be written with units of the sequence (`nil`), so `Sol t as` says that
`t` is `g(as)` with units around it.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- All sorts of `a` are in the kind of `R`. -/
def OnlyK (M : Module) (R : Name) (a : Term) : Prop := ∀ s, HasSort M a s → SameKind M R (baseSort s)

/-- The axioms of `g` are at sorts of other kinds than `R`. -/
structure SemiOp (M : Module) (R h g : Name) : Prop where
  ne : g ≠ h
  ax : ∀ d ∈ M.ops, d.name = g → Attr.assoc ∈ d.attrs ∨ Attr.comm ∈ d.attrs ∨
    (∃ e, Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs) → ¬ SameKind M R (baseSort (d.domain.headD ""))
  range : ∀ d ∈ M.ops, d.name = g → d.range ≠ "Universal" ∧
    (SameKind M R (baseSort d.range) ∨ ∃ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal" ∧ ¬ SameKind M R s)
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name ≠ g ∧ ∀ n, iterName d.name n ≠ g
  mbs : ∀ q ∈ M.mbs, q.AppOf (· ≠ g)

def UnitT (M : Module) (R h : Name) (e : Term) (F : Name → Prop) (t : Term) : Prop := Seq M R h e F t []

mutual
/-- `t` is `g(as)`, with units around it. -/
inductive Sol (M : Module) (R h : Name) (e : Term) (F : Name → Prop) (g : Name) : Term → List Term → Prop
  | app (hP : ∀ a ∈ as, OnlyK M R a) : Sol M R h e F g (.app g as) as
  | cat (hl : 2 ≤ l.length) (hL : SolL M R h e F g l as) : Sol M R h e F g (.app h l) as
inductive SolL (M : Module) (R h : Name) (e : Term) (F : Name → Prop) (g : Name) : List Term → List Term → Prop
  | here (ht : Sol M R h e F g t as) (hl : ∀ x ∈ l, UnitT M R h e F x) : SolL M R h e F g (t :: l) as
  | there (ht : UnitT M R h e F t) (hl : SolL M R h e F g l as) : SolL M R h e F g (t :: l) as
end

section
variable {M : Module} {R h g : Name} {e : Term} {F : Name → Prop}

theorem solL_append : ∀ {l₁ l₂ as}, SolL M R h e F g (l₁ ++ l₂) as ↔
    (SolL M R h e F g l₁ as ∧ ∀ x ∈ l₂, UnitT M R h e F x) ∨ ((∀ x ∈ l₁, UnitT M R h e F x) ∧ SolL M R h e F g l₂ as)
  | [], l₂, as => ⟨fun h => .inr ⟨by simp, h⟩, by rintro (⟨h, -⟩ | ⟨-, h⟩); cases h; exact h⟩
  | t :: l₁, l₂, as => by
    constructor
    · intro h
      cases h with
      | here ht hl => exact .inl ⟨.here ht fun x hx => hl x (by simp [hx]), fun x hx => hl x (by simp [hx])⟩
      | there ht hl =>
        rcases solL_append.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨.there ht h1, h2⟩
        · exact .inr ⟨List.forall_mem_cons.mpr ⟨ht, h1⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · cases h1 with
        | here ht hl => exact .here ht fun x hx => (List.mem_append.mp hx).elim (hl x) (h2 x)
        | there ht hl => exact .there ht (solL_append.mpr (.inl ⟨hl, h2⟩))
      · obtain ⟨h1, h3⟩ := List.forall_mem_cons.mp h1
        exact .there h1 (solL_append.mpr (.inr ⟨h3, h2⟩))

theorem solL_cons : SolL M R h e F g (t :: l) as ↔
    (Sol M R h e F g t as ∧ ∀ x ∈ l, UnitT M R h e F x) ∨ (UnitT M R h e F t ∧ SolL M R h e F g l as) :=
  ⟨fun h => by cases h with | here a b => exact .inl ⟨a, b⟩ | there a b => exact .inr ⟨a, b⟩,
    by rintro (⟨a, b⟩ | ⟨a, b⟩); exacts [.here a b, .there a b]⟩

theorem seqL_units : ∀ {l : List Term}, SeqL M R h e F l [] ↔ ∀ x ∈ l, UnitT M R h e F x
  | [] => ⟨by simp, fun _ => .nil⟩
  | t :: l => by
    rw [seqL_cons, List.forall_mem_cons, ← seqL_units]
    constructor
    · rintro ⟨a, b, h, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨[], [], rfl, h1, h2⟩

theorem unit_app (hg : SeqMod M R h e F) (hl : 2 ≤ l.length) : UnitT M R h e F (.app h l) ↔ ∀ x ∈ l, UnitT M R h e F x := by
  rw [← seqL_units]
  refine ⟨fun hs => ?_, fun hs => .app hl hs⟩
  rcases hs.app_inv hg with ⟨-, h⟩ | ⟨-, -, h⟩
  · cases h
  · exact h

theorem Sol.app_inv (hg : SeqMod M R h e F) (hs : Sol M R h e F g (.app f l) as) :
    (f = g ∧ as = l ∧ ∀ a ∈ l, OnlyK M R a) ∨ (f = h ∧ 2 ≤ l.length ∧ SolL M R h e F g l as) := by
  cases hs with
  | app hP => exact .inl ⟨rfl, rfl, hP⟩
  | cat hl hL => exact .inr ⟨rfl, hl, hL⟩

theorem sol_unit (hg : SeqMod M R h e F) (hs : Sol M R h e F g e as) : False := by
  obtain ⟨c, s, rfl, -, -⟩ := hg.econst; cases hs

def KeepS (M : Module) (R h : Name) (e : Term) (F : Name → Prop) (g : Name) (t u : Term) : Prop :=
  ∀ as, Sol M R h e F g t as → ∃ bs, Sol M R h e F g u bs ∧ List.Forall₂ (AxEq M) as bs

theorem ax_refl (as : List Term) : List.Forall₂ (AxEq M) as as := List.forall₂_same.mpr fun _ _ => .refl

theorem unit_ax (hg : SeqMod M R h e F) (hx : AxEq M t u) (ht : UnitT M R h e F t) : UnitT M R h e F u := by
  obtain ⟨us, h1, h2⟩ := (hg.keep hx).1 _ ht
  cases h2; exact h1

theorem onlyK_ax (hx : AxEq M t u) (ht : OnlyK M R t) : OnlyK M R u := fun s hs => ht s (.ax hx hs)

theorem keepS_same (h' : ∀ as, Sol M R h e F g t as → Sol M R h e F g u as) : KeepS M R h e F g t u :=
  fun as hs => ⟨as, h' as hs, ax_refl as⟩

theorem keepS_cong (hg : SeqMod M R h e F) (hx : AxEq M a b) (ih : KeepS M R h e F g a b) :
    KeepS M R h e F g (.app f (xs ++ a :: ys)) (.app f (xs ++ b :: ys)) := by
  intro as hs
  rcases hs.app_inv hg with ⟨rfl, rfl, hP⟩ | ⟨rfl, hl, hL⟩
  · refine ⟨_, .app fun c hc => ?_, forall₂_app (ax_refl _) (.cons hx (ax_refl _))⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hP c (by simp [hc])
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact onlyK_ax hx (hP a (by simp))
      · exact hP c (by simp [hc])
  · have hl' : 2 ≤ (xs ++ b :: ys).length := by simpa using hl
    rcases solL_append.mp hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨h2, h3⟩ := List.forall_mem_cons.mp h2
      exact ⟨as, .cat hl' (solL_append.mpr (.inl ⟨h1, List.forall_mem_cons.mpr ⟨unit_ax hg hx h2, h3⟩⟩)), ax_refl as⟩
    · rcases solL_cons.mp h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · obtain ⟨bs, h4, h5⟩ := ih _ h2
        exact ⟨bs, .cat hl' (solL_append.mpr (.inr ⟨h1, .here h4 h3⟩)), h5⟩
      · exact ⟨as, .cat hl' (solL_append.mpr (.inr ⟨h1, .there (unit_ax hg hx h2) h3⟩)), ax_refl as⟩

theorem OnlyK.not_in (h : OnlyK M R a) (hn : ¬ SameKind M R (baseSort s)) : ¬ InKind M a s := by
  rintro ⟨h1, h2⟩; exact hn ((h _ h1).trans' h2)

mutual
theorem SemiOp.keep (hs : SemiOp M R h g) (hg : SeqMod M R h e F) : AxEq M t u → KeepS M R h e F g t u ∧ KeepS M R h e F g u t
  | .refl => ⟨keepS_same fun _ h => h, keepS_same fun _ h => h⟩
  | .symm h' => (hs.keep hg h').symm
  | .trans h₁ h₂ => by
    have i₁ := hs.keep hg h₁
    have i₂ := hs.keep hg h₂
    have comp : ∀ {a b c}, KeepS M R h e F g a b → KeepS M R h e F g b c → KeepS M R h e F g a c := by
      intro a b c h h' as ha
      obtain ⟨bs, h1, h2⟩ := h as ha
      obtain ⟨cs, h3, h4⟩ := h' bs h1
      exact ⟨cs, h3, forall₂_trans h2 h4⟩
    exact ⟨comp i₁.1 i₂.1, comp i₂.2 i₁.2⟩
  | .cong h' => ⟨keepS_cong hg h' (hs.keep hg h').1, keepS_cong hg h'.symm (hs.keep hg h').2⟩
  | .assoc (d := d) (f := f) (xs := xs) (ys := ys) (zs := zs) hd hn ha hk hy hxz => by
    have hne : 0 < xs.length + zs.length := by
      have := List.length_pos_iff.mpr hxz; simpa using this
    have hno : ∀ l : List Term, f = g → (∀ a ∈ l, OnlyK M R a) → (∃ a ∈ l, a ∈ xs ++ ys ++ zs) → False := by
      rintro l hf hP ⟨a, h1, h2⟩
      exact (hP a h1).not_in (hs.ax d hd (hn.trans hf) (.inl ha)) (hk a h2)
    constructor <;> refine keepS_same fun as hS => ?_
    · rcases hS.app_inv hg with ⟨h1, -, hP⟩ | ⟨rfl, hl, hL⟩
      · refine (hno _ h1 hP ?_).elim
        obtain ⟨a, h2⟩ := List.exists_mem_of_ne_nil _ hxz
        rcases List.mem_append.mp h2 with h2 | h2 <;> exact ⟨a, by simp [h2], by simp [h2]⟩
      refine .cat (by simp; omega) ?_
      rw [List.append_assoc]
      rcases solL_append.mp hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨h2, h3⟩ := List.forall_mem_cons.mp h2
        refine solL_append.mpr (.inl ⟨h1, fun x hx => ?_⟩)
        rcases List.mem_append.mp hx with hx | hx
        exacts [(unit_app hg hy).mp h2 x hx, h3 x hx]
      · refine solL_append.mpr (.inr ⟨h1, solL_append.mpr ?_⟩)
        rcases solL_cons.mp h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rcases h2.app_inv hg with ⟨h4, -⟩ | ⟨-, -, h4⟩
          · exact absurd h4.symm hs.ne
          · exact .inl ⟨h4, h3⟩
        · exact .inr ⟨(unit_app hg hy).mp h2, h3⟩
    · rcases hS.app_inv hg with ⟨h1, -, hP⟩ | ⟨rfl, hl, hL⟩
      · refine (hno _ h1 hP ?_).elim
        obtain ⟨a, h2⟩ := List.exists_mem_of_length_pos (l := ys) (by omega)
        exact ⟨a, by simp [h2], by simp [h2]⟩
      refine .cat (by simp; omega) ?_
      rw [List.append_assoc] at hL
      rcases solL_append.mp hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine solL_append.mpr (.inl ⟨h1, List.forall_mem_cons.mpr ⟨(unit_app hg hy).mpr fun x hx => h2 x (by simp [hx]), fun x hx => h2 x (by simp [hx])⟩⟩)
      · refine solL_append.mpr (.inr ⟨h1, solL_cons.mpr ?_⟩)
        rcases solL_append.mp h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact .inl ⟨.cat hy h2, h3⟩
        · exact .inr ⟨(unit_app hg hy).mpr h2, h3⟩
  | .comm (d := d) (f := f) (a := x) (b := y) hd hn ha hk₁ hk₂ => by
    have key : ∀ x y as, InKind M x (d.domain.headD "") → ¬ Sol M R h e F g (.app f [x, y]) as := by
      intro x y as hk hS
      rcases hS.app_inv hg with ⟨h1, -, hP⟩ | ⟨h1, -⟩
      · exact (hP x (by simp)).not_in (hs.ax d hd (hn.trans h1) (.inr (.inl ha))) hk
      · exact hg.hcomm _ hd (hn.trans h1) ha
    exact ⟨fun as hS => (key _ _ _ hk₁ hS).elim, fun as hS => (key _ _ _ hk₂ hS).elim⟩
  | .leftId (d := d) (f := f) (e := e') (a := x) hd hn he hk => by
    have hcase := hg.idOp _ hd e' (by tauto)
    constructor <;> refine keepS_same fun as hS => ?_
    · rcases hS.app_inv hg with ⟨h1, -, hP⟩ | ⟨rfl, -, hL⟩
      · exact ((hP x (by simp)).not_in (hs.ax d hd (hn.trans h1) (.inr (.inr ⟨e', by tauto⟩))) hk).elim
      obtain ⟨-, rfl⟩ := hcase (.inl hn)
      rcases solL_cons.mp hL with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact (sol_unit hg h1).elim
      · rcases solL_cons.mp h2 with ⟨h2, -⟩ | ⟨-, h2⟩
        exacts [h2, by cases h2]
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hs.inKind hg hk hS))
      obtain rfl := hn.symm.trans h1
      exact .cat (by simp) (.there .unit (.here hS (by simp)))
  | .rightId (d := d) (f := f) (e := e') (a := x) hd hn he hk => by
    have hcase := hg.idOp _ hd e' (by tauto)
    constructor <;> refine keepS_same fun as hS => ?_
    · rcases hS.app_inv hg with ⟨h1, -, hP⟩ | ⟨rfl, -, hL⟩
      · exact ((hP x (by simp)).not_in (hs.ax d hd (hn.trans h1) (.inr (.inr ⟨e', by tauto⟩))) hk).elim
      obtain ⟨-, rfl⟩ := hcase (.inl hn)
      rcases solL_cons.mp hL with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · rcases solL_cons.mp h2 with ⟨h2, -⟩ | ⟨-, h2⟩
        exacts [(sol_unit hg h2).elim, by cases h2]
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hs.inKind hg hk hS))
      obtain rfl := hn.symm.trans h1
      exact .cat (by simp) (.here hS (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact Seq.unit))
  | .iter1 (d := d) hd hn ha _ => by
    obtain ⟨-, h2, h3⟩ := hg.iter _ hd ha
    obtain ⟨h4, h5⟩ := hs.iter _ hd ha
    subst hn
    constructor <;> intro as hS <;> rcases hS.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    exacts [(h5 1 h').elim, ((h3 1).2 h').elim, (h4 h').elim, (h2 h').elim]
  | .iterSucc (n := n) hd hn ha _ => by
    obtain ⟨-, h2, h3⟩ := hg.iter _ hd ha
    obtain ⟨h4, h5⟩ := hs.iter _ hd ha
    subst hn
    constructor <;> intro as hS <;> rcases hS.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    exacts [(h5 _ h').elim, ((h3 _).2 h').elim, (h4 h').elim, (h2 h').elim]
theorem SemiOp.hasSort (hs : SemiOp M R h g) (hg : SeqMod M R h e F) : HasSort M t s → Sol M R h e F g t as → SameKind M R (baseSort s)
  | .const, hS => by cases hS
  | .app (d := d) (as := l) hd hn hl hfit _, hS => by
    rcases hS.app_inv hg with ⟨h1, -, hP⟩ | ⟨hfh, hl', hL⟩
    · rcases (hs.range d hd (hn.trans h1)).2 with h2 | ⟨s, h2, h3, h4, h5⟩
      · exact h2
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
        have hi' : i < l.length := hl ▸ hi
        exact (h5 (by have := hP _ (List.getElem_mem hi') _ ((hfit i _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi)).inv h3 h4); rwa [baseSort_sort h3] at this)).elim
    · have hi : 0 < l.length := by omega
      have hi' : 0 < d.domain.length := hl ▸ hi
      obtain ⟨h2, h3, h4⟩ := (hg.hsorts _ hd (hn.trans hfh)).2 _ (List.getElem_mem hi')
      have : UnitT M R h e F l[0] ∨ ∃ as, Sol M R h e F g l[0] as := by
        clear hfit
        cases l with
        | nil => simp at hi
        | cons a l => rcases solL_cons.mp hL with ⟨h, -⟩ | ⟨h, -⟩; exacts [.inr ⟨_, h⟩, .inl h]
      rcases this with h5 | ⟨bs, h5⟩
      · exact hg.base ((hg.fits (hfit 0 _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')) h5 h2 h3).trans' h4)
      · exact hg.base ((hs.fits hg (hfit 0 _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')) h5 h2 h3).trans' h4)
  | .poly hd hn _ _ _ hr, hS => by
    rcases hS.app_inv hg with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd hr (hs.range _ hd (hn.trans h1)).1
    · exact absurd hr (hg.hsorts _ hd (hn.trans h1)).1
  | .sub h' hs', hS => (hs.hasSort hg h' hS).trans' ((SameKind.up hs' .refl).base hg.nk)
  | .mb hq _, hS => by
    obtain ⟨f, l, ht, h1⟩ := hs.mbs _ hq
    obtain ⟨f', l', ht', -, h2⟩ := hg.mbs _ hq
    rw [ht] at ht'; cases ht'
    rw [ht] at hS
    rcases hS.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    · exact absurd h' h1
    · exact absurd h' h2
  | .ax h' h'', hS => by
    obtain ⟨bs, h1, -⟩ := (hs.keep hg h').1 _ hS
    exact hs.hasSort hg h'' h1
theorem SemiOp.fits (hs : SemiOp M R h g) (hg : SeqMod M R h e F) :
    Fits M t s → Sol M R h e F g t as → isKind s = false → s ≠ "Universal" → SameKind M R s
  | .sort hk _ h', hS, _, _ => by have := hs.hasSort hg h' hS; rwa [baseSort_sort hk] at this
  | .kind hk _ _ _, _, h1, _ => by simp [h1] at hk
  | .universal, _, _, h2 => (h2 rfl).elim
theorem SemiOp.inKind (hs : SemiOp M R h g) (hg : SeqMod M R h e F) : InKind M t s → Sol M R h e F g t as → SameKind M R (baseSort s)
  | .mk h' hs', hS => (hs.hasSort hg h' hS).trans' hs'
end

/-- `g(as)` is in the kind of `R` only. -/
theorem SemiOp.onlyK (hs : SemiOp M R h g) (hg : SeqMod M R h e F) (hP : ∀ a ∈ as, OnlyK M R a) : OnlyK M R (.app g as) :=
  fun _ h' => hs.hasSort hg h' (.app (e := e) (F := F) (h := h) hP)

theorem Seq.onlyK (hg : SeqMod M R h e F) (hs : Seq M R h e F t ts) : OnlyK M R t := fun _ h' => hg.hasSort h' hs

/-- **Equal terms `g(as)` have equal arguments**, if the arguments are in the kind of `R`. -/
theorem SemiOp.inv (hs : SemiOp M R h g) (hg : SeqMod M R h e F) (hP : ∀ a ∈ bs, OnlyK M R a) (hf : f ≠ h)
    (hx : AxEq M (.app f as) (.app g bs)) : f = g ∧ List.Forall₂ (AxEq M) as bs := by
  obtain ⟨cs, h1, h2⟩ := (hs.keep hg hx).2 _ (.app (e := e) (F := F) (h := h) hP)
  rcases h1.app_inv hg with ⟨rfl, rfl, -⟩ | ⟨h1, -⟩
  · exact ⟨rfl, List.forall₂_iff_get.mpr ⟨h2.length_eq.symm, fun i a b => ((List.forall₂_iff_get.mp h2).2 i b a).symm⟩⟩
  · exact absurd h1 hf

end

end Maude
