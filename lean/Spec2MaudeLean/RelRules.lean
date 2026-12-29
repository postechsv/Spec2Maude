import Spec2MaudeLean.Exec

/-!
# A relation is correct if its rules are (step 13 of `PLAN.md`)

The translator turns a relation `x` into an operator `g : S -> x-Request [frozen]`, one rule
`g(p) => r if C` per IL rule. The sort `x-Request` lies in the kind of terminal sequences, so
`g(a)` equals `__(nil, g(a))` modulo the axioms, and rewriting modulo axioms may happen at such
padded positions. This file shows that padding is harmless:

* `Pad`: the terms that are `g(a)` up to added `nil`s. `ReqOp.axEq`: closed under the axioms.
* `ReqOp.rjOne`: a rule step from `g(a)` is the application of one rule for `g` to `g(a)`.
* `ReqOp.results`: the results of `g(a)` are the results of the right-hand sides of the rules
  that apply to it.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- `g` is a request operator with result sort `R`: a unary operator without axioms, equations
or built-in behaviour. `h` (with identity `e`) is the concatenation of its kind. All fields
are decidable tests on the module. -/
structure ReqOp (M : Module) (g R h : Name) (e : Term) : Prop where
  range : ∀ d ∈ M.ops, d.name = g → d.range = R
  poly : R ≠ "Universal"
  base : baseSort R = R
  nk : NoKindSub M
  gax : ∀ d ∈ M.ops, d.name = g → Attr.assoc ∉ d.attrs ∧ Attr.comm ∉ d.attrs ∧ ¬ IsSpecial d ∧
    ∀ e, Attr.id e ∉ d.attrs ∧ Attr.leftId e ∉ d.attrs ∧ Attr.rightId e ∉ d.attrs
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name ≠ g ∧ d.name ≠ h ∧
    ∀ n, iterName d.name n ≠ g ∧ iterName d.name n ≠ h
  gh : g ≠ h
  no_eq : ∀ q ∈ M.eqs, topOp q.lhs ≠ some g ∧ topOp q.lhs ≠ some h
  hspecial : ∀ d ∈ M.ops, d.name = h → ¬ IsSpecial d
  /-- The identity `e` is a constant of the kind, not defined by equations or rules. -/
  econst : ∃ c s, e = .const c s ∧ SameKind M R s ∧ (∀ q ∈ M.eqs, topOp q.lhs ≠ some c) ∧
    (∀ r ∈ M.rls, topOp r.lhs ≠ some c) ∧ ∀ d ∈ M.ops, d.name = c → ¬ IsSpecial d
  /-- `h` is the only operator with an identity in this kind, and `e` its only identity. -/
  idOp : ∀ d ∈ M.ops, ∀ e', Attr.id e' ∈ d.attrs ∨ Attr.leftId e' ∈ d.attrs ∨ Attr.rightId e' ∈ d.attrs →
    (d.name = h ∨ SameKind M R (baseSort (d.domain.headD ""))) → d.name = h ∧ e' = e
  hsorts : ∀ d ∈ M.ops, d.name = h → d.range ≠ "Universal" ∧
    ∀ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal" ∧ SameKind M s d.range
  hdecl : ∃ d ∈ M.ops, d.name = h ∧ Attr.assoc ∈ d.attrs ∧ Attr.id e ∈ d.attrs ∧
    SameKind M R (baseSort (d.domain.headD ""))
  hrl : ∀ r ∈ M.rls, topOp r.lhs ≠ some h
  mbs : ∀ q ∈ M.mbs, q.AppOf fun f => f ≠ g ∧ f ≠ h

theorem SameKind.symm' {M : Module} (h : SameKind M a b) : SameKind M b a := by
  induction h with
  | refl => exact .refl
  | up h _ ih => exact ih.trans' (.down h .refl)
  | down h _ ih => exact ih.trans' (.up h .refl)

/-- Only identities, combined by `h`. -/
inductive Nil (h : Name) (e : Term) : Term → Prop
  | unit : Nil h e e
  | app (hl : 2 ≤ l.length) (ha : ∀ x ∈ l, Nil h e x) : Nil h e (.app h l)

/-- `g(a)` with added identities. -/
inductive Pad (g h : Name) (e : Term) : Term → Term → Prop
  | here : Pad g h e (.app g [a]) a
  | pad (hc : Pad g h e c a) (hu : ∀ x ∈ xs ++ ys, Nil h e x) (hn : xs ++ ys ≠ []) :
      Pad g h e (.app h (xs ++ c :: ys)) a

/-- Two ways to split a list at an element. -/
theorem split_two {α : Type} {xs ys xs' ys' : List α} {x c : α} (h : xs ++ x :: ys = xs' ++ c :: ys') :
    (xs' = xs ∧ c = x ∧ ys' = ys) ∨ (∃ m, xs = xs' ++ c :: m ∧ ys' = m ++ x :: ys) ∨
      (∃ m, xs' = xs ++ x :: m ∧ ys = m ++ c :: ys') := by
  rcases List.append_eq_append_iff.mp h with ⟨m, rfl, h2⟩ | ⟨m, rfl, h2⟩
  · rcases m with _ | ⟨y, m⟩
    · simp at h2; obtain ⟨rfl, rfl⟩ := h2; left; simp
    · simp at h2; obtain ⟨rfl, rfl⟩ := h2; exact .inr (.inr ⟨m, rfl, rfl⟩)
  · rcases m with _ | ⟨y, m⟩
    · simp at h2; obtain ⟨rfl, rfl⟩ := h2; left; simp
    · simp at h2; obtain ⟨rfl, rfl⟩ := h2; exact .inr (.inl ⟨m, rfl, rfl⟩)

section
variable {M : Module} {g R h : Name} {e : Term}

theorem Nil.app_inv (hg : ReqOp M g R h e) (hn : Nil h e (.app f l)) :
    f = h ∧ 2 ≤ l.length ∧ ∀ x ∈ l, Nil h e x := by
  obtain ⟨c, s, he, -⟩ := hg.econst
  subst he
  generalize ht : Term.app f l = t at hn
  cases hn with
  | unit => cases ht
  | app hl ha => cases ht; exact ⟨rfl, hl, ha⟩

theorem Pad.app_inv (hp : Pad g h e (.app f l) a) :
    (f = g ∧ l = [a]) ∨ (f = h ∧ ∃ xs c ys, l = xs ++ c :: ys ∧ Pad g h e c a ∧
      (∀ x ∈ xs ++ ys, Nil h e x) ∧ xs ++ ys ≠ []) := by
  generalize ht : Term.app f l = t at hp
  cases hp with
  | here => cases ht; exact .inl ⟨rfl, rfl⟩
  | pad hc hu hn => cases ht; exact .inr ⟨rfl, _, _, _, rfl, hc, hu, hn⟩

theorem Pad.not_const : ¬ Pad g h e (.const c s) a := by
  intro hp; cases hp

theorem Pad.not_nil (hg : ReqOp M g R h e) (hp : Pad g h e t a) : ¬ Nil h e t := by
  induction hp with
  | here => intro hn; exact hg.gh (hn.app_inv hg).1
  | pad _ _ _ ih => intro hn; exact ih ((hn.app_inv hg).2.2 _ (by simp))

/-- What the axioms preserve. -/
def PadKeep (M : Module) (g h : Name) (e : Term) (t u : Term) : Prop :=
  (Nil h e t → Nil h e u) ∧ ∀ a, Pad g h e t a → ∃ a', Pad g h e u a' ∧ AxEq M a a'

theorem pad_cong (hg : ReqOp M g R h e) (hx : AxEq M x y) (ih : PadKeep M g h e x y) :
    PadKeep M g h e (.app f (xs ++ x :: ys)) (.app f (xs ++ y :: ys)) := by
  constructor
  · intro hn
    obtain ⟨rfl, hl, ha⟩ := hn.app_inv hg
    refine .app (by simpa using hl) fun z hz => ?_
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | hz
    · exact ha z (by simp [hz])
    · exact ih.1 (ha x (by simp))
    · exact ha z (by simp [hz])
  · intro a hp
    rcases hp.app_inv with ⟨rfl, hl⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, hn⟩
    · have : xs = [] ∧ ys = [] := by
        have := congrArg List.length hl; simp at this
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      obtain ⟨rfl, rfl⟩ := this
      simp at hl; subst hl
      exact ⟨y, .here, hx⟩
    · rcases split_two hl with ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
      · obtain ⟨a', hp', hax⟩ := ih.2 a hc
        exact ⟨a', .pad hp' hu hn, hax⟩
      · refine ⟨a, ?_, .refl⟩
        have : xs' ++ c :: m ++ y :: ys = xs' ++ c :: (m ++ y :: ys) := by simp
        rw [this]
        refine .pad hc (fun z hz => ?_) (by simp)
        simp only [List.mem_append, List.mem_cons] at hz hu
        rcases hz with hz | hz | rfl | hz
        · exact hu z (by simp [hz])
        · exact hu z (by simp [hz])
        · exact ih.1 (hu x (by simp))
        · exact hu z (by simp [hz])
      · refine ⟨a, ?_, .refl⟩
        have : xs ++ y :: (m ++ c :: ys') = (xs ++ y :: m) ++ c :: ys' := by simp
        rw [this]
        refine .pad hc (fun z hz => ?_) (by simp)
        simp only [List.mem_append, List.mem_cons] at hz hu
        rcases hz with (hz | rfl | hz) | hz
        · exact hu z (by simp [hz])
        · exact ih.1 (hu x (by simp))
        · exact hu z (by simp [hz])
        · exact hu z (by simp [hz])

mutual
theorem ReqOp.axEq (hg : ReqOp M g R h e) : AxEq M t u → PadKeep M g h e t u ∧ PadKeep M g h e u t
  | .refl => ⟨⟨id, fun a h => ⟨a, h, .refl⟩⟩, ⟨id, fun a h => ⟨a, h, .refl⟩⟩⟩
  | .symm h' => (hg.axEq h').symm
  | .trans h₁ h₂ => by
    have i₁ := hg.axEq h₁
    have i₂ := hg.axEq h₂
    refine ⟨⟨fun h => i₂.1.1 (i₁.1.1 h), fun a h => ?_⟩, ⟨fun h => i₁.2.1 (i₂.2.1 h), fun a h => ?_⟩⟩
    · obtain ⟨b, hb, e₁⟩ := i₁.1.2 a h
      obtain ⟨c, hc, e₂⟩ := i₂.1.2 b hb
      exact ⟨c, hc, e₁.trans e₂⟩
    · obtain ⟨b, hb, e₁⟩ := i₂.2.2 a h
      obtain ⟨c, hc, e₂⟩ := i₁.2.2 b hb
      exact ⟨c, hc, e₁.trans e₂⟩
  | .cong h' => ⟨pad_cong hg h' (hg.axEq h').1, pad_cong hg h'.symm (hg.axEq h').2⟩
  | .assoc (d := d) (f := f) (xs := xs) (ys := ys) (zs := zs) hd hn ha _ hy hxz => by
    have hfg : f ≠ g := fun h => (hg.gax _ hd (hn.trans h)).1 ha
    constructor
    · constructor
      · intro hN
        obtain ⟨rfl, hl, hA⟩ := hN.app_inv hg
        obtain ⟨-, -, hB⟩ := (hA (.app f ys) (by simp)).app_inv hg
        refine .app (by simp; omega) fun z hz => ?_
        simp only [List.mem_append] at hz
        rcases hz with (hz | hz) | hz
        · exact hA z (by simp [hz])
        · exact hB z hz
        · exact hA z (by simp [hz])
      · intro a hp
        rcases hp.app_inv with ⟨h', -⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, hne⟩
        · exact absurd h' hfg
        refine ⟨a, ?_, .refl⟩
        rcases split_two hl with ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
        · rcases hc.app_inv with ⟨h', -⟩ | ⟨-, ps, c, qs, rfl, hc, hu', hne'⟩
          · exact absurd h' hfg
          have : xs' ++ (ps ++ c :: qs) ++ ys' = (xs' ++ ps) ++ c :: (qs ++ ys') := by simp
          rw [this]
          refine .pad hc (fun z hz => ?_) (by simp at hne ⊢; tauto)
          simp only [List.mem_append] at hz hu hu'
          rcases hz with (hz | hz) | (hz | hz)
          · exact hu z (by simp [hz])
          · exact hu' z (by simp [hz])
          · exact hu' z (by simp [hz])
          · exact hu z (by simp [hz])
        · obtain ⟨-, -, hB⟩ := (hu (.app f ys) (by simp)).app_inv hg
          have : xs' ++ c :: m ++ ys ++ zs = xs' ++ c :: (m ++ ys ++ zs) := by simp
          rw [this]
          refine .pad hc (fun z hz => ?_) (by simp; intro _ _ h; simp [h] at hy)
          simp only [List.mem_append] at hz
          rcases hz with hz | (hz | hz) | hz
          · exact hu z (by simp [hz])
          · exact hu z (by simp [hz])
          · exact hB z hz
          · exact hu z (by simp [hz])
        · obtain ⟨-, -, hB⟩ := (hu (.app f ys) (by simp)).app_inv hg
          have : xs ++ ys ++ (m ++ c :: ys') = (xs ++ ys ++ m) ++ c :: ys' := by simp
          rw [this]
          refine .pad hc (fun z hz => ?_) (by simp; intro _ h; simp [h] at hy)
          simp only [List.mem_append] at hz
          rcases hz with ((hz | hz) | hz) | hz
          · exact hu z (by simp [hz])
          · exact hB z hz
          · exact hu z (by simp [hz])
          · exact hu z (by simp [hz])
    · constructor
      · intro hN
        obtain ⟨rfl, hl, hA⟩ := hN.app_inv hg
        refine .app (by have := List.length_pos_iff.mpr hxz; simp at this ⊢; omega) fun z hz => ?_
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact hA z (by simp [hz])
        · exact .app hy fun z hz => hA z (by simp [hz])
        · exact hA z (by simp [hz])
      · intro a hp
        rcases hp.app_inv with ⟨h', -⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, hne⟩
        · exact absurd h' hfg
        refine ⟨a, ?_, .refl⟩
        have hmem : c ∈ xs ++ ys ++ zs := by rw [hl]; simp
        -- position of `c`
        have h3 : (∃ m, xs = xs' ++ c :: m ∧ ys' = m ++ ys ++ zs) ∨
            (∃ p q, ys = p ++ c :: q ∧ xs' = xs ++ p ∧ ys' = q ++ zs) ∨
            (∃ m, zs = m ++ c :: ys' ∧ xs' = xs ++ ys ++ m) := by
          rw [List.append_assoc] at hl
          rcases List.append_eq_append_iff.mp hl with ⟨m, rfl, h2⟩ | ⟨m, rfl, h2⟩
          · rcases List.append_eq_append_iff.mp h2 with ⟨m', rfl, h4⟩ | ⟨m', rfl, h4⟩
            · exact .inr (.inr ⟨m', h4, by simp⟩)
            · rcases m' with _ | ⟨y, m'⟩
              · simp at h4; exact .inr (.inr ⟨[], by simp [h4], by simp⟩)
              · simp at h4; obtain ⟨rfl, rfl⟩ := h4; exact .inr (.inl ⟨m, m', rfl, rfl, rfl⟩)
          · rcases m with _ | ⟨y, m⟩
            · simp at h2
              rcases ys with _ | ⟨y, ys⟩
              · simp at hy
              · simp at h2; obtain ⟨rfl, rfl⟩ := h2; exact .inr (.inl ⟨[], ys, rfl, by simp, rfl⟩)
            · simp at h2; obtain ⟨rfl, rfl⟩ := h2; exact .inl ⟨m, rfl, by simp⟩
        rcases h3 with ⟨m, rfl, rfl⟩ | ⟨p, q, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
        · have : xs' ++ c :: m ++ .app f ys :: zs = xs' ++ c :: (m ++ .app f ys :: zs) := by simp
          rw [this]
          refine .pad hc (fun z hz => ?_) (by simp)
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with hz | hz | rfl | hz
          · exact hu z (by simp [hz])
          · exact hu z (by simp [hz])
          · exact .app hy fun z hz => hu z (by simp [hz])
          · exact hu z (by simp [hz])
        · refine .pad (.pad hc (fun z hz => hu z ?_) ?_) (fun z hz => hu z ?_) hxz
          · simp only [List.mem_append] at hz ⊢; tauto
          · intro h0; simp at h0; obtain ⟨rfl, rfl⟩ := h0; simp at hy
          · simp only [List.mem_append] at hz ⊢; tauto
        · have : xs ++ .app f ys :: (m ++ c :: ys') = (xs ++ .app f ys :: m) ++ c :: ys' := by simp
          rw [this]
          refine .pad hc (fun z hz => ?_) (by simp)
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with (hz | rfl | hz) | hz
          · exact hu z (by simp [hz])
          · exact .app hy fun z hz => hu z (by simp [hz])
          · exact hu z (by simp [hz])
          · exact hu z (by simp [hz])
  | .comm (d := d) (f := f) (a := x) (b := y) hd hn ha _ _ => by
    have hfg : f ≠ g := fun h => (hg.gax _ hd (hn.trans h)).2.1 ha
    have key : ∀ x y : Term, PadKeep M g h e (.app f [x, y]) (.app f [y, x]) := by
      intro x y
      constructor
      · intro hN
        obtain ⟨rfl, hl, hA⟩ := hN.app_inv hg
        exact .app (by simp) fun z hz => hA z (by simp at hz ⊢; tauto)
      · intro a hp
        rcases hp.app_inv with ⟨h', -⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, hne⟩
        · exact absurd h' hfg
        refine ⟨a, ?_, .refl⟩
        rcases xs' with _ | ⟨x', _ | ⟨x'', xs'⟩⟩
        · simp at hl; obtain ⟨rfl, rfl⟩ := hl
          exact .pad (xs := [y]) (ys := []) hc (fun z hz => hu z (by simpa using hz)) (by simp)
        · simp at hl; obtain ⟨rfl, rfl, rfl⟩ := hl
          exact .pad (xs := []) (ys := [x]) hc (fun z hz => hu z (by simpa using hz)) (by simp)
        · have := congrArg List.length hl; simp at this
    exact ⟨key x y, key y x⟩
  | .leftId (d := d) (f := f) (e := e') (a := x) hd hn he hk => by
    have hfg : f ≠ g := fun h => by
      have := (hg.gax _ hd (hn.trans h)).2.2.2 e'; tauto
    have hcase := hg.idOp _ hd e' (by tauto)
    obtain ⟨c₀, s₀, he₀, hs₀, -⟩ := hg.econst
    refine ⟨⟨fun hN => ?_, fun a hp => ?_⟩, ⟨fun hN => ?_, fun a hp => ?_⟩⟩
    · exact (hN.app_inv hg).2.2 _ (by simp)
    · rcases hp.app_inv with ⟨h', -⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, hne⟩
      · exact absurd h' hfg
      obtain ⟨-, rfl⟩ := hcase (.inl hn)
      rcases xs' with _ | ⟨x', _ | ⟨x'', xs'⟩⟩
      · simp at hl; obtain ⟨rfl, rfl⟩ := hl; rw [he₀] at hc; exact absurd hc Pad.not_const
      · simp at hl; obtain ⟨rfl, rfl, rfl⟩ := hl; exact ⟨a, hc, .refl⟩
      · have := congrArg List.length hl; simp at this
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hg.inKind hk (.inl hN)))
      obtain rfl := hn.symm.trans h1
      exact .app (by simp) fun z hz => by
        simp at hz; rcases hz with rfl | rfl
        · exact .unit
        · exact hN
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hg.inKind hk (.inr ⟨a, hp⟩)))
      obtain rfl := hn.symm.trans h1
      exact ⟨a, .pad (xs := [e']) (ys := []) hp (fun z hz => by simp at hz; subst hz; exact .unit) (by simp), .refl⟩
  | .rightId (d := d) (f := f) (e := e') (a := x) hd hn he hk => by
    have hfg : f ≠ g := fun h => by
      have := (hg.gax _ hd (hn.trans h)).2.2.2 e'; tauto
    have hcase := hg.idOp _ hd e' (by tauto)
    obtain ⟨c₀, s₀, he₀, hs₀, -⟩ := hg.econst
    refine ⟨⟨fun hN => ?_, fun a hp => ?_⟩, ⟨fun hN => ?_, fun a hp => ?_⟩⟩
    · exact (hN.app_inv hg).2.2 _ (by simp)
    · rcases hp.app_inv with ⟨h', -⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, hne⟩
      · exact absurd h' hfg
      obtain ⟨-, rfl⟩ := hcase (.inl hn)
      rcases xs' with _ | ⟨x', _ | ⟨x'', xs'⟩⟩
      · simp at hl; obtain ⟨rfl, rfl⟩ := hl; exact ⟨a, hc, .refl⟩
      · simp at hl; obtain ⟨rfl, rfl, rfl⟩ := hl; rw [he₀] at hc; exact absurd hc Pad.not_const
      · have := congrArg List.length hl; simp at this
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hg.inKind hk (.inl hN)))
      obtain rfl := hn.symm.trans h1
      exact .app (by simp) fun z hz => by
        simp at hz; rcases hz with rfl | rfl
        · exact hN
        · exact .unit
    · obtain ⟨h1, rfl⟩ := hcase (.inr (hg.inKind hk (.inr ⟨a, hp⟩)))
      obtain rfl := hn.symm.trans h1
      exact ⟨a, .pad (xs := []) (ys := [e']) hp (fun z hz => by simp at hz; subst hz; exact .unit) (by simp), .refl⟩
  | .iter1 hd hn ha _ => by
    obtain ⟨h1, h2, h3⟩ := hg.iter _ hd ha
    subst hn
    refine ⟨⟨fun hN => ?_, fun a hp => ?_⟩, ⟨fun hN => ?_, fun a hp => ?_⟩⟩
    · exact absurd (hN.app_inv hg).1 (h3 1).2
    · rcases hp.app_inv with ⟨h', -⟩ | ⟨h', -⟩
      · exact absurd h' (h3 1).1
      · exact absurd h' (h3 1).2
    · exact absurd (hN.app_inv hg).1 h2
    · rcases hp.app_inv with ⟨h', -⟩ | ⟨h', -⟩
      · exact absurd h' h1
      · exact absurd h' h2
  | .iterSucc (n := n) hd hn ha _ => by
    obtain ⟨h1, h2, h3⟩ := hg.iter _ hd ha
    subst hn
    refine ⟨⟨fun hN => ?_, fun a hp => ?_⟩, ⟨fun hN => ?_, fun a hp => ?_⟩⟩
    · exact absurd (hN.app_inv hg).1 (h3 _).2
    · rcases hp.app_inv with ⟨h', -⟩ | ⟨h', -⟩
      · exact absurd h' (h3 _).1
      · exact absurd h' (h3 _).2
    · exact absurd (hN.app_inv hg).1 h2
    · rcases hp.app_inv with ⟨h', -⟩ | ⟨h', -⟩
      · exact absurd h' h1
      · exact absurd h' h2
theorem ReqOp.hasSort (hg : ReqOp M g R h e) :
    HasSort M t s → (Nil h e t ∨ ∃ a, Pad g h e t a) → SameKind M R s
  | .const, hp => by
    obtain ⟨c₀, s₀, he₀, hs₀, -⟩ := hg.econst
    rcases hp with hN | ⟨a, hp⟩
    · subst he₀; cases hN; exact hs₀
    · exact absurd hp Pad.not_const
  | .app (d := d) (as := as) hd hn hl hfit _, hp => by
    have sub : ∀ i (hi : i < as.length), (Nil h e as[i] ∨ ∃ a, Pad g h e as[i] a) → d.name = h →
        SameKind M R d.range := by
      intro i hi hT hdn
      have hi' : i < d.domain.length := hl ▸ hi
      obtain ⟨h1, h2, h3⟩ := (hg.hsorts _ hd hdn).2 _ (List.getElem_mem hi')
      exact (hg.fits (hfit i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')) hT h1 h2).trans' h3
    rcases hp with hN | ⟨a, hp⟩
    · obtain ⟨hf, hl2, hA⟩ := hN.app_inv hg
      exact sub 0 (by omega) (.inl (hA _ (List.getElem_mem _))) (hn.trans hf)
    · rcases hp.app_inv with ⟨hf, -⟩ | ⟨hf, xs', c, ys', hl', hc, -⟩
      · rw [hg.range _ hd (hn.trans hf)]; exact .refl
      · have hi : xs'.length < as.length := by rw [hl']; simp
        refine sub xs'.length hi (.inr ⟨a, ?_⟩) (hn.trans hf)
        have : as[xs'.length] = c := by simp [hl']
        rw [this]; exact hc
  | .poly hd hn _ _ _ hr, hp => by
    rcases hp with hN | ⟨a, hp⟩
    · exact absurd hr (hg.hsorts _ hd (hn.trans (hN.app_inv hg).1)).1
    · rcases hp.app_inv with ⟨hf, -⟩ | ⟨hf, -⟩
      · exact absurd ((hg.range _ hd (hn.trans hf)).symm.trans hr) hg.poly
      · exact absurd hr (hg.hsorts _ hd (hn.trans hf)).1
  | .sub h' hs, hp => (hg.hasSort h' hp).trans' (.up hs .refl)
  | .mb hq _, hp => by
    obtain ⟨f, as, ht, h1, h2⟩ := hg.mbs _ hq
    rw [ht] at hp
    rcases hp with hN | ⟨a, hp⟩
    · exact absurd (hN.app_inv hg).1 h2
    · rcases hp.app_inv with ⟨hf, -⟩ | ⟨hf, -⟩
      · exact absurd hf h1
      · exact absurd hf h2
  | .ax h' h'', hp => by
    refine hg.hasSort h'' ?_
    rcases hp with hN | ⟨a, hp⟩
    · exact .inl ((hg.axEq h').1.1 hN)
    · obtain ⟨a', hp', -⟩ := (hg.axEq h').1.2 a hp
      exact .inr ⟨a', hp'⟩
theorem ReqOp.fits (hg : ReqOp M g R h e) :
    Fits M t s → (Nil h e t ∨ ∃ a, Pad g h e t a) → isKind s = false → s ≠ "Universal" → SameKind M R s
  | .sort _ _ h', hp, _, _ => hg.hasSort h' hp
  | .kind hk _ _ _, _, h1, _ => by simp [h1] at hk
  | .universal, _, _, h2 => (h2 rfl).elim
theorem ReqOp.inKind (hg : ReqOp M g R h e) :
    InKind M t s → (Nil h e t ∨ ∃ a, Pad g h e t a) → SameKind M R (baseSort s)
  | .mk h' hs, hp => by
    have := (hg.hasSort h' hp).base hg.nk
    rw [hg.base] at this; exact this.trans' hs
end

/-! ## Removing the padding -/

/-- `t` is `u` with added identities. -/
inductive Ctx (h : Name) (e : Term) : Term → Term → Prop
  | here : Ctx h e u u
  | pad (hc : Ctx h e c u) (hu : ∀ x ∈ xs ++ ys, Nil h e x) (hn : xs ++ ys ≠ []) :
      Ctx h e (.app h (xs ++ c :: ys)) u

theorem axEq_app_left {f : Name} (zs : List Term) : ∀ {as bs : List Term}, List.Forall₂ (AxEq M) as bs →
    AxEq M (.app f (zs ++ as)) (.app f (zs ++ bs)) := by
  intro as bs h
  induction h generalizing zs with
  | nil => exact .refl
  | @cons a b as bs hab _ ih =>
    refine .trans (.cong hab) ?_
    simpa using ih (zs ++ [b])

theorem axEq_app {f : Name} {as bs : List Term} (h : List.Forall₂ (AxEq M) as bs) :
    AxEq M (.app f as) (.app f bs) := axEq_app_left [] h

theorem InKind.ax {s : Name} (h : AxEq M t u) (h' : InKind M u s) : InKind M t s := by
  cases h' with
  | mk h₁ h₂ => exact .mk (.ax h h₁) h₂

theorem InKind.same {s s' : Name} (h : InKind M t s) (h' : SameKind M (baseSort s) (baseSort s')) :
    InKind M t s' := by
  cases h with
  | mk h₁ h₂ => exact .mk h₁ (h₂.trans' h')

/-- `h(e, .., e, t, e, .., e)` equals `t`. -/
theorem collapse {d : OpDecl} (hd : d ∈ M.ops) (hn : d.name = h) (ha : Attr.assoc ∈ d.attrs)
    (hi : Attr.id e ∈ d.attrs) (he : InKind M e (d.domain.headD "")) (ht : InKind M t (d.domain.headD "")) :
    ∀ xs ys : List Term, (∀ x ∈ xs ++ ys, x = e) → xs ++ ys ≠ [] → AxEq M (.app h (xs ++ t :: ys)) t := by
  have right : ∀ ys : List Term, (∀ x ∈ ys, x = e) → ys ≠ [] → AxEq M (.app h (t :: ys)) t := by
    intro ys
    induction ys with
    | nil => intro _ h; exact absurd rfl h
    | cons y ys ih =>
      intro hy _
      obtain rfl := hy y (by simp)
      have hr : AxEq M (.app h [t, y]) t := .rightId hd hn (.inl hi) ht
      rcases ys with _ | ⟨z, zs⟩
      · exact hr
      · refine .trans (.symm (.assoc (xs := []) (ys := [t, y]) (zs := z :: zs) hd hn ha ?_ (by simp) (by simp))) ?_
        · intro x hx
          simp only [List.nil_append, List.cons_append, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ht
          · exact he
          · rw [hy x (by simp; tauto)]; exact he
        · refine .trans (.cong (xs := []) hr) ?_
          exact ih (fun x hx => hy x (by simp at hx ⊢; tauto)) (by simp)
  intro xs
  induction xs with
  | nil => intro ys h1 h2; exact right ys h1 h2
  | cons x xs ih =>
    intro ys hx _
    obtain rfl := hx x (by simp)
    by_cases h0 : xs ++ ys = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h0
      exact .leftId hd hn (.inl hi) ht
    · have hr := ih ys (fun z hz => hx z (by simp at hz ⊢; tauto)) h0
      refine .trans (.symm ?_) (.trans (.leftId hd hn (.inl hi) (InKind.ax hr ht)) hr)
      have := AxEq.assoc (M := M) (xs := [x]) (ys := xs ++ t :: ys) (zs := []) hd hn ha ?_ ?_ (by simp)
      · simpa using this
      · intro z hz
        simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz | rfl | hz
        · exact he
        · rw [hx z (by simp [hz])]; exact he
        · exact ht
        · rw [hx z (by simp [hz])]; exact he
      · have := List.length_pos_iff.mpr h0; simp at this ⊢; omega

theorem ReqOp.nilKind (hg : ReqOp M g R h e) {d : OpDecl}
    (hk : SameKind M R (baseSort (d.domain.headD ""))) : InKind M e (d.domain.headD "") := by
  obtain ⟨c, s, rfl, hs, -⟩ := hg.econst
  have := hs.base hg.nk; rw [hg.base] at this
  exact .mk .const (this.symm'.trans' hk)

theorem Nil.axEq (hg : ReqOp M g R h e) (hx : Nil h e x) : AxEq M x e := by
  obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.hdecl
  have he := hg.nilKind hk
  induction hx with
  | unit => exact .refl
  | @app l hl _ ih =>
    rcases l with _ | ⟨x, l⟩
    · simp at hl
    have hf : List.Forall₂ (AxEq M) (x :: l) (e :: l.map fun _ => e) := by
      refine .cons (ih x (by simp)) ?_
      have key : ∀ l : List Term, (∀ y ∈ l, AxEq M y e) → List.Forall₂ (AxEq M) l (l.map fun _ => e) := by
        intro l h'
        induction l with
        | nil => exact .nil
        | cons y l ih₂ => exact .cons (h' y (by simp)) (ih₂ fun z hz => h' z (by simp [hz]))
      exact key l fun y hy => ih y (by simp [hy])
    refine .trans (axEq_app hf) (collapse hd hn ha hi he he [] _ (by simp) ?_)
    intro h0; simp at h0; subst h0; simp at hl

theorem EqStar.cong {E : Engine} {f : Name} {xs ys : List Term} (h : EqStar M E a b) :
    EqStar M E (.app f (xs ++ a :: ys)) (.app f (xs ++ b :: ys)) := by
  induction h with
  | ax h => exact .ax (.cong h)
  | step h _ ih => exact .step (.cong h) ih

theorem EqStar.axR {E : Engine} (h : EqStar M E t u) (h' : AxEq M u v) : EqStar M E t v := by
  induction h with
  | ax h => exact .ax (h.trans h')
  | step h _ ih => exact .step h (ih h')

/-- A padded term reduces to what the term itself reduces to. -/
theorem Ctx.eqStar {E : Engine} (hg : ReqOp M g R h e) (hc : Ctx h e t u) (hs : EqStar M E u v)
    (hv : InKind M v R) : EqStar M E t v := by
  obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.hdecl
  induction hc with
  | here => exact hs
  | @pad c u xs ys _ hu hne ih =>
    refine (EqStar.cong (ih hs)).axR ?_
    have hv' : InKind M v (d.domain.headD "") := hv.same (by rw [hg.base]; exact hk)
    have hf : List.Forall₂ (AxEq M) (xs ++ v :: ys) ((xs.map fun _ => e) ++ v :: (ys.map fun _ => e)) := by
      have key : ∀ l : List Term, (∀ x ∈ l, Nil h e x) → List.Forall₂ (AxEq M) l (l.map fun _ => e) := by
        intro l hl
        induction l with
        | nil => exact .nil
        | cons y l ih₂ => exact .cons ((hl y (by simp)).axEq hg) (ih₂ fun z hz => hl z (by simp [hz]))
      exact List.rel_append (key xs fun x hx => hu x (by simp [hx]))
        (.cons .refl (key ys fun x hx => hu x (by simp [hx])))
    refine (axEq_app hf).trans (collapse hd hn ha hi (hg.nilKind hk) hv' _ _ ?_ ?_)
    · intro x hx; simp at hx; tauto
    · intro h0; apply hne; simpa using h0

/-! ## Steps from a request -/

theorem topOp_of_subst {p : Term} {σ : Subst} (hr : topOp p ≠ none) (h : p.subst σ = .app f as) :
    topOp p = some f := by
  cases p with
  | var => simp [topOp] at hr
  | const => simp [Term.subst] at h
  | app => simp only [Term.subst, Term.app.injEq] at h; simp [topOp, h.1]

theorem topOp_of_nil (hr : topOp p ≠ none) (h' : Nil h (.const c s) (p.subst σ)) :
    topOp p = some h ∨ topOp p = some c := by
  generalize ht : p.subst σ = t at h'
  cases h' with
  | unit =>
    right
    cases p with
    | var => simp [topOp] at hr
    | const => simp only [Term.subst, Term.const.injEq] at ht; simp [topOp, ht.1]
    | app => simp [Term.subst] at ht
  | app => exact .inl (topOp_of_subst hr ht)

theorem ReqOp.nil_noTop (hg : ReqOp M g R h e) {p : Term} {σ : Subst} (hr : topOp p ≠ none)
    (h1 : topOp p ≠ some h) (h2 : ∀ c s, e = .const c s → topOp p ≠ some c) : ¬ Nil h e (p.subst σ) := by
  intro hN
  obtain ⟨c, s, he, -⟩ := hg.econst
  have h2' := h2 c s he
  rw [he] at hN
  rcases topOp_of_nil hr hN with h | h
  · exact h1 h
  · exact h2' h

/-- An equational step from `g(a)` (with padding) is a step in `a`. -/
theorem ReqOp.eqStep {E : Engine} (hE : E.Sound M) (hg : ReqOp M g R h e)
    (hr : ∀ q ∈ M.eqs, topOp q.lhs ≠ none) (hs : EqStep M E t u) :
    ¬ Nil h e t ∧ ∀ a, Pad g h e t a → ∃ b, EqStep M E a b := by
  have hec : ∀ q ∈ M.eqs, ∀ c s, e = .const c s → topOp q.lhs ≠ some c := by
    intro q hq c s he
    obtain ⟨c', s', he', -, hq', -⟩ := hg.econst
    rw [he] at he'; cases he'; exact hq' q hq
  induction hs with
  | top ht =>
    cases ht with
    | ordinary he _ hm _ =>
      constructor
      · intro hN
        exact hg.nil_noTop (hr _ he) (hg.no_eq _ he).2 (hec _ he) ((hg.axEq hm.2).2.1 hN)
      · intro a hp
        obtain ⟨a', hp', -⟩ := (hg.axEq hm.2).2.2 a hp
        generalize hq : Term.subst _ _ = q at hp'
        cases hp' with
        | here => exact absurd (topOp_of_subst (hr _ he) hq) (hg.no_eq _ he).1
        | pad => exact absurd (topOp_of_subst (hr _ he) hq) (hg.no_eq _ he).2
    | owise he _ htop _ _ _ _ _ =>
      constructor
      · intro hN; rw [(hN.app_inv hg).1] at htop; exact (hg.no_eq _ he).2 htop
      · intro a hp
        rcases hp.app_inv with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd htop (hg.no_eq _ he).1
        · exact absurd htop (hg.no_eq _ he).2
  | builtin hb =>
    obtain ⟨f, as, d, rfl, hd, hn, hsp, -⟩ := hE.builtin_special hb
    constructor
    · intro hN; exact hg.hspecial d hd (hn.trans (hN.app_inv hg).1) hsp
    · intro a hp
      rcases hp.app_inv with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hsp (hg.gax d hd hn).2.2.1
      · exact absurd hsp (hg.hspecial d hd hn)
  | cong hs ih =>
    constructor
    · intro hN; exact ih.1 ((hN.app_inv hg).2.2 _ (by simp))
    · intro a hp
      rcases hp.app_inv with ⟨rfl, hl⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, -⟩
      · rename_i xs ys
        have : xs = [] ∧ ys = [] := by
          have := congrArg List.length hl; simp at this
          exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
        obtain ⟨rfl, rfl⟩ := this
        simp at hl; subst hl; exact ⟨_, hs⟩
      · rcases split_two hl with ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
        · exact ih.2 a hc
        · exact absurd (hu _ (by simp)) ih.1
        · exact absurd (hu _ (by simp)) ih.1
  | ax hx _ ih =>
    constructor
    · intro hN; exact ih.1 ((hg.axEq hx).1.1 hN)
    · intro a hp
      obtain ⟨a', hp', hax⟩ := (hg.axEq hx).1.2 a hp
      obtain ⟨b, hb⟩ := ih.2 a' hp'
      exact ⟨b, .ax hax hb⟩

theorem ReqOp.canonical {E : Engine} (hE : E.Sound M) (hg : ReqOp M g R h e)
    (hr : ∀ q ∈ M.eqs, topOp q.lhs ≠ none) (hc : Canonical M E a) : Canonical M E (.app g [a]) := by
  intro u hs
  obtain ⟨b, hb⟩ := (hg.eqStep hE hr hs).2 a .here
  exact hc b hb

/-- **A rule step from `g(a)` applies one rule to `g(a)`** (up to added identities). -/
theorem ReqOp.rjOne {E : Engine} (hg : ReqOp M g R h e) (hf : Frozen M g 0)
    (hr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) {j : RJudg} (hj : RJ M E j) :
    ∀ t u, j = .one t u → ¬ Nil h e t ∧ ∀ a, Pad g h e t a →
      ∃ r ∈ M.rls, ∃ σ σ', Match M r.lhs (.app g [a]) σ ∧ RJ M E (.cond σ r.cond σ') ∧
        Ctx h e u (r.rhs.subst σ') := by
  have hec : ∀ q ∈ M.rls, ∀ c s, e = .const c s → topOp q.lhs ≠ some c := by
    intro q hq c s he
    obtain ⟨c', s', he', -, -, hq', -⟩ := hg.econst
    rw [he] at he'; cases he'; exact hq' q hq
  induction hj with
  | @top r t σ σ' hrl hm hc _ =>
    intro t' u hj; cases hj
    constructor
    · intro hN
      exact hg.nil_noTop (hr _ hrl) (hg.hrl _ hrl) (hec _ hrl) ((hg.axEq hm.2).2.1 hN)
    · intro a hp
      obtain ⟨a', hp', hax⟩ := (hg.axEq hm.2).2.2 a hp
      refine ⟨r, hrl, σ, σ', ⟨hm.1, ?_⟩, hc, .here⟩
      generalize hq : Term.subst _ _ = q at hp'
      cases hp' with
      | here => exact .cong (xs := []) (ys := []) hax.symm
      | pad => exact absurd (topOp_of_subst (hr _ hrl) hq) (hg.hrl _ hrl)
  | @cong f a' b' xs ys hf' _ ih =>
    intro t u hj; cases hj
    have ih := ih _ _ rfl
    constructor
    · intro hN; exact ih.1 ((hN.app_inv hg).2.2 _ (by simp))
    · intro a hp
      rcases hp.app_inv with ⟨rfl, hl⟩ | ⟨rfl, xs', c, ys', hl, hc, hu, hne⟩
      · have : xs = [] := by
          have := congrArg List.length hl; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
        subst this; exact absurd hf hf'
      · rcases split_two hl with ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
        · obtain ⟨r, hrl, σ, σ', hm, hcd, hx⟩ := ih.2 a hc
          exact ⟨r, hrl, σ, σ', hm, hcd, .pad hx hu hne⟩
        · exact absurd (hu _ (by simp)) ih.1
        · exact absurd (hu _ (by simp)) ih.1
  | ax hx _ ih =>
    intro t u hj; cases hj
    have ih := ih _ _ rfl
    constructor
    · intro hN; exact ih.1 ((hg.axEq hx).1.1 hN)
    · intro a hp
      obtain ⟨a', hp', hax⟩ := (hg.axEq hx).1.2 a hp
      obtain ⟨r, hrl, σ, σ', hm, hcd, hc⟩ := ih.2 a' hp'
      exact ⟨r, hrl, σ, σ', ⟨hm.1, hm.2.trans (.cong (xs := []) (ys := []) hax.symm)⟩, hcd, hc⟩
  | _ => intro t u hj; cases hj

/-! ## A request does not have the result sort -/

/-- `U` contains the request sort, is closed under supersorts and under `h`. -/
structure UpSet (M : Module) (R h : Name) (U : Name → Prop) : Prop where
  base : U R
  up : ∀ s s', (s, s') ∈ M.subsorts → U s → U s'
  app : ∀ d ∈ M.ops, d.name = h → ∀ s ∈ d.domain, U s → U d.range

mutual
theorem ReqOp.sort_up (hg : ReqOp M g R h e) {U : Name → Prop} (hU : UpSet M R h U) :
    HasSort M t s → ∀ a, Pad g h e t a → U s
  | .const, a, hp => (Pad.not_const hp).elim
  | .app (d := d) (as := as) hd hn hl hfit _, a, hp => by
    rcases hp.app_inv with ⟨hf, -⟩ | ⟨hf, xs', c, ys', hl', hc, -⟩
    · rw [hg.range _ hd (hn.trans hf)]; exact hU.base
    · have hi : xs'.length < as.length := by rw [hl']; simp
      have hi' : xs'.length < d.domain.length := hl ▸ hi
      have hc' : as[xs'.length] = c := by simp [hl']
      obtain ⟨h1, h2, -⟩ := (hg.hsorts _ hd (hn.trans hf)).2 _ (List.getElem_mem hi')
      refine hU.app d hd (hn.trans hf) _ (List.getElem_mem hi') ?_
      exact hg.fits_up hU (hfit xs'.length _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi'))
        a (hc'.symm ▸ hc) h1 h2
  | .poly hd hn _ _ _ hr, a, hp => by
    rcases hp.app_inv with ⟨hf, -⟩ | ⟨hf, -⟩
    · exact absurd ((hg.range _ hd (hn.trans hf)).symm.trans hr) hg.poly
    · exact absurd hr (hg.hsorts _ hd (hn.trans hf)).1
  | .sub h' hs, a, hp => hU.up _ _ hs (hg.sort_up hU h' a hp)
  | .mb hq _, a, hp => by
    obtain ⟨f, as, ht, h1, h2⟩ := hg.mbs _ hq
    rw [ht] at hp
    rcases hp.app_inv with ⟨hf, -⟩ | ⟨hf, -⟩
    · exact absurd hf h1
    · exact absurd hf h2
  | .ax h' h'', a, hp => by
    obtain ⟨a', hp', -⟩ := (hg.axEq h').1.2 a hp
    exact hg.sort_up hU h'' a' hp'
theorem ReqOp.fits_up (hg : ReqOp M g R h e) {U : Name → Prop} (hU : UpSet M R h U) :
    Fits M t s → ∀ a, Pad g h e t a → isKind s = false → s ≠ "Universal" → U s
  | .sort _ _ h', a, hp, _, _ => hg.sort_up hU h' a hp
  | .kind hk _ _ _, _, _, h1, _ => by simp [h1] at hk
  | .universal, _, _, _, h2 => (h2 rfl).elim
end

end

end Maude

namespace Goal

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {c : Cert} {V : Scope}

/-- Rule `r` of the operator `g` is sound: if it applies to the encoding of `v`, its right-hand
side reduces to the encoding of a result of the relation. -/
def RuleSound (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert)
    (V : Scope) (x : Id) (τ τ' : Typ) (g : Name) (r : Stmt) : Prop :=
  ∀ v t σ σ', V x [v] → c.enc τ v t → Match M r.lhs (.app g [t]) σ → RJ M E (.cond σ r.cond σ') →
    ∃ v' tv, c.enc τ' v' tv ∧ EqStar M E (r.rhs.subst σ') tv ∧
      ∀ v'', SameVal v' v'' → IsVal v'' → RelHolds fr bi S x [] (.tup [v, v''])

/-- The rules of `g` are complete: every result of the relation is given by some rule. -/
def RulesComplete (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert)
    (V : Scope) (x : Id) (τ τ' : Typ) (g : Name) : Prop :=
  ∀ v t v', V x [v] → c.enc τ v t → RelHolds fr bi S x [] (.tup [v, v']) → IsVal v' →
    ∃ r ∈ M.rls, ∃ σ σ' tv, Match M r.lhs (.app g [t]) σ ∧ RJ M E (.cond σ r.cond σ') ∧
      c.enc τ' v' tv ∧ EqStar M E (r.rhs.subst σ') tv

/-- **A relation is translated correctly if its rules are.** `hno`: no rule applies to an
encoded value; `hrs`: encoded results have the result sort `rs`, which a request never has. -/
theorem relCorrect_of_rules {x : Id} {r : RelDef} {τ τ' : Typ} {g R h rs : Name} {e : Term}
    {U : Name → Prop} (hE : E.Sound M) (hen : EncOk S M E c) (hτ : relComps r.t = [τ, τ'])
    (hg : ReqOp M g R h e) (hf : Frozen M g 0) (hrr : ∀ r ∈ M.rls, topOp r.lhs ≠ none)
    (her : ∀ q ∈ M.eqs, topOp q.lhs ≠ none) (hU : UpSet M R h U) (hrsU : ¬ U rs)
    (hrs : ∀ v t, c.enc τ' v t → HasSort M t rs) (hrk : SameKind M rs R)
    (hno : ∀ v t t' u, c.enc τ' v t → AxEq M t' t → ¬ RJ M E (.one t' u))
    (hs : ∀ q ∈ M.rls, topOp q.lhs = some g → RuleSound S M E fr bi c V x τ τ' g q)
    (hc : RulesComplete S M E fr bi c V x τ τ' g) :
    RelCorrect S M E fr bi c V x r (.func g 1 rs) := by
  have h₁ : (relComps r.t).take 1 = [τ] := by simp [hτ]
  have h₂ : outTyp r 1 = τ' := by simp [outTyp, hτ]
  have kind : ∀ {v tv}, c.enc τ' v tv → InKind M tv R := fun h =>
    .mk (hrs _ _ h) (hrk.base hg.nk)
  -- what a sequence of transitions from the request reaches
  have reach : ∀ {v t t₀ w}, V x [v] → c.enc τ v t → E.red (.app g [t]) = some t₀ → RJ M E (.star t₀ w) →
      AxEq M (.app g [t]) w ∨ ∃ v' tv, c.enc τ' v' tv ∧ AxEq M w tv ∧
        ∀ v'', SameVal v' v'' → IsVal v'' → RelHolds fr bi S x [] (.tup [v, v'']) := by
    intro v t t₀ w hv ht hred hstar
    have hca := hg.canonical hE her (hen.canon ht)
    have h0 := EqStar.of_canonical hca (hE.red_sound hred)
    cases hstar with
    | refl => exact .inl h0
    | trans hst hstar =>
      right
      cases hst with
      | step hone hr =>
        obtain ⟨a', hp, hax⟩ := (hg.axEq h0).1.2 t .here
        obtain ⟨q, hq, σ, σ', hm, hcd, hx⟩ := (hg.rjOne hf hrr hone _ _ rfl).2 a' hp
        have hm' : Match M q.lhs (.app g [t]) σ :=
          ⟨hm.1, hm.2.trans (.cong (xs := []) (ys := []) hax.symm)⟩
        have htop : topOp q.lhs = some g := by
          obtain ⟨a'', hp'', -⟩ := (hg.axEq hm'.2).2.2 t .here
          generalize hq' : Term.subst _ _ = p at hp''
          cases hp'' with
          | here => exact topOp_of_subst (hrr _ hq) hq'
          | pad => exact absurd (topOp_of_subst (hrr _ hq) hq') (hg.hrl _ hq)
        obtain ⟨v', tv, hvt, hstar', hrel⟩ := hs q hq htop v t σ σ' hv ht hm' hcd
        have h1 := hx.eqStar hg hstar' (kind hvt)
        obtain ⟨y, hy, hay⟩ := hE.red_complete h1 (hen.canon hvt)
        obtain rfl := Option.some.inj (hr.symm.trans hy)
        cases hstar with
        | refl => exact ⟨v', tv, hvt, hay.symm, hrel⟩
        | trans h2 _ => cases h2 with
          | step h3 _ => exact (hno _ _ _ _ hvt hay.symm h3).elim
  refine ⟨?_, ?_, ?_⟩
  · intro ins ts outs hall hl hv hlo hvo
    obtain ⟨v', rfl⟩ : ∃ v, outs = [v] := List.length_eq_one_iff.mp (by simpa [hτ] using hlo)
    have hval : IsVal v' := by simpa using hvo
    rw [h₁] at hall; rw [h₂]
    obtain ⟨v, rfl⟩ : ∃ v, ins = [v] := List.length_eq_one_iff.mp hl
    obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := List.length_eq_one_iff.mp hall.2.1.symm
    have ht : c.enc τ v t := hall.2.2 0 (by simp) (by simp) (by simp)
    constructor
    · rintro ⟨t₀, w, tv, hred, hstar, henc, hw⟩
      rcases reach hv ht hred hstar with h | ⟨v₁, tv₁, h1, h2, h3⟩
      · exact absurd (hg.sort_up hU (.ax (h.trans hw) (hrs _ _ henc)) t .here) hrsU
      · exact h3 v' (hen.inj h1 henc (h2.symm.trans hw)) hval
    · intro hrel
      obtain ⟨q, hq, σ, σ', tv, hm, hcd, henc, hstar⟩ := hc v t v' hv ht hrel hval
      obtain ⟨t₀, hred, h0⟩ := red_canonical_self hE (hg.canonical hE her (hen.canon ht))
      obtain ⟨u, hu, hue⟩ := hE.red_complete hstar (hen.canon henc)
      exact ⟨t₀, u, tv, hred, .trans (.step (.ax h0.symm (.top hq hm hcd)) hu) .refl, henc, hue.symm⟩
  · intro ins ts t₀ w hall hl hv hred hstar hw
    rw [h₁] at hall; rw [h₂]
    obtain ⟨v, rfl⟩ : ∃ v, ins = [v] := List.length_eq_one_iff.mp hl
    obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := List.length_eq_one_iff.mp hall.2.1.symm
    have ht : c.enc τ v t := hall.2.2 0 (by simp) (by simp) (by simp)
    rcases reach hv ht hred hstar with h | ⟨v', tv, h1, h2, -⟩
    · exact absurd (hg.sort_up hU (.ax h hw) t .here) hrsU
    · exact ⟨v', tv, h1, h2⟩
  · rw [h₂]; exact hrs

end

end Goal
