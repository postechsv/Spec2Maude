import Spec2MaudeLean.RuleSo
import Spec2MaudeLean.RuleNa

/-!
# Terms to which no equation applies

`FreeOp M g`: `g` has no axioms, is no built-in operator, and has equations only as `f(...)`.
`FreeOp.canonical`: `g(as)` is canonical if the arguments are and no equation for `g` matches.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Mbs]

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The arguments fit the declaration. -/
def ArgsFit (M : Module) (d : OpDecl) (as : List Term) : Prop :=
  as.length = d.domain.length ∧ ∀ (i : Nat) a s, as[i]? = some a → d.domain[i]? = some s → Fits M a s

/-- `g` has no axioms and no built-in behaviour. `P`: a property of the arguments under which `g(as)` is in no kind of a
sequence. -/
structure FreeOpN (M : Module) (g : Name) (P : List Term → Prop) : Prop where
  ax : ∀ as bs, List.Forall₂ (AxEq M) as bs → P as → P bs
  assoc : ∀ d ∈ M.ops, d.name = g → Attr.assoc ∉ d.attrs
  comm : ∀ d ∈ M.ops, d.name = g → Attr.comm ∉ d.attrs
  poly : ∀ d ∈ M.ops, d.name = g → d.range ≠ "Universal"
  idOp : ∀ d ∈ M.ops, ∀ e, Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs →
    d.name ≠ g ∧ ∀ d' ∈ M.ops, d'.name = g → ∀ as, P as → ArgsFit M d' as → ¬ SameKind M (baseSort d'.range) (baseSort (d.domain.headD ""))
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name ≠ g ∧ ∀ n, iterName d.name n ≠ g
  mbs : ∀ q ∈ M.mbs, q.AppOf (· ≠ g)
  nk : NoKindSub M

structure FreeOp (M : Module) (g : Name) (P : List Term → Prop) : Prop extends FreeOpN M g P where
  special : ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d

/-- `t = g(as)` goes to `u = g(bs)` with equal arguments. -/
def KeepsA (M : Module) (g : Name) (P : List Term → Prop) (t u : Term) : Prop :=
  ∀ as, t = .app g as → P as → ∃ bs, u = .app g bs ∧ List.Forall₂ (AxEq M) as bs

section
variable {M : Module} {g : Name} {P : List Term → Prop}

theorem fits_ax (h : AxEq M t u) (h' : Fits M u s) : Fits M t s := by
  cases h' with
  | sort h1 h2 h3 => exact .sort h1 h2 (.ax h h3)
  | kind h1 h2 h3 h4 => exact .kind h1 h2 (.ax h h3) h4
  | universal => exact .universal

mutual
theorem FreeOpN.axEq (hg : FreeOpN M g P) : AxEq M t u → KeepsA M g P t u ∧ KeepsA M g P u t
  | .refl => ⟨fun as h _ => ⟨as, h, forall₂_refl M as⟩, fun as h _ => ⟨as, h, forall₂_refl M as⟩⟩
  | .symm h => (hg.axEq h).symm
  | .trans h₁ h₂ => by
    have i₁ := hg.axEq h₁
    have i₂ := hg.axEq h₂
    refine ⟨fun as h hP => ?_, fun as h hP => ?_⟩
    · obtain ⟨bs, hb, e⟩ := i₁.1 as h hP
      obtain ⟨cs, hc, e'⟩ := i₂.1 bs hb (hg.ax _ _ e hP)
      exact ⟨cs, hc, forall₂_trans e e'⟩
    · obtain ⟨bs, hb, e⟩ := i₂.2 as h hP
      obtain ⟨cs, hc, e'⟩ := i₁.2 bs hb (hg.ax _ _ e hP)
      exact ⟨cs, hc, forall₂_trans e e'⟩
  | .cong h => by
    refine ⟨fun as h' _ => ?_, fun as h' _ => ?_⟩ <;> cases h'
    · exact ⟨_, rfl, forall₂_cong M _ _ h⟩
    · exact ⟨_, rfl, forall₂_cong M _ _ h.symm⟩
  | .assoc hd hn ha _ _ _ => by
    refine ⟨fun as h _ => ?_, fun as h _ => ?_⟩ <;> cases h <;> exact (hg.assoc _ hd hn ha).elim
  | .comm hd hn ha _ _ => by
    refine ⟨fun as h _ => ?_, fun as h _ => ?_⟩ <;> cases h <;> exact (hg.comm _ hd hn ha).elim
  | .leftId (e := e) hd hn he hk => by
    have hi := hg.idOp _ hd e (by tauto)
    exact ⟨fun as h _ => by cases h; exact (hi.1 hn).elim, fun as h hP => by
      obtain ⟨d', h1, h2, h3, h4⟩ := hg.inKind hk as h hP; exact (hi.2 d' h1 h2 as hP h3 h4).elim⟩
  | .rightId (e := e) hd hn he hk => by
    have hi := hg.idOp _ hd e (by tauto)
    exact ⟨fun as h _ => by cases h; exact (hi.1 hn).elim, fun as h hP => by
      obtain ⟨d', h1, h2, h3, h4⟩ := hg.inKind hk as h hP; exact (hi.2 d' h1 h2 as hP h3 h4).elim⟩
  | .iter1 (d := d) hd hn ha _ => by
    have hi := hg.iter _ hd ha
    subst hn
    exact ⟨fun as h _ => by simp only [Term.app.injEq] at h; exact (hi.2 1 h.1).elim, fun as h _ => by simp only [Term.app.injEq] at h; exact (hi.1 h.1).elim⟩
  | .iterSucc (d := d) (n := n) hd hn ha _ => by
    have hi := hg.iter _ hd ha
    subst hn
    exact ⟨fun as h _ => by simp only [Term.app.injEq] at h; exact (hi.2 (n + 2) h.1).elim, fun as h _ => by simp only [Term.app.injEq] at h; exact (hi.1 h.1).elim⟩
theorem FreeOpN.hasSort (hg : FreeOpN M g P) : HasSort M t s → ∀ as, t = .app g as → P as →
    ∃ d ∈ M.ops, d.name = g ∧ ArgsFit M d as ∧ SameKind M (baseSort d.range) (baseSort s)
  | .const, as, h, _ => by cases h
  | .app hd hn hl hf _, as, h, _ => by cases h; exact ⟨_, hd, hn, ⟨hl, hf⟩, .refl⟩
  | .poly hd hn _ _ _ hr, as, h, _ => by cases h; exact (hg.poly _ hd hn hr).elim
  | .sub h' hs, as, h, hP => by obtain ⟨d, h1, h2, h3, h4⟩ := hg.hasSort h' as h hP; exact ⟨d, h1, h2, h3, h4.trans' ((SameKind.up hs .refl).base hg.nk)⟩
  | .mb hq _, as, h, _ => by
    obtain ⟨f, bs, ht, hf⟩ := hg.mbs _ hq
    rw [ht] at h; simp only [Term.subst, Term.app.injEq] at h; exact (hf h.1).elim
  | .ax h' h'', as, h, hP => by
    obtain ⟨bs, hb, e⟩ := (hg.axEq h').1 as h hP
    obtain ⟨d, h1, h2, ⟨h3, h4⟩, h5⟩ := hg.hasSort h'' bs hb (hg.ax _ _ e hP)
    refine ⟨d, h1, h2, ⟨by rw [e.length_eq]; exact h3, fun i a s ha hs => ?_⟩, h5⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    have hi' : i < bs.length := by rw [← e.length_eq]; exact hi
    exact fits_ax ((List.forall₂_iff_get.mp e).2 i hi hi') (h4 i _ s (List.getElem?_eq_getElem hi') hs)
theorem FreeOpN.inKind (hg : FreeOpN M g P) : InKind M t s → ∀ as, t = .app g as → P as →
    ∃ d ∈ M.ops, d.name = g ∧ ArgsFit M d as ∧ SameKind M (baseSort d.range) (baseSort s)
  | .mk h hs, as, h', hP => by obtain ⟨d, h1, h2, h3, h4⟩ := hg.hasSort h as h' hP; exact ⟨d, h1, h2, h3, h4.trans' hs⟩
end

theorem FreeOpN.fits (hg : FreeOpN M g P) (h : Fits M (.app g as) s) (h₁ : isKind s = false) (h₂ : s ≠ "Universal") (hP : P as) :
    ∃ d ∈ M.ops, d.name = g ∧ ArgsFit M d as ∧ SameKind M (baseSort d.range) s := by
  cases h with
  | sort _ _ h => obtain ⟨d, a, b, c, e⟩ := hg.hasSort h as rfl hP; exact ⟨d, a, b, c, by rwa [baseSort_sort h₁] at e⟩
  | kind hk => simp [h₁] at hk
  | universal => exact (h₂ rfl).elim

/-- No equation for `g` matches `g(as)`. -/
def NoMatch (M : Module) (g : Name) (as : List Term) : Prop :=
  ∀ st ∈ M.eqs, ∀ ps σ, st.lhs = .app g ps → SubstOk M σ → Binds σ st.lhs → ¬ List.Forall₂ (AxEq M) (Term.substs σ ps) as

/-- `g(as)` is canonical if its arguments are, no equation for `g` applies, and there is no built-in step. -/
theorem FreeOpN.canonical {E : Engine} (hE : E.Sound M) (hg : FreeOpN M g P) (hr : ∀ e ∈ M.eqs, topOp e.lhs ≠ none)
    (hl : ∀ e ∈ M.eqs, topOp e.lhs = some g → ∃ ps, e.lhs = .app g ps)
    (hP : P as) (hc : ∀ a ∈ as, Canonical M E a) (hm : ∀ st ∈ M.eqs, ∀ ps σ σ', st.lhs = .app g ps → SubstOk M σ → Binds σ st.lhs → List.Forall₂ (AxEq M) (Term.substs σ ps) as → CondE M E σ st.cond σ' → False)
    (hbi : ∀ bs u, List.Forall₂ (AxEq M) as bs → ¬ E.builtin (.app g bs) u) : Canonical M E (.app g as) := by
  have key : ∀ {t u}, EqStep M E t u → ∀ bs, t = .app g bs → List.Forall₂ (AxEq M) as bs → False := by
    intro t u h
    induction h with
    | top h =>
      rintro bs rfl hb
      cases h with
      | ordinary he _ hmt hcd =>
        obtain ⟨cs, h1, h2⟩ := (hg.axEq hmt.2).2 _ rfl (hg.ax _ _ hb hP)
        obtain ⟨ps, h3⟩ := hl _ he (by
          have := hr _ he
          generalize hx : Stmt.lhs _ = l at this h1
          cases l with
          | var => simp [topOp] at this
          | const => simp [Term.subst] at h1
          | app => simp only [Term.subst, Term.app.injEq] at h1; simp [topOp, h1.1])
        rw [h3] at h1
        simp only [Term.subst, Term.app.injEq, true_and] at h1; subst h1
        exact hm _ he ps _ _ h3 hmt.1.1 hmt.1.2 (forall₂_trans' (hb.imp fun _ _ h => h) h2) hcd
      | @owise _ _ _ as' _ _ he _ htop hln hrd _ hmt hcd =>
        obtain ⟨ps, h3⟩ := hl _ he htop
        have hln' := hb.length_eq
        have hb' : List.Forall₂ (AxEq M) as as' := by
          refine List.forall₂_iff_get.mpr ⟨by omega, fun i a c => ?_⟩
          have e1 := (List.forall₂_iff_get.mp hb).2 i a (by omega)
          have e2 := hrd i (bs[i]'(by omega)) (as'[i]) (by simp) (by simp)
          simp only [List.get_eq_getElem] at e1 ⊢
          obtain ⟨v, e3, e4⟩ := hE.red_complete (.ax e1.symm) (hc _ (List.getElem_mem a))
          rw [e2] at e3; cases e3; exact e4
        obtain ⟨cs, h1, h2⟩ := (hg.axEq hmt.2).2 _ rfl (hg.ax _ _ hb' hP)
        rw [h3] at h1
        simp only [Term.subst, Term.app.injEq, true_and] at h1; subst h1
        exact hm _ he ps _ _ h3 hmt.1.1 hmt.1.2 (forall₂_trans' hb' h2) hcd
    | builtin h =>
      rintro bs rfl hb; exact hbi _ _ hb h
    | @cong a b f xs ys h' ih =>
      intro bs h1 hb
      simp only [Term.app.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
      have hlen := hb.length_eq
      have hi : xs.length < as.length := by simp at hlen; omega
      have := (List.forall₂_iff_get.mp hb).2 xs.length hi (by simp)
      simp at this
      exact hc _ (List.getElem_mem hi) _ (.ax this h')
    | ax h1 _ ih =>
      rintro bs rfl hb
      obtain ⟨cs, h2, h3⟩ := (hg.axEq h1).1 _ rfl (hg.ax _ _ hb hP)
      exact ih cs h2 (forall₂_trans hb h3)
  exact fun u h => key h as rfl (forall₂_refl M as)
where
  forall₂_trans' {as bs cs : List Term} (h : List.Forall₂ (AxEq M) as cs) (h' : List.Forall₂ (AxEq M) cs bs) : List.Forall₂ (AxEq M) bs as :=
    (forall₂_trans h h').flip.imp fun _ _ h => AxEq.symm h

theorem FreeOp.canonical {E : Engine} (hE : E.Sound M) (hg : FreeOp M g P) (hr : ∀ e ∈ M.eqs, topOp e.lhs ≠ none)
    (hl : ∀ e ∈ M.eqs, topOp e.lhs = some g → ∃ ps, e.lhs = .app g ps)
    (hP : P as) (hc : ∀ a ∈ as, Canonical M E a) (hm : NoMatch M g as) : Canonical M E (.app g as) :=
  hg.toFreeOpN.canonical hE hr hl hP hc (fun st hst ps σ _ h1 h2 h3 h4 _ => hm st hst ps σ h1 h2 h3 h4) fun bs u _ h => by
    obtain ⟨f, cs, d, h1, hd, hn, hs, -⟩ := hE.builtin_special h
    cases h1; exact hg.special d hd hn hs

/-- `g(as)` has no sort if no declaration with a sort fits. -/
theorem FreeOpN.noSort (hg : FreeOpN M g P) (hr : ∀ as, P as → ∀ d ∈ M.ops, d.name = g → isKind d.range = false → ¬ ArgsFit M d as) :
    HasSort M t s → isKind s = false → ∀ as, t = .app g as → ¬ P as
  | .const, _, as, h => by cases h
  | .app hd hn hl hf _, hk, as, h => by cases h; exact fun hP => hr _ hP _ hd hn hk ⟨hl, hf⟩
  | .poly hd hn _ _ _ hr', _, as, h => by cases h; exact (hg.poly _ hd hn hr').elim
  | .sub h' hs, _, as, h => hg.noSort hr h' (hg.nk _ hs).1 as h
  | .mb hq _, _, as, h => by
    obtain ⟨f, bs, ht, hf⟩ := hg.mbs _ hq
    rw [ht] at h; simp only [Term.subst, Term.app.injEq] at h; exact (hf h.1).elim
  | .ax h' h'', hk, as, h => fun hP => by
    obtain ⟨bs, hb, e⟩ := (hg.axEq h').1 as h hP
    exact hg.noSort hr h'' hk bs hb (hg.ax _ _ e hP)

end

end Maude
