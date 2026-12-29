import Spec2MaudeLean.FunSk

/-!
# Elements of sequences to which no equation applies

`FreeOp` excludes operators with a result in the kind of the sequences, since `t` is `t nil`.
`SeqMod.canonicalA` is the statement for these operators: `g(as)` is canonical if the arguments
are and no equation for `g` matches. `SeqEq`: no equation is about `__` or `nil`.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Mbs]

set_option autoImplicit true
set_option relaxedAutoImplicit true

structure SeqEq (M : Module) (h : Name) (e : Term) : Prop where
  root : ∀ q ∈ M.eqs, topOp q.lhs ≠ none
  cat : ∀ q ∈ M.eqs, topOp q.lhs ≠ some h
  unit : ∀ q ∈ M.eqs, q.lhs ≠ e
  spec : ∀ d ∈ M.ops, d.name = h → ¬ IsSpecial d

section
variable {M : Module} {R h g : Name} {e : Term} {F : Name → Prop}

theorem SeqMod.lhs_inv (hg : SeqMod M R h e F) (hq : SeqEq M h e) {q : Stmt} (hm : q ∈ M.eqs) {σ : Subst} {ts : List Term}
    (hs : Seq M R h e F (q.lhs.subst σ) ts) : (∃ f ps, q.lhs = .app f ps ∧ ts = [.app f (Term.substs σ ps)]) ∨ ∃ c s, ts = [.const c s] := by
  have h1 := hq.root _ hm
  have h2 := hq.cat _ hm
  have h3 := hq.unit _ hm
  cases hl : q.lhs with
  | var => rw [hl] at h1; simp [topOp] at h1
  | const c s =>
    rw [hl] at hs h3
    simp only [Term.subst] at hs
    generalize ht : Term.const c s = t at hs
    cases hs with
    | unit => exact absurd ht h3
    | atom => exact .inr ⟨c, s, by rw [ht]⟩
    | app => cases ht
  | app f ps =>
    rw [hl] at hs h2
    simp only [Term.subst] at hs
    rcases hs.app_inv hg with ⟨-, h4⟩ | ⟨rfl, -⟩
    · exact .inl ⟨f, ps, rfl, h4⟩
    · simp [topOp] at h2

theorem SeqMod.canonicalAC {E : Engine} (hE : E.Sound M) (hg : SeqMod M R h e F) (hq : SeqEq M h e) (hF : F g)
    (hsp : ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d) (hc : ∀ a ∈ as, Canonical M E a) (hm : ∀ st ∈ M.eqs, ∀ ps σ σ', st.lhs = .app g ps → SubstOk M σ → Binds σ st.lhs → List.Forall₂ (AxEq M) (Term.substs σ ps) as → CondE M E σ st.cond σ' → False) : Canonical M E (.app g as) := by
  have gh : g ≠ h := fun h' => hg.fh (h' ▸ hF)
  have atI : ∀ {bs cs : List Term}, List.Forall₂ (AtEq M F) [.app g bs] cs → ∃ bs', cs = [.app g bs'] ∧ List.Forall₂ (AxEq M) bs bs' := by
    intro bs cs h'
    cases h' with
    | cons h1 h2 => cases h2; cases h1 with | app _ h1 => exact ⟨_, rfl, h1⟩
  have key : ∀ {t u}, EqStep M E t u → ¬ Seq M R h e F t [] ∧ ∀ bs, Seq M R h e F t [.app g bs] → List.Forall₂ (AxEq M) as bs → False := by
    intro t u h'
    induction h' with
    | top h' =>
      cases h' with
      | ordinary he _ hmt hcd =>
        refine ⟨fun hs => ?_, fun bs hs hb => ?_⟩
        · obtain ⟨us, h1, h2⟩ := (hg.keep hmt.2).2 _ hs
          cases h2
          rcases hg.lhs_inv hq he h1 with ⟨_, _, -, h3⟩ | ⟨_, _, h3⟩ <;> cases h3
        · obtain ⟨us, h1, h2⟩ := (hg.keep hmt.2).2 _ hs
          obtain ⟨cs, rfl, h2'⟩ := atI h2
          rcases hg.lhs_inv hq he h1 with ⟨f, ps, h3, h4⟩ | ⟨_, _, h3⟩
          · cases h4
            exact hm _ he ps _ _ h3 hmt.1.1 hmt.1.2 (FreeOpN.canonical.forall₂_trans' hb h2') hcd
          · cases h3
      | @owise _ f _ as' _ _ he _ htop hln hrd _ hmt hcd =>
        have hfh : f ≠ h := fun h' => hq.cat _ he (h' ▸ htop)
        refine ⟨fun hs => ?_, fun bs hs hb => ?_⟩
        · rcases hs.app_inv hg with ⟨-, h1⟩ | ⟨h1, -⟩
          · cases h1
          · exact hfh h1
        · rcases hs.app_inv hg with ⟨hf, h1⟩ | ⟨h1, -⟩
          · simp only [List.cons.injEq, Term.app.injEq, and_true] at h1
            obtain ⟨rfl, rfl⟩ := h1
            have hln' := hb.length_eq
            have hb' : List.Forall₂ (AxEq M) as as' := by
              refine List.forall₂_iff_get.mpr ⟨by omega, fun i a c => ?_⟩
              have e1 := (List.forall₂_iff_get.mp hb).2 i a (by omega)
              have e2 := hrd i (bs[i]'(by omega)) (as'[i]) (by simp) (by simp)
              simp only [List.get_eq_getElem] at e1 ⊢
              obtain ⟨v, e3, e4⟩ := hE.red_complete (.ax e1.symm) (hc _ (List.getElem_mem a))
              rw [e2] at e3; cases e3; exact e4
            obtain ⟨us, h1, h2⟩ := (hg.keep hmt.2).2 _ (.atom (.app hF))
            obtain ⟨cs, rfl, h2'⟩ := atI h2
            rcases hg.lhs_inv hq he h1 with ⟨f, ps, h3, h4⟩ | ⟨_, _, h3⟩
            · cases h4
              exact hm _ he ps _ _ h3 hmt.1.1 hmt.1.2 (FreeOpN.canonical.forall₂_trans' hb' h2') hcd
            · cases h3
          · exact hfh h1
    | builtin h' =>
      obtain ⟨f, cs, d, rfl, hd, hn, hs', -⟩ := hE.builtin_special h'
      refine ⟨fun hs => ?_, fun bs hs _ => ?_⟩ <;> rcases hs.app_inv hg with ⟨-, h1⟩ | ⟨h1, -⟩
      · cases h1
      · exact hq.spec d hd (hn.trans h1) hs'
      · cases h1; exact hsp d hd hn hs'
      · exact hq.spec d hd (hn.trans h1) hs'
    | @cong a b f xs ys h' ih =>
      refine ⟨fun hs => ?_, fun bs hs hb => ?_⟩
      · rcases hs.app_inv hg with ⟨-, h1⟩ | ⟨rfl, -, hL⟩
        · cases h1
        · obtain ⟨t₁, t₂, h1, -, h2⟩ := seqL_append.mp hL
          obtain ⟨t₃, t₄, rfl, h3, -⟩ := seqL_cons.mp h2
          simp only [List.nil_eq, List.append_eq_nil_iff] at h1
          rw [h1.2.1] at h3; exact ih.1 h3
      · rcases hs.app_inv hg with ⟨-, h1⟩ | ⟨rfl, -, hL⟩
        · simp only [List.cons.injEq, Term.app.injEq, and_true] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have hlen := hb.length_eq
          have hi : xs.length < as.length := by simp at hlen; omega
          have := (List.forall₂_iff_get.mp hb).2 xs.length hi (by simp)
          simp at this
          exact hc _ (List.getElem_mem hi) _ (.ax this h')
        · obtain ⟨t₁, t₂, h1, -, h2⟩ := seqL_append.mp hL
          obtain ⟨t₃, t₄, rfl, h3, -⟩ := seqL_cons.mp h2
          match t₁, t₃, h1, h3 with
          | [], [], _, h3 => exact ih.1 h3
          | [], [x], h1, h3 => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1; exact ih.2 bs (h1.1 ▸ h3) hb
          | [], _ :: _ :: _, h1, _ => simp at h1
          | [x], [], _, h3 => exact ih.1 h3
          | [x], _ :: _, h1, _ => simp at h1
          | _ :: _ :: _, _, h1, _ => simp at h1
    | ax h1 _ ih =>
      refine ⟨fun hs => ?_, fun bs hs hb => ?_⟩
      · obtain ⟨us, h2, h3⟩ := (hg.keep h1).1 _ hs
        cases h3; exact ih.1 h2
      · obtain ⟨us, h2, h3⟩ := (hg.keep h1).1 _ hs
        obtain ⟨cs, rfl, h3'⟩ := atI h3
        exact ih.2 cs h2 (forall₂_trans hb h3')
  exact fun u h' => (key h').2 as (.atom (.app hF)) (forall₂_refl M as)

/-- The same when no left side matches. -/
theorem SeqMod.canonicalA {E : Engine} (hE : E.Sound M) (hg : SeqMod M R h e F) (hq : SeqEq M h e) (hF : F g)
    (hsp : ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d) (hc : ∀ a ∈ as, Canonical M E a) (hm : NoMatch M g as) : Canonical M E (.app g as) :=
  hg.canonicalAC hE hq hF hsp hc fun q hq ps σ _ h1 h2 h3 h4 _ => hm q hq ps σ h1 h2 h3 h4


/-- The tests for `SeqEq`. -/
def seqEqB (M : Module) (h : Name) (e : Term) : Bool :=
  (M.eqs.all fun q => topOp q.lhs != none && topOp q.lhs != some h && !DefMaude.tEq q.lhs e) && M.ops.all fun d => d.name != h || !d.attrs.any Attr.isSpecial

theorem notSpecial {d : OpDecl} (h : d.attrs.any Attr.isSpecial = false) : ¬ IsSpecial d := by
  rintro ⟨hs, h'⟩
  rw [List.any_eq_true.mpr ⟨_, h', rfl⟩] at h; cases h

theorem seqEqB_sound (h' : seqEqB M h e = true) : SeqEq M h e := by
  simp only [seqEqB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.or_eq_true] at h'
  obtain ⟨h1, h2⟩ := h'
  refine ⟨fun q hq => (h1 q hq).1.1, fun q hq => (h1 q hq).1.2, fun q hq hl => ?_, fun d hd hn => notSpecial ((h2 d hd).resolve_left fun h => h hn)⟩
  have := (h1 q hq).2
  rw [(DefMaude.tEq_iff _ _).mpr hl] at this; cases this


end

end Maude
