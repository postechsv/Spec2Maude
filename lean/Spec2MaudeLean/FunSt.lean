import Spec2MaudeLean.FunIx

/-!
# Stuck terms (step H7 of `PLAN.md`)

An index out of range leaves a term such as `_[_](nil, k)`. The operators that read and update
(`rdOps`) are declared with kinds, so such a term has no sort (`bad_sort`). Every equation of these
operators asks for sorted arguments or other heads (`stB`). So the operators applied to a stuck term are
stuck again (`St.arg₁`, `St.arg₃`, `St.idx`). `SeqMod.canonicalL`, `SemiOp.canonical`: a stuck term stays in a sequence
and below `S ; F`.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true
open DefMaude Check Encode RuleTr

/-! ## Sequences and `S ; F` with canonical parts -/

section
variable {M : Module} {E : Engine} {R h g : Name} {e : Term} {F : Name → Prop}

theorem atEq_canon (h' : AtEq M F t u) (hc : Canonical M E t) : Canonical M E u := by
  cases h' with
  | app hf h => exact fun v hs => hc v (.ax (axEq_app h) hs)
  | const => exact hc

theorem forall₂_canon {ts us : List Term} (h' : List.Forall₂ (AtEq M F) ts us) (hc : ∀ t ∈ ts, Canonical M E t) : ∀ t ∈ us, Canonical M E t := by
  induction h' with
  | nil => simp
  | cons h _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    exacts [atEq_canon h (hc _ (by simp)), ih (fun t ht => hc t (by simp [ht])) t ht]

theorem SeqMod.lhs_atom (hg : SeqMod M R h e F) (hq : SeqEq M h e) {q : Stmt} (hm : q ∈ M.eqs) {σ : Subst} {ts : List Term}
    (hs : Seq M R h e F (q.lhs.subst σ) ts) : Atom M R e F (q.lhs.subst σ) := by
  have h1 := hq.root _ hm
  have h2 := hq.cat _ hm
  have h3 := hq.unit _ hm
  cases hl : q.lhs with
  | var => rw [hl] at h1; simp [topOp] at h1
  | const c s =>
    rw [hl] at hs h3
    simp only [Term.subst] at hs ⊢
    generalize ht : Term.const c s = t at hs
    cases hs with
    | unit => exact absurd ht h3
    | atom ha => exact ha
    | app => cases ht
  | app f ps =>
    rw [hl] at hs h2
    simp only [Term.subst] at hs ⊢
    rcases hs.app_inv hg with ⟨h4, -⟩ | ⟨rfl, -⟩
    · exact .app h4
    · simp [topOp] at h2

/-- A sequence of canonical elements is canonical. -/
theorem SeqMod.canonicalL (hE : E.Sound M) (hg : SeqMod M R h e F) (hq : SeqEq M h e) (hs : Seq M R h e F t ts) (hc : ∀ a ∈ ts, Canonical M E a) :
    Canonical M E t := by
  have key : ∀ {t u}, EqStep M E t u → ∀ ts, Seq M R h e F t ts → (∀ a ∈ ts, Canonical M E a) → False := by
    intro t u h'
    induction h' with
    | @top t u h' =>
      intro ts hs hc
      have h0 := h'
      cases h' with
      | ordinary he _ hmt _ =>
        obtain ⟨us, h1, h2⟩ := (hg.keep hmt.2).2 _ hs
        have hc' := forall₂_canon h2 hc
        obtain rfl := h1.atom_inv hg (hg.lhs_atom hq he h1)
        cases h2 with
        | cons h2 h2' => cases h2'; exact hc _ (by simp) _ (.ax h2.axEq (.ax hmt.2 (.top h0)))
      | @owise _ f _ as' _ _ he _ htop _ _ _ _ _ =>
        have hfh : f ≠ h := fun h' => hq.cat _ he (h' ▸ htop)
        rcases hs.app_inv hg with ⟨-, h1⟩ | ⟨h1, -⟩
        · subst h1; exact hc _ (by simp) _ (.top h0)
        · exact hfh h1
    | builtin h' =>
      intro ts hs hc
      obtain ⟨f, cs, d, rfl, hd, hn, hs', -⟩ := hE.builtin_special h'
      rcases hs.app_inv hg with ⟨-, h1⟩ | ⟨h1, -⟩
      · subst h1; exact hc _ (by simp) _ (.builtin h')
      · exact hq.spec d hd (hn.trans h1) hs'
    | @cong a b f xs ys h' ih =>
      intro ts hs hc
      rcases hs.app_inv hg with ⟨-, h1⟩ | ⟨rfl, -, hL⟩
      · subst h1; exact hc _ (List.mem_singleton.mpr rfl) _ (.cong h')
      · obtain ⟨t₁, t₂, rfl, -, h2⟩ := seqL_append.mp hL
        obtain ⟨t₃, t₄, rfl, h3, -⟩ := seqL_cons.mp h2
        exact ih _ h3 fun a ha => hc a (by simp [ha])
    | ax h1 _ ih =>
      intro ts hs hc
      obtain ⟨us, h2, h3⟩ := (hg.keep h1).1 _ hs
      exact ih _ h2 (forall₂_canon h3 hc)
  exact fun u h' => key h' ts hs hc

/-- `g(as)` with canonical arguments in the kind of the sequences, where `g` has no equations. -/
theorem SemiOp.canonical (hE : E.Sound M) (hs : SemiOp M R h g) (hg : SeqMod M R h e F) (hq : SeqEq M h e) (hne : ∀ q ∈ M.eqs, topOp q.lhs ≠ some g)
    (hsp : ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d) (hP : ∀ a ∈ as, OnlyK M R a) (hc : ∀ a ∈ as, Canonical M E a) : Canonical M E (.app g as) := by
  have key : ∀ {t u}, EqStep M E t u → ¬ UnitT M R h e F t ∧ ∀ bs, Sol M R h e F g t bs → List.Forall₂ (AxEq M) as bs → False := by
    intro t u h'
    refine ⟨fun hu => hg.canonicalL hE hq hu (by simp) _ h', ?_⟩
    induction h' with
    | top h' =>
      intro bs hS hb
      cases h' with
      | ordinary he _ hmt _ =>
        obtain ⟨cs, h1, -⟩ := (hs.keep hg hmt.2).2 _ hS
        have h2 := hq.root _ he
        have h3 := hq.cat _ he
        have h4 := hne _ he
        generalize hl : Stmt.lhs _ = l at h1 h2 h3 h4
        cases l with
        | var => simp [topOp] at h2
        | const => cases h1
        | app f ps =>
          simp only [Term.subst] at h1
          rcases h1.app_inv hg with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · simp [topOp] at h4
          · simp [topOp] at h3
      | @owise _ f _ as' _ _ he _ htop _ _ _ _ _ =>
        rcases hS.app_inv hg with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hne _ he htop
        · exact hq.cat _ he htop
    | builtin h' =>
      intro bs hS _
      obtain ⟨f, cs, d, rfl, hd, hn, hs', -⟩ := hE.builtin_special h'
      rcases hS.app_inv hg with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hsp d hd (hn.trans h1) hs'
      · exact hq.spec d hd (hn.trans h1) hs'
    | @cong a b f xs ys h' ih =>
      intro bs hS hb
      rcases hS.app_inv hg with ⟨-, rfl, -⟩ | ⟨rfl, -, hL⟩
      · have hlen := hb.length_eq
        have hi : xs.length < as.length := by simp at hlen; omega
        have := (List.forall₂_iff_get.mp hb).2 xs.length hi (by simp)
        simp at this
        exact hc _ (List.getElem_mem hi) _ (.ax this h')
      · have hun : ¬ UnitT M R _ e F a := fun hu => hg.canonicalL hE hq hu (by simp) _ h'
        rcases solL_append.mp hL with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hun (h2 _ (by simp))
        · rcases solL_cons.mp h2 with ⟨h2, -⟩ | ⟨h2, -⟩
          · exact ih _ h2 hb
          · exact hun h2
    | ax h1 _ ih =>
      intro bs hS hb
      obtain ⟨cs, h2, h3⟩ := (hs.keep hg h1).1 _ hS
      exact ih cs h2 (forall₂_trans hb h3)
  exact fun u h' => (key h').2 as (.app hP) (forall₂_refl M as)

end

/-! ## Stuck terms have no sort -/

/-- The operators that read and update records and lists. -/
def rdOps : List Name := ["_[_]", "_._", "_[_=_]", "_[._=_]"]

section
variable {M : Module} {E : Engine} {R : Rep} {K : List Name}

/-- A term of a reading or updating operator, applied to a sequence. -/
def Bad (M : Module) (R : Rep) (K : List Name) (u : Term) : Prop :=
  ∃ g ∈ rdOps, ∃ a rest ts, u = .app g (a :: rest) ∧ Seq M STs "__" R.nilT (freeB M K "__" · = true) a ts

/-- `t` is a stuck term. -/
structure Stuck (M : Module) (E : Engine) (R : Rep) (K : List Name) (t : Term) : Prop where
  bad : Bad M R K t
  can : Canonical M E t

/-- The pattern `p` matches no stuck term. -/
def stPat (M : Module) (K : List Name) : Term → Bool
  | .var _ s => !isKind s && s != "Universal"
  | .app "__" [.var _ s, .var _ _] => s == RuleTr.ST
  | .app f _ => f != "__" && !(freeB M K "__" f && rdOps.contains f)
  | .const .. => false

/-- An equation for one of `rdOps`. -/
def stuckEq (M : Module) (K : List Name) : Term → Bool
  | .app g (p :: rest) => !rdOps.contains g || (stPat M K p && match rest with
      | [] => false
      | [q] => g != "_[_=_]" && g != "_[._=_]"
      | q :: r :: _ => (match r with | .var _ s => !isKind s && s != "Universal" | _ => false) &&
          (g != "_[_=_]" || ((match p with | .app "__" [.var _ s, .var _ _] => s == RuleTr.ST | _ => false) &&
            match q with | .const .. => true | .app f _ => f != "#rat" | .var .. => false)))
  | .app g [] | .const g _ => !rdOps.contains g
  | .var .. => false

def stTests (M : Module) (K : List Name) (_e : Term) : List (String × Bool) :=
  [("ops", rdOps.all fun g => freeB M K "__" g && M.ops.all fun d => d.name != g || (!d.attrs.any Attr.isSpecial &&
      (isKind d.range || match d.domain with | s :: _ => !isKind s && s != "Universal" && !K.contains s | [] => false))),
   ("eqs", M.eqs.all fun q => stuckEq M K q.lhs)]

def stB (M : Module) (K : List Name) (e : Term) : Bool := (stTests M K e).all (·.2)

structure StM (M : Module) (E : Engine) (R : Rep) (K : List Name) : Prop where
  sk : Sk M E R K
  hb : stB M K R.nilT = true

namespace StM
variable (h : StM M E R K)
include h

theorem op {g : Name} (hg : g ∈ rdOps) : freeB M K "__" g = true ∧ ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d ∧
    (isKind d.range = true ∨ ∃ s rest, d.domain = s :: rest ∧ isKind s = false ∧ s ≠ "Universal" ∧ s ∉ K) := by
  have hb := h.hb
  simp only [stB, stTests, List.all_cons, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hb
  obtain ⟨h1, h2⟩ := hb.1 g hg
  refine ⟨h1, fun d hd hn => ?_⟩
  obtain ⟨h3, h4⟩ := (h2 d hd).resolve_left fun h => h hn
  refine ⟨notSpecial h3, h4.imp id fun h5 => ?_⟩
  split at h5
  · rename_i s rest hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_false_iff_not] at h5
    exact ⟨s, rest, hs, h5.1.1, h5.1.2, h5.2⟩
  · cases h5

theorem eq {q : Stmt} (hq : q ∈ M.eqs) : stuckEq M K q.lhs = true := by
  have hb := h.hb
  simp only [stB, stTests, List.all_cons, List.all_nil, Bool.and_eq_true, List.all_eq_true] at hb
  exact hb.2.1 q hq

theorem bad_ax (hx : AtEq M (freeB M K "__" · = true) u v) (hu : Bad M R K u) : Bad M R K v := by
  obtain ⟨g, hg, a, rest, ts, rfl, hs⟩ := hu
  cases hx with
  | app _ hx =>
    cases hx with
    | cons h1 _ =>
      obtain ⟨us, h2, -⟩ := (h.sk.hN.sm.keep h1).1 _ hs
      exact ⟨g, hg, _, _, us, rfl, h2⟩

mutual
/-- A sequence with a stuck element has only a kind. -/
theorem bad_sort : HasSort M t s → isKind s = false → ∀ ts, Seq M STs "__" R.nilT (freeB M K "__" · = true) t ts → ∀ u ∈ ts, ¬ Bad M R K u
  | .const, _, ts, hs => by
    intro u hu ⟨g, hg, a, rest, ts', h1, h2⟩
    subst h1
    generalize ht : Term.const _ _ = t at hs
    cases hs with
    | unit => simp at hu
    | atom ha => subst ht; simp at hu
    | app => cases ht
  | .app (d := d) (as := as) hd hn hl hfit _, hk, ts, hs => by
    have hg := h.sk.hN.sm
    rcases hs.app_inv hg with ⟨h1, rfl⟩ | ⟨hfh, hl', hL⟩
    · intro u hu ⟨g, hgr, a, rest, ts', h2, h3⟩
      obtain rfl := List.mem_singleton.mp hu
      cases h2
      obtain ⟨-, h4⟩ := (h.op hgr).2 d hd hn
      rcases h4 with h4 | ⟨s, rest', h4, h5, h6, h7⟩
      · rw [h4] at hk; cases hk
      · have := hg.fits (hfit 0 a s (by simp) (by simp [h4])) h3 h5 h6
        exact h7 (h.sk.kind this)
    · refine seqL_all hL fun i hi us hus => ?_
      have hi' : i < d.domain.length := hl ▸ hi
      obtain ⟨h2, h3, -⟩ := (hg.hsorts _ hd (hn.trans hfh)).2 _ (List.getElem_mem hi')
      exact bad_fits (hfit i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')) h2 h3 us hus
  | .poly hd hn _ _ _ hr, _, ts, hs => by
    have hg := h.sk.hN.sm
    rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd hr (hg.free _ hd (hn ▸ h1)).2.2.2.1
    · exact absurd hr (hg.hsorts _ hd (hn.trans h1)).1
  | .sub h' hs', _, ts, hs => bad_sort h' (h.sk.hN.sm.nk _ hs').1 ts hs
  | .mb hq _, _, ts, hs => by
    have hg := h.sk.hN.sm
    obtain ⟨f, as, ht, h1, h2⟩ := hg.mbs _ hq
    rw [ht] at hs
    rcases hs.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    · exact absurd h' h1
    · exact absurd h' h2
  | .ax h' h'', hk, ts, hs => by
    obtain ⟨us, h1, h2⟩ := (h.sk.hN.sm.keep h').1 _ hs
    intro u hu hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have h3 := List.forall₂_iff_get.mp h2
    exact bad_sort h'' hk us h1 _ (List.getElem_mem (h2.length_eq ▸ hi)) (h.bad_ax (h3.2 i hi (h2.length_eq ▸ hi)) hb)
theorem bad_fits : Fits M t s → isKind s = false → s ≠ "Universal" → ∀ ts, Seq M STs "__" R.nilT (freeB M K "__" · = true) t ts → ∀ u ∈ ts, ¬ Bad M R K u
  | .sort _ _ h', hk, _, ts, hs => bad_sort h' hk ts hs
  | .kind hk _ _ _, h1, _, _, _ => by simp [h1] at hk
  | .universal, _, h2, _, _ => (h2 rfl).elim
end

theorem bad_atom {t : Term} (hb : Bad M R K t) : Maude.Atom M STs R.nilT (freeB M K "__" · = true) t := by
  obtain ⟨g, hg, a, rest, ts, rfl, -⟩ := hb; exact .app (h.op hg).1

theorem bad_seq {t : Term} (hb : Bad M R K t) : Seq M STs "__" R.nilT (freeB M K "__" · = true) t [t] := .atom (h.bad_atom hb)

theorem var_none {X s : Name} {σ : Subst} {t : Term} {ts : List Term} (hσ : SubstOk M σ) (hv : (X, s) ∈ σ.map Prod.fst) (hk : isKind s = false) (hU : s ≠ "Universal")
    (hs : Seq M STs "__" R.nilT (freeB M K "__" · = true) t ts) (hu : u ∈ ts) (hb : Bad M R K u) (hx : AxEq M (Term.subst σ (.var X s)) t) : False := by
  obtain ⟨a, h1⟩ := sig_mem.mp hv
  have h2 : Term.subst σ (.var X s) = a := by simp [Term.subst, h1]
  rw [h2] at hx
  obtain ⟨us, h3, h4⟩ := (h.sk.hN.sm.keep hx).2 _ hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have h5 := List.forall₂_iff_get.mp h4
  exact h.bad_fits (hσ _ _ _ (Sk.other.lookup_mem2 h1)) hk hU us h3 _ (List.getElem_mem (h4.length_eq ▸ hi)) (h.bad_ax (h5.2 i hi (h4.length_eq ▸ hi)) hb)

theorem stK : isKind RuleTr.ST = false := by
  have hb := h.sk.hb
  simp only [skB, skTests, List.all_cons, List.all_nil, Bool.and_eq_true] at hb
  have := hb.2.2.2.2.2.1
  simp only [List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact this.2

/-- The pattern `T TS` does not match a sequence without elements. -/
theorem cons_nil {X Y s' : Name} {σ : Subst} (hσ : SubstOk M σ) (hv : (X, RuleTr.ST) ∈ σ.map Prod.fst)
    (hs : Seq M STs "__" R.nilT (freeB M K "__" · = true) (.app "__" [Term.subst σ (.var X RuleTr.ST), Term.subst σ (.var Y s')]) us) :
    ∃ v vs, us = v :: vs ∧ Seq M STs "__" R.nilT (freeB M K "__" · = true) (Term.subst σ (.var X RuleTr.ST)) [v] := by
  have hdn : DownOk M "__" R.nilT (· ∈ ([] : List Name)) (· ∈ downC M none 6 [RuleTr.ST]) ∧ RuleTr.ST ∈ downC M none 6 [RuleTr.ST] ∧ isKind RuleTr.ST = false := by
    have hb := h.sk.hb
    simp only [skB, skTests, List.all_cons, List.all_nil, Bool.and_eq_true] at hb
    have := hb.2.2.2.2.2.1
    simp only [List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨downB_sound this.1.1, this.1.2, this.2⟩
  rcases hs.app_inv h.sk.hN.sm with ⟨h1, -⟩ | ⟨-, -, h1⟩
  · exact absurd h1 h.sk.hN.sm.fh
  · obtain ⟨t1, t2, rfl, h2, -⟩ := seqL_cons.mp h1
    obtain ⟨t, h3⟩ := sig_mem.mp hv
    have h4 : Term.subst σ (.var X RuleTr.ST) = t := by simp [Term.subst, h3]
    have h5 := (h.sk.hN.sm.down hdn.1 ((hσ _ _ _ (Sk.other.lookup_mem2 h3)).inv hdn.2.2 (by decide)) _ (h4 ▸ h2)).2 hdn.2.1
    match t1, h5 with
    | [v], _ => exact ⟨v, t2, rfl, h2⟩

/-- A pattern for the first argument matches no stuck term. -/
theorem pat_none {p t : Term} {σ : Subst} (hp : stPat M K p = true) (hσ : SubstOk M σ) (hv : ∀ x ∈ p.vars, x ∈ σ.map Prod.fst) (hb : Bad M R K t)
    (hx : AxEq M (p.subst σ) t) : False := by
  have hg := h.sk.hN.sm
  have hs := h.bad_seq hb
  obtain ⟨us, h1, h2⟩ := (hg.keep hx).2 _ hs
  have h3 : ∃ v, us = [v] ∧ Bad M R K v := by
    cases h2 with | cons h2 h3 => cases h3; exact ⟨_, rfl, h.bad_ax h2 hb⟩
  obtain ⟨v, rfl, hbv⟩ := h3
  unfold stPat at hp
  split at hp
  · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hp
    exact h.var_none hσ (hv _ (by simp [Term.vars])) hp.1 hp.2 hs (by simp) hb hx
  · rename_i X s Y s'
    simp only [beq_iff_eq] at hp; subst hp
    simp only [Term.subst, Term.substs] at h1
    obtain ⟨w, vs, h4, h5⟩ := h.cons_nil (Y := Y) (s' := s') hσ (hv (X, RuleTr.ST) (by simp [Term.vars, Term.varsL])) (by simpa [Term.subst] using h1)
    simp only [List.cons.injEq] at h4
    obtain ⟨rfl, -⟩ := h4
    exact h.var_none hσ (hv (X, RuleTr.ST) (by simp [Term.vars, Term.varsL])) h.stK (by decide) h5 (by simp) hbv .refl
  · rename_i f as _
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at hp
    simp only [Term.subst] at h1
    rcases h1.app_inv hg with ⟨h4, h5⟩ | ⟨h4, -⟩
    · simp only [List.cons.injEq, and_true] at h5
      obtain ⟨g, hgr, a, rest, ts, h6, -⟩ := hbv
      rw [h6] at h5; simp only [Term.app.injEq] at h5
      rcases hp.2 with h7 | h7
      · rw [h4] at h7; cases h7
      · rw [← h5.1] at h7; simp [hgr] at h7
    · exact hp.1 h4
  · cases hp

theorem headEq {g : Name} {a : Term} {rest : List Term} (hg : g ∈ rdOps) {q : Stmt} (hq : q ∈ M.eqs) {ps : List Term} (hl : q.lhs = .app g ps)
    (hm : List.Forall₂ (AxEq M) (Term.substs σ ps) (a :: rest)) : ∃ p qs, ps = p :: qs ∧ stPat M K p = true ∧ AxEq M (p.subst σ) a ∧
      List.Forall₂ (AxEq M) (Term.substs σ qs) rest ∧ stuckEq M K (.app g (p :: qs)) = true := by
  have h1 := h.eq hq
  rw [hl] at h1
  cases ps with
  | nil => simp [Term.substs] at hm
  | cons p qs =>
    simp only [Term.substs] at hm
    cases hm with
    | cons h2 h3 =>
      refine ⟨p, qs, rfl, ?_, h2, h3, h1⟩
      simp only [stuckEq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h1
      exact (h1.resolve_left (by simp [hg])).1

theorem bad_app {g : Name} (hg : g ∈ rdOps) {a : Term} {rest ts : List Term} (hs : Seq M STs "__" R.nilT (freeB M K "__" · = true) a ts) :
    Bad M R K (.app g (a :: rest)) := ⟨g, hg, a, rest, ts, rfl, hs⟩

theorem canon {g : Name} (hg : g ∈ rdOps) {as : List Term} (hc : ∀ a ∈ as, Canonical M E a) (hm : NoMatch M g as) : Canonical M E (.app g as) :=
  h.sk.hN.sm.canonicalA h.sk.hN.hE h.sk.idxF.2.2 (h.op hg).1 (fun d hd hn => ((h.op hg).2 d hd hn).1) hc hm

/-- The first argument is stuck. -/
theorem arg₁ {g : Name} (hg : g ∈ rdOps) {a : Term} {rest : List Term} (ha : Stuck M E R K a) (hc : ∀ b ∈ rest, Canonical M E b) :
    Stuck M E R K (.app g (a :: rest)) := by
  refine ⟨h.bad_app hg (h.bad_seq ha.bad), h.canon hg (List.forall_mem_cons.mpr ⟨ha.can, hc⟩) fun q hq ps σ hl hσ hv hm => ?_⟩
  obtain ⟨p, qs, rfl, h1, h2, -⟩ := h.headEq hg hq hl hm
  exact h.pat_none h1 hσ (fun x hx => (hv x).mpr (by rw [hl]; simp [Term.vars, Term.varsL, hx])) ha.bad h2

/-- The new value (the third argument) has a stuck element. -/
theorem arg₃ {g : Name} (hg : g = "_[_=_]" ∨ g = "_[._=_]") {a b c : Term} {ts cs : List Term} (hs : Seq M STs "__" R.nilT (freeB M K "__" · = true) a ts)
    (ha : Canonical M E a) (hb : Canonical M E b) (hc : Canonical M E c) (hsc : Seq M STs "__" R.nilT (freeB M K "__" · = true) c cs) (hu : u ∈ cs) (hbu : Bad M R K u) :
    Stuck M E R K (.app g [a, b, c]) := by
  have hg' : g ∈ rdOps := by rcases hg with rfl | rfl <;> simp [rdOps]
  refine ⟨h.bad_app hg' hs, h.canon hg' (by simp [ha, hb, hc]) fun q hq ps σ hl hσ hv hm => ?_⟩
  obtain ⟨p, qs, rfl, -, -, h3, h4⟩ := h.headEq hg' hq hl hm
  match qs, h3 with
  | [_, r], .cons _ (.cons h5 .nil) =>
    simp only [stuckEq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h4
    have h6 := (h4.resolve_left (by simp [hg'])).2.1
    split at h6
    · rename_i X s
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h6
      exact h.var_none hσ ((hv (X, s)).mpr (by rw [hl]; simp [Term.vars, Term.varsL])) h6.1 h6.2 hsc hu hbu h5
    · cases h6

/-- An update out of range, or at a stuck index. -/
theorem idx {a b c : Term} {ts : List Term} (hs : Seq M STs "__" R.nilT (freeB M K "__" · = true) a ts) (ha : Canonical M E a) (hb : Canonical M E b) (hc : Canonical M E c)
    (hx : ts = [] ∨ ∃ d, b = .app "#rat" [d]) : Stuck M E R K (.app "_[_=_]" [a, b, c]) := by
  have hg' : "_[_=_]" ∈ rdOps := by simp [rdOps]
  refine ⟨h.bad_app hg' hs, h.canon hg' (by simp [ha, hb, hc]) fun q hq ps σ hl hσ hv hm => ?_⟩
  obtain ⟨p, qs, rfl, -, h2, h3, h4⟩ := h.headEq hg' hq hl hm
  match qs, h3 with
  | [r, _], .cons h5 (.cons _ .nil) =>
    simp only [stuckEq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h4
    have h6 := ((h4.resolve_left (by simp [rdOps])).2.2).resolve_left (by simp)
    rcases hx with rfl | ⟨d, rfl⟩
    · have h7 := h6.1
      split at h7
      · rename_i X s Y s'
        simp only [beq_iff_eq] at h7; subst h7
        obtain ⟨us, h8, h9⟩ := (h.sk.hN.sm.keep h2).2 _ hs
        cases h9
        simp only [Term.subst, Term.substs] at h8
        obtain ⟨w, vs, h10, -⟩ := h.cons_nil (Y := Y) (s' := s') hσ ((hv (X, RuleTr.ST)).mpr (by rw [hl]; simp [Term.vars, Term.varsL])) (by simpa [Term.subst] using h8)
        cases h10
      · cases h7
    · obtain ⟨cs, h8, -⟩ := (h.sk.freeR.axEq h5).2 _ rfl trivial
      have h7 := h6.2
      split at h7
      · simp [Term.subst] at h8
      · simp only [Term.subst, Term.app.injEq] at h8; simp [h8.1] at h7
      · cases h7

end StM

end

end Maude
