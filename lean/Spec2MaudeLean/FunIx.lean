import Spec2MaudeLean.FunAt
import Spec2MaudeLean.RuleCb

/-!
# An index out of range

`Sk`: the tests under which `_[_](nil, k)` and `_[_](s, #rat(u))` (`u` such a term) are canonical, so
they are no representation of a value. `idxOut`: an index out of range leads to `_[_](nil, k)`.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true
open DefMaude Check Encode RuleTr

/-! ## The test for `FreeOp` -/

/-- `a` and `b` are in different kinds. -/
def notKindB (M : Module) (a b : Name) : Bool :=
  let K := kindSet M a 12
  kindClosedB M a K && !K.contains b

theorem notKindB_sound {M : Module} (h : notKindB M a b = true) : ¬ SameKind M a b := by
  simp only [notKindB, kindClosedB, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro hs
  exact h3 ((kind_closed (K := kindSet M a 12) (fun p hp => by have := List.all_eq_true.mp h2 p hp; simpa using this) hs).mp h1)

/-- `ex d`: the arguments never fit the declaration `d`. -/
def freeOpNB (M : Module) (g : Name) (ex : OpDecl → Bool) : Bool :=
  (M.ops.all fun d => d.name != g || (!(d.attrs.any fun a => a.isAssoc || a.isComm) && d.range != "Universal")) &&
  (M.ops.all fun d => !d.attrs.any Attr.isId ||
    (d.name != g && M.ops.all fun d' => d'.name != g || ex d' || notKindB M (baseSort d'.range) (baseSort (d.domain.headD "")))) &&
  (M.ops.all fun d => !d.attrs.any Attr.isIter || (d.name != g && !iterPrefixed d.name g)) &&
  M.mbs.all (Mb.appB fun f => f != g) && M.subsorts.all fun p => !isKind p.1 && !isKind p.2

def freeOpB (M : Module) (g : Name) (ex : OpDecl → Bool) : Bool :=
  freeOpNB M g ex && M.ops.all fun d => d.name != g || !d.attrs.any Attr.isSpecial

theorem freeOpNB_sound {M : Module} {ex : OpDecl → Bool} {P : List Term → Prop} (h : freeOpNB M g ex = true)
    (hP : ∀ as bs, List.Forall₂ (AxEq M) as bs → P as → P bs) (hx : ∀ d ∈ M.ops, ex d = true → ∀ as, P as → ¬ ArgsFit M d as) : FreeOpN M g P := by
  simp only [freeOpNB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have k1 : ∀ d ∈ M.ops, d.name = g → (∀ a ∈ d.attrs, a.isAssoc = false ∧ a.isComm = false) ∧ d.range ≠ "Universal" := by
    intro d hd hn
    have := h1 d hd
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or,
      Bool.not_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨fun a ha => by have := this.1 a ha; tauto, this.2⟩
  refine ⟨hP, fun d hd hn h => ?_, fun d hd hn h => ?_, fun d hd hn => (k1 d hd hn).2, fun d hd e he => ?_, fun d hd hi => ?_, fun q hq => ?_, fun p hp => by simpa using h5 p hp⟩
  · have := (k1 d hd hn).1 _ h; simp [Attr.isAssoc] at this
  · have := (k1 d hd hn).1 _ h; simp [Attr.isComm] at this
  · have h5 := h2 d hd
    have h6 : d.attrs.any Attr.isId = true := by
      rcases he with he | he | he <;> exact List.any_eq_true.mpr ⟨_, he, rfl⟩
    simp only [h6, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true] at h5
    refine ⟨h5.1, fun d' hd' hn as hp hf => ?_⟩
    rcases h5.2 d' hd' with (h7 | h7) | h7
    · exact (h7 hn).elim
    · exact (hx d' hd' h7 as hp hf).elim
    · exact notKindB_sound h7
  · have h5 := h3 d hd
    have h6 : d.attrs.any Attr.isIter = true := List.any_eq_true.mpr ⟨_, hi, rfl⟩
    simp only [h6, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h5
    exact ⟨h5.1, fun n => ne_iterName h5.2 n⟩
  · obtain ⟨f, as, h5, h6⟩ := Mb.appB_sound (h4 q hq)
    exact ⟨f, as, h5, by simpa using h6⟩

theorem freeOpB_sound {M : Module} {ex : OpDecl → Bool} {P : List Term → Prop} (h : freeOpB M g ex = true)
    (hP : ∀ as bs, List.Forall₂ (AxEq M) as bs → P as → P bs) (hx : ∀ d ∈ M.ops, ex d = true → ∀ as, P as → ¬ ArgsFit M d as) : FreeOp M g P := by
  rw [freeOpB, Bool.and_eq_true] at h
  refine ⟨freeOpNB_sound h.1 hP hx, fun d hd hn ⟨a, h'⟩ => ?_⟩
  have := List.all_eq_true.mp h.2 d hd
  simp only [hn, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at this
  exact absurd rfl (this _ h')

/-! ## The equations of `_[_]` and `#rat` -/

/-- A pattern that is no sequence of `SpectecTerminals`: of another kind, or below an operator with axioms. -/
def otherB (M : Module) (K : List Name) : Term → Bool
  | .var _ s => !isKind s && s != "Universal" && !K.contains s
  | .app f _ => f != "__" && !freeB M K "__" f
  | .const .. => false

/-- An equation `_[_](p, q) = ...` is for another kind, or one for sequences. -/
def idxEqB (M : Module) (K : List Name) : Term → Bool
  | .app "_[_]" [p, q] => otherB M K p || ((match p with | .app "__" [.var _ s, .var _ _] => s == RuleTr.ST | _ => false) &&
      match q with | .const .. => true | .app f _ => f != "#rat" | .var .. => false)
  | _ => false

def ratEqB : Term → Bool
  | .app "#rat" [.app f _] => f != "_[_]" && f != "__"
  | _ => false

def skTests (M : Module) (K : List Name) (e : Term) : List (String × Bool) :=
  [("K", K.contains RuleTr.STs && M.subsorts.all fun p => K.contains p.1 == K.contains p.2),
   ("free _[_]", freeB M K "__" "_[_]" && (M.ops.all fun d => d.name != "_[_]" || !d.attrs.any Attr.isSpecial) && seqEqB M "__" e), ("free #rat", freeOpB M "#rat" fun _ => false),
   ("eqs _[_]", M.eqs.all fun q => decide (topOp q.lhs ≠ some "_[_]") || idxEqB M K q.lhs),
   ("eqs #rat", M.eqs.all fun q => decide (topOp q.lhs ≠ some "#rat") || ratEqB q.lhs),
   ("down", downB M "__" e [] (downC M none 6 [RuleTr.ST]) && (downC M none 6 [RuleTr.ST]).contains RuleTr.ST && !isKind RuleTr.ST)]

def skB (M : Module) (K : List Name) (e : Term) : Bool := (skTests M K e).all (·.2)

section
variable {M : Module} {E : Engine} {R : Rep} {K : List Name}

structure Sk (M : Module) (E : Engine) (R : Rep) (K : List Name) : Prop where
  hN : Na M E R (freeB M K "__" · = true)
  hb : skB M K R.nilT = true

namespace Sk
variable (h : Sk M E R K)
include h

theorem kind {s : Name} (hs : SameKind M STs s) : s ∈ K := by
  have := h.hb
  simp only [skB, skTests, List.all_cons, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
  exact (kind_closed (K := K) (fun p hp => by have := List.all_eq_true.mp this.1.2 p hp; simpa using this) hs).mp this.1.1

theorem idxF : freeB M K "__" "_[_]" = true ∧ (∀ d ∈ M.ops, d.name = "_[_]" → ¬ IsSpecial d) ∧ SeqEq M "__" R.nilT := by
  have hb := h.hb
  simp only [skB, skTests, List.all_cons, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hb
  exact ⟨hb.2.1.1.1, fun d hd hn => notSpecial ((hb.2.1.1.2 d hd).resolve_left fun h => h hn), seqEqB_sound hb.2.1.2⟩

theorem freeR : FreeOp M "#rat" fun _ => True := by
  have hb := h.hb
  simp only [skB, skTests, List.all_cons, Bool.and_eq_true] at hb
  exact freeOpB_sound hb.2.2.1 (fun _ _ _ _ => trivial) (fun _ _ h => by cases h)

/-- The pattern `p` of an equation does not match a sequence. -/
theorem other {p a : Term} {σ : Subst} (hp : otherB M K p = true) (hσ : SubstOk M σ) (hv : ∀ x ∈ p.vars, x ∈ σ.map Prod.fst)
    (hs : Seq M STs "__" R.nilT (freeB M K "__" · = true) a ts) (he : AxEq M (p.subst σ) a) : False := by
  obtain ⟨us, h1, -⟩ := (h.hN.sm.keep he).2 ts hs
  cases p with
  | var X s =>
    simp only [otherB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_false_iff_not] at hp
    obtain ⟨t, h2⟩ := sig_mem.mp (hv (X, s) (by simp [Term.vars]))
    have h3 : Term.subst σ (.var X s) = t := by simp [Term.subst, h2]
    rw [h3] at h1
    exact hp.2 (h.kind (h.hN.sm.fits (hσ _ _ _ (lookup_mem2 h2)) h1 hp.1.1 hp.1.2))
  | app f as =>
    simp only [otherB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hp
    simp only [Term.subst] at h1
    rcases h1.app_inv h.hN.sm with ⟨h2, -⟩ | ⟨h2, -⟩
    · rw [hp.2] at h2; cases h2
    · exact hp.1 h2
  | const => cases hp
where
  lookup_mem2 {σ : Subst} {X s : Name} {t : Term} (h : σ.lookup X s = some t) : ((X, s), t) ∈ σ := by
    induction σ with
    | nil => simp [Subst.lookup] at h
    | cons p σ ih =>
      obtain ⟨⟨Y, r⟩, u⟩ := p
      simp only [Subst.lookup] at h
      split at h
      · rename_i h1; cases h; obtain ⟨rfl, rfl⟩ := h1; exact .head _
      · exact .tail _ (ih h)

theorem lhsI {q : Stmt} (hq : q ∈ M.eqs) (ht : topOp q.lhs = some "_[_]") : idxEqB M K q.lhs = true := by
  have hb := h.hb
  simp only [skB, skTests, List.all_cons, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  exact (hb.2.2.2.1 q hq).resolve_left fun h => h ht

theorem lhsR {q : Stmt} (hq : q ∈ M.eqs) (ht : topOp q.lhs = some "#rat") : ratEqB q.lhs = true := by
  have hb := h.hb
  simp only [skB, skTests, List.all_cons, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  exact (hb.2.2.2.2.1 q hq).resolve_left fun h => h ht

/-- `_[_](a, b)` with a sequence `a` is canonical if `a` is empty or `b` is a stuck number. -/
theorem canI (ha : Seq M STs "__" R.nilT (freeB M K "__" · = true) a ts) (hc : Canonical M E a) (hd : Canonical M E b)
    (hx : ts = [] ∨ ∃ c, b = .app "#rat" [c]) : Canonical M E (.app "_[_]" [a, b]) := by
  have hdn : DownOk M "__" R.nilT (· ∈ ([] : List Name)) (· ∈ downC M none 6 [RuleTr.ST]) ∧ RuleTr.ST ∈ downC M none 6 [RuleTr.ST] ∧ isKind RuleTr.ST = false := by
    have hb := h.hb
    simp only [skB, skTests, List.all_cons, List.all_nil, Bool.and_eq_true] at hb
    have := hb.2.2.2.2.2.1
    simp only [List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨downB_sound this.1.1, this.1.2, this.2⟩
  obtain ⟨f1, f2, f3⟩ := h.idxF
  refine h.hN.sm.canonicalA h.hN.hE f3 f1 f2 (by simp [hc, hd]) ?_
  · intro q hq ps σ hl hσ hv hm
    have h1 := h.lhsI hq (by rw [hl]; rfl)
    rw [hl] at h1 hv
    unfold idxEqB at h1
    split at h1
    · rename_i p r he
      simp only [Term.app.injEq, true_and] at he; subst he
      simp only [Term.substs] at hm
      cases hm with
      | cons h2 h3 =>
        cases h3 with
        | cons h3 _ =>
          rcases (Bool.or_eq_true _ _).mp h1 with h1 | h1
          · exact h.other h1 hσ (fun x hx => (hv x).mpr (by simp [Term.vars, Term.varsL, hx])) ha h2
          · simp only [Bool.and_eq_true] at h1
            obtain ⟨h4, h5⟩ := h1
            rcases hx with rfl | ⟨c, rfl⟩
            · split at h4
              · rename_i X s Y s'
                simp only [beq_iff_eq] at h4; subst h4
                obtain ⟨us, h6, h7⟩ := (h.hN.sm.keep h2).2 [] ha
                have : us = [] := by cases h7; rfl
                subst this
                simp only [Term.subst, Term.substs] at h6
                rcases h6.app_inv h.hN.sm with ⟨-, h8⟩ | ⟨-, -, h8⟩
                · cases h8
                · obtain ⟨t1, t2, h9, h10, -⟩ := seqL_cons.mp h8
                  have : t1 = [] := by simpa using (List.append_eq_nil_iff.mp h9.symm).1
                  subst this
                  obtain ⟨t, h11⟩ := sig_mem.mp ((hv (X, RuleTr.ST)).mpr (by simp [Term.vars, Term.varsL]))
                  rw [h11] at h10
                  have := (h.hN.sm.down hdn.1 ((hσ _ _ _ (other.lookup_mem2 h11)).inv hdn.2.2 (by decide)) _ h10).2 hdn.2.1
                  simp at this
              · cases h4
            · obtain ⟨cs, h6, -⟩ := (h.freeR.axEq h3).2 _ rfl trivial
              split at h5
              · simp [Term.subst] at h6
              · simp only [Term.subst, Term.app.injEq] at h6; simp [h6.1] at h5
              · cases h5
    · cases h1

/-- `#rat(u)` is canonical for a stuck element `u`. -/
theorem canR (ha : Seq M STs "__" R.nilT (freeB M K "__" · = true) a ts) (hc : Canonical M E (.app "_[_]" [a, b])) :
    Canonical M E (.app "#rat" [.app "_[_]" [a, b]]) := by
  refine h.freeR.canonical h.hN.hE h.hN.hf.eqRooted ?_ trivial (by simpa using hc) ?_
  · intro q hq ht
    have := h.lhsR hq ht
    unfold ratEqB at this; split at this
    · rename_i hl; exact ⟨_, hl⟩
    · cases this
  · intro q hq ps σ hl hσ hv hm
    have h1 := h.lhsR hq (by rw [hl]; rfl)
    rw [hl] at h1
    unfold ratEqB at h1
    split at h1
    · rename_i f as he
      simp only [Term.app.injEq, true_and] at he; subst he
      simp only [Term.substs, Term.subst] at hm
      cases hm with
      | cons h2 _ =>
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
        obtain ⟨us, h6, -⟩ := (h.hN.sm.keep h2).2 _ (.atom (.app h.idxF.1))
        rcases h6.app_inv h.hN.sm with ⟨-, h7⟩ | ⟨h7, -⟩
        · obtain ⟨us', h8, h9⟩ := (h.hN.sm.keep h2).1 _ h6
          subst h7
          have h10 := h8.atom_inv h.hN.sm (.app h.idxF.1)
          subst h10
          cases h9 with
          | cons h9 _ => cases h9; exact h1.1 rfl
        · exact h1.2 h7
    · cases h1

end Sk

/-- An index out of range. -/
theorem Na.idxOut {F : Name → Prop} (hN : Na M E R F) : ∀ (ts : List Term) (i : ℕ), ts.length ≤ i → (∀ u ∈ ts, HasSort M u RuleTr.ST) →
    ∃ k, EqStar M E (.app "_[_]" [seqOf "__" R.nilT ts, natLit i]) (.app "_[_]" [R.nilT, natLit k])
  | [], i, _, _ => ⟨i, .ax .refl⟩
  | t :: ts, i, hi, h => by
    have ht := h t (by simp)
    have hts := hN.sm.seqSort (ts := ts) fun u hu => HasSort.up (h u (by simp [hu])) hN.up
    have hc := hN.consAx (ts := ts) (ht.up hN.up) fun u hu => HasSort.up (h u (by simp [hu])) hN.up
    match i with
    | 0 => simp at hi
    | i + 1 =>
      obtain ⟨k, hk⟩ := hN.idxOut ts i (by simpa using hi) fun u hu => h u (by simp [hu])
      refine ⟨k, eqTop1 (hN.mem_eq (st := eIdx1) (by simp)) [(("T", "SpectecTerminal"), t), (("TS", "SpectecTerminals"), seqOf "__" R.nilT ts), (("N", "Nat"), natLit i)]
        (substOk_cons ht (hN.nk (by simp)) (by decide) (substOk_cons hts (hN.nk (by simp)) (by decide)
          (substOk_cons (hN.natS i) (hN.nk (by simp)) (by decide) substOk_nil))) ?_ ?_ ?_⟩
      · intro x; simp [Term.vars, Term.varsL, vT, vTS, vN]
      · simp [Term.subst, Term.substs, vT, vTS, vN, Subst.lookup]
        exact axEq_two hc (hN.sLit i)
      · simp [Term.subst, Term.substs, vT, vTS, vN, Subst.lookup]
        exact hk

end

end Maude
