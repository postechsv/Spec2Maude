import Spec2MaudeLean.RuleSo

/-!
# Evaluation of the functions in rule conditions (step 13 of `PLAN.md`)

The translator's `size`, `_[_]`, `#rat` and the prelude's `_or_`, by the equations of the
module (`naB`); `_<_`, `_=/=_`, `sd`, ... by `Hooks`.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true
open DefMaude Check

def mkEq (l r : Term) : Stmt := { lhs := l, rhs := r, cond := [], attrs := [] }

def stEq (a b : Stmt) : Bool := tEq a.lhs b.lhs && tEq a.rhs b.rhs && a.cond.isEmpty && b.cond.isEmpty && a.attrs.isEmpty && b.attrs.isEmpty

theorem stEq_eq (h : stEq a b = true) : a = b := by
  simp only [stEq, Bool.and_eq_true, tEq_iff, List.isEmpty_iff] at h
  cases a; cases b; simp_all

def hasEq (M : Module) (st : Stmt) : Bool := M.eqs.any (stEq st)

theorem hasEq_mem (h : hasEq M st = true) : st ∈ M.eqs := by
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  exact stEq_eq h ▸ hq

section Eqs
def vE : Term := .var "E" "SpectecTerminal"
def vL : Term := .var "L" "SpectecTerminals"
def vC : Term := .var "C" "Nat"
def vT : Term := .var "T" "SpectecTerminal"
def vTS : Term := .var "TS" "SpectecTerminals"
def vN : Term := .var "N" "Nat"
def vA : Term := .var "A" "Bool"
def vB : Term := .var "B" "Bool"

def eSize : Stmt := mkEq (.app "size" [vL]) (.app "$size" [vL, natLit 0])
def eSize0 (e : Term) : Stmt := mkEq (.app "$size" [e, vC]) vC
def eSize1 : Stmt := mkEq (.app "$size" [.app "__" [vE, vL], vC]) (.app "$size" [vL, .app "_+_" [vC, natLit 1]])
def eIdx0 : Stmt := mkEq (.app "_[_]" [.app "__" [vT, vTS], natLit 0]) vT
def eIdx1 : Stmt := mkEq (.app "_[_]" [.app "__" [vT, vTS], .app "s_" [vN]]) (.app "_[_]" [vTS, vN])
def eRat : Stmt := mkEq (.app "#rat" [.app "#_" [.var "R" "Rat"]]) (.var "R" "Rat")
def eOr : Stmt := mkEq (.app "_or_" [vA, vB]) (.app "_xor_" [.app "_and_" [vA, vB], .app "_xor_" [vA, vB]])
def eAndT : Stmt := mkEq (.app "_and_" [trueT, vA]) vA
def eAndF : Stmt := mkEq (.app "_and_" [falseT, vA]) falseT
def eXorF : Stmt := mkEq (.app "_xor_" [falseT, vA]) vA
def eXor : Stmt := mkEq (.app "_xor_" [vA, vA]) falseT
end Eqs

def xorComm (M : Module) : Bool := M.ops.any fun d => d.name == "_xor_" && d.attrs.any Attr.isComm && d.domain.headD "" == "Bool"

/-- The tests for the functions in conditions; `e` is the empty sequence. -/
def naTests (M : Module) (e : Term) : List (String × Bool) :=
  [("sorts", (["SpectecTerminal", "SpectecTerminals", "Nat", "Bool", "Rat"] : List Name).all fun s => !isKind s),
   ("eqs", [eSize, eSize0 e, eSize1, eIdx0, eIdx1, eRat, eOr, eAndT, eAndF, eXorF, eXor].all (hasEq M)),
   ("const e", isConstB e),
   ("iter", M.ops.any fun d => d.name == "s_" && d.attrs.any Attr.isIter && d.domain.headD "" == "Nat"),
   ("NzNat", subB M 6 "NzNat" "Nat" && subB M 8 "Nat" "Rat"),
   ("xor", xorComm M),
   ("bool", posOkB M "true" && !(eqHeads M).contains "true" && !(eqHeads M).contains "false")]

def naB (M : Module) (e : Term) : Bool := (naTests M e).all (·.2)

def boolC (b : Bool) : Term := if b then trueT else falseT

/-- What the evaluations below use. -/
structure Na (M : Module) (E : Engine) (R : Encode.Rep) (F : Name → Prop) : Prop where
  hE : E.Sound M
  hk : Hooks M E
  hf : ModuleFacts M
  sm : SeqMod M RuleTr.STs "__" R.nilT F
  nat : natB M = true
  ok : naB M R.nilT = true
  up : SubsortStar M RuleTr.ST RuleTr.STs

section
variable {M : Module} {E : Engine} {R : Encode.Rep} {F : Name → Prop}

theorem eqTop1 {t u : Term} (he : mkEq l r ∈ M.eqs) (σ : Subst) (hs : SubstOk M σ) (hb : Binds σ l) (h : AxEq M (l.subst σ) t)
    (hu : EqStar M E (r.subst σ) u) : EqStar M E t u :=
  .step (.top (.ordinary (st := mkEq l r) he (by simp [IsOwise, mkEq]) ⟨⟨hs, hb⟩, h⟩ .nil)) hu

theorem substOk_nil : SubstOk M [] := by simp [SubstOk]
theorem substOk_cons (h : HasSort M t s) (hk : isKind s = false) (hu : s ≠ "Universal") (h' : SubstOk M σ) :
    SubstOk M (((x, s), t) :: σ) := by
  intro y r u hm
  rcases List.mem_cons.mp hm with h1 | h1
  · cases h1; exact .sort hk hu h
  · exact h' _ _ _ h1

theorem EqStar.trans' (h : EqStar M E t u) (h' : EqStar M E u v) : EqStar M E t v := by
  induction h with
  | ax h => exact .axL h h'
  | step h _ ih => exact .step h (ih h')

theorem star_bi (h : E.builtin t u) : EqStar M E t u := .step (.builtin h) (.ax .refl)

theorem star2 (h₁ : EqStar M E a a') (h₂ : EqStar M E b b') : EqStar M E (.app f [a, b]) (.app f [a', b']) :=
  (EqStar.cong (xs := []) (ys := [b]) h₁).trans' (EqStar.cong (xs := [a']) (ys := []) h₂)

theorem star1 (h : EqStar M E a a') : EqStar M E (.app f [a]) (.app f [a']) := EqStar.cong (xs := []) (ys := []) h

namespace Na
variable (hN : Na M E R F)
include hN

theorem tests : ((["SpectecTerminal", "SpectecTerminals", "Nat", "Bool", "Rat"] : List Name).all fun s => !isKind s) = true ∧
    [eSize, eSize0 R.nilT, eSize1, eIdx0, eIdx1, eRat, eOr, eAndT, eAndF, eXorF, eXor].all (hasEq M) = true ∧
    isConstB R.nilT = true ∧ (M.ops.any fun d => d.name == "s_" && d.attrs.any Attr.isIter && d.domain.headD "" == "Nat") = true ∧
    (subB M 6 "NzNat" "Nat" && subB M 8 "Nat" "Rat") = true ∧ xorComm M = true ∧
    (posOkB M "true" && !(eqHeads M).contains "true" && !(eqHeads M).contains "false") = true := by
  have h := List.all_eq_true.mp hN.ok
  exact ⟨h _ (.head _), h _ (.tail _ (.head _)), h _ (.tail _ (.tail _ (.head _))), h _ (.tail _ (.tail _ (.tail _ (.head _)))),
    h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), h _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    h _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩

theorem mem_eq {st : Stmt} (h : st ∈ [eSize, eSize0 R.nilT, eSize1, eIdx0, eIdx1, eRat, eOr, eAndT, eAndF, eXorF, eXor]) : st ∈ M.eqs :=
  hasEq_mem (List.all_eq_true.mp hN.tests.2.1 _ h)

theorem nk {s : Name} (h : s ∈ (["SpectecTerminal", "SpectecTerminals", "Nat", "Bool", "Rat"] : List Name)) : isKind s = false := by
  simpa using List.all_eq_true.mp hN.tests.1 _ h

theorem constE : ∃ c s, R.nilT = .const c s := by
  have := hN.tests.2.2.1
  cases h : R.nilT <;> simp [h, isConstB] at this ⊢

theorem natS (n : ℕ) : HasSort M (natLit n) "Nat" := (natLit_sorts hN.nat).1 n
theorem natC (n : ℕ) : Canonical M E (natLit n) := natLit_canonical hN.hE hN.hf.eqPos hN.hf.eqRooted hN.hf.eqNat n
theorem natI {n m : ℕ} (h : AxEq M (natLit n) (natLit m)) : n = m := natLit_inj hN.hf.measure h

theorem boolTests : PosOk M "true" ∧ ¬ EqHead M "true" ∧ ¬ EqHead M "false" := by
  have := hN.tests.2.2.2.2.2.2
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact ⟨posOkB_sound this.1.1, fun h => this.1.2 (eqHead_mem h), fun h => this.2 (eqHead_mem h)⟩

theorem boolCan (b : Bool) : Canonical M E (boolC b) := by
  intro u h
  obtain ⟨-, h1, h2⟩ := hN.boolTests
  obtain ⟨g, hg, hc⟩ := eqStep_head hN.hE hN.hf.eqPos hN.hf.eqRooted h
  cases b with
  | true =>
    have h3 : "true" = g := by by_contra h3; simp [boolC, trueT, cnt, ind, h3] at hc
    exact h1 (h3 ▸ hg)
  | false =>
    have h3 : "false" = g := by by_contra h3; simp [boolC, falseT, cnt, ind, h3] at hc
    exact h2 (h3 ▸ hg)

theorem boolI {b : Bool} : AxEq M (boolC b) trueT ↔ b = true := by
  refine ⟨fun h => ?_, fun h => by subst h; exact .refl⟩
  cases b with
  | true => rfl
  | false =>
    have := (axEq_pos hN.boolTests.1 h).mpr (by simp [trueT, cnt, ind])
    simp [boolC, falseT, cnt, ind] at this

/-- An equation in a condition, by the canonical forms of its sides. -/
theorem cond_iff {l r a b : Term} {σ σ' : Subst} (hl : EqStar M E (l.subst σ) a) (ha : Canonical M E a) (hr : EqStar M E (r.subst σ) b)
    (hb : Canonical M E b) : CondE M E σ [.eq l r] σ' ↔ σ' = σ ∧ AxEq M a b := by
  obtain ⟨v, h1, h2⟩ := hN.hE.red_complete hl ha
  obtain ⟨w, h3, h4⟩ := hN.hE.red_complete hr hb
  constructor
  · intro h
    cases h with
    | eq h5 h6 h7 h8 =>
      cases h8
      rw [h1] at h5; rw [h3] at h6; cases h5; cases h6
      exact ⟨rfl, h2.trans (h7.trans h4.symm)⟩
  · rintro ⟨rfl, h⟩
    exact .eq h1 h3 (h2.symm.trans (h.trans h4)) .nil

theorem sLit (n : ℕ) : AxEq M (.app "s_" [natLit n]) (natLit (n + 1)) := by
  have := hN.tests.2.2.2.1
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨d, hd, ⟨hn, a, ha, hi⟩, hdom⟩ := this
  have hi : Attr.iter ∈ d.attrs := by cases a <;> simp_all [Attr.isIter]
  have hk : InKind M (.const "0" "Zero") (d.domain.headD "") := by
    rw [hdom]; exact .mk (hN.natS 0) (by rw [baseSort_of (hN.nk (by simp))]; exact .refl)
  match n with
  | 0 => exact .refl
  | 1 => exact (AxEq.trans (.iterSucc (n := 0) hd hn hi hk) (.cong (xs := []) (ys := []) (.iter1 hd hn hi hk))).symm
  | n + 2 => exact (AxEq.iterSucc (n := n + 1) hd hn hi hk).symm

theorem consAx {t : Term} {ts : List Term} (ht : HasSort M t RuleTr.STs) (hs : ∀ u ∈ ts, HasSort M u RuleTr.STs) :
    AxEq M (.app "__" [t, seqOf "__" R.nilT ts]) (seqOf "__" R.nilT (t :: ts)) := seqOf_cons hN.sm ht hs

theorem size_aux : ∀ (ts : List Term) (k : ℕ), (∀ u ∈ ts, HasSort M u RuleTr.ST) →
    EqStar M E (.app "$size" [seqOf "__" R.nilT ts, natLit k]) (natLit (k + ts.length))
  | [], k, _ => by
    obtain ⟨c, s, hc⟩ := hN.constE
    refine eqTop1 (hN.mem_eq (st := eSize0 R.nilT) (by simp)) [(("C", "Nat"), natLit k)]
      (substOk_cons (hN.natS k) (hN.nk (by simp)) (by decide) substOk_nil) ?_ ?_ ?_
    · intro x; simp [Term.vars, Term.varsL, hc, vC]
    · simp [Term.subst, Term.substs, hc, vC, Subst.lookup, seqOf]; exact .refl
    · simp [Term.subst, vC, Subst.lookup]; exact .ax .refl
  | t :: ts, k, h => by
    have ht := h t (by simp)
    have hts := hN.sm.seqSort (ts := ts) fun u hu => HasSort.up (h u (by simp [hu])) hN.up
    refine eqTop1 (hN.mem_eq (st := eSize1) (by simp)) [(("E", "SpectecTerminal"), t), (("L", "SpectecTerminals"), seqOf "__" R.nilT ts), (("C", "Nat"), natLit k)]
      (substOk_cons ht (hN.nk (by simp)) (by decide) (substOk_cons hts (hN.nk (by simp)) (by decide)
        (substOk_cons (hN.natS k) (hN.nk (by simp)) (by decide) substOk_nil))) ?_ ?_ ?_
    · intro x; simp [Term.vars, Term.varsL, vC, vE, vL]
    · simp [Term.subst, Term.substs, vC, vE, vL, Subst.lookup]
      exact .cong (xs := []) (hN.consAx (ht.up hN.up) fun u hu => HasSort.up (h u (by simp [hu])) hN.up)
    · simp [Term.subst, Term.substs, vC, vE, vL, Subst.lookup, RuleTr.subst_natLit]
      refine (star2 (.ax .refl) (star_bi (hN.hk.nat_add k 1))).trans' ?_
      have := size_aux ts (k + 1) fun u hu => h u (by simp [hu])
      rwa [show k + (ts.length + 1) = k + 1 + ts.length from by omega]

/-- `size` is the length. -/
theorem size {t : Term} {ts : List Term} (h : AxEq M t (seqOf "__" R.nilT ts)) (hs : ∀ u ∈ ts, HasSort M u RuleTr.ST) :
    EqStar M E (.app "size" [t]) (natLit ts.length) := by
  have hts := hN.sm.seqSort fun u hu => HasSort.up (hs u hu) hN.up
  refine eqTop1 (hN.mem_eq (st := eSize) (by simp)) [(("L", "SpectecTerminals"), seqOf "__" R.nilT ts)]
    (substOk_cons hts (hN.nk (by simp)) (by decide) substOk_nil) ?_ ?_ ?_
  · intro x; simp [Term.vars, Term.varsL, vL]
  · simp [Term.subst, Term.substs, vL, Subst.lookup]; exact .cong (xs := []) (ys := []) h.symm
  · simp [Term.subst, Term.substs, vL, Subst.lookup, RuleTr.subst_natLit]
    simpa using hN.size_aux ts 0 hs

/-- `_[_]` is the element. -/
theorem idx : ∀ (ts : List Term) (i : ℕ) (hi : i < ts.length), (∀ u ∈ ts, HasSort M u RuleTr.ST) →
    EqStar M E (.app "_[_]" [seqOf "__" R.nilT ts, natLit i]) ts[i]
  | t :: ts, i, hi, h => by
    have ht := h t (by simp)
    have hts := hN.sm.seqSort (ts := ts) fun u hu => HasSort.up (h u (by simp [hu])) hN.up
    have hc := hN.consAx (ts := ts) (ht.up hN.up) fun u hu => HasSort.up (h u (by simp [hu])) hN.up
    match i with
    | 0 =>
      refine eqTop1 (hN.mem_eq (st := eIdx0) (by simp)) [(("T", "SpectecTerminal"), t), (("TS", "SpectecTerminals"), seqOf "__" R.nilT ts)]
        (substOk_cons ht (hN.nk (by simp)) (by decide) (substOk_cons hts (hN.nk (by simp)) (by decide) substOk_nil)) ?_ ?_ ?_
      · intro x; simp [Term.vars, Term.varsL, vT, vTS, natLit]
      · simp [Term.subst, Term.substs, vT, vTS, Subst.lookup, RuleTr.subst_natLit]; exact .cong (xs := []) hc
      · simp [Term.subst, vT, Subst.lookup]; exact .ax .refl
    | i + 1 =>
      refine eqTop1 (hN.mem_eq (st := eIdx1) (by simp)) [(("T", "SpectecTerminal"), t), (("TS", "SpectecTerminals"), seqOf "__" R.nilT ts), (("N", "Nat"), natLit i)]
        (substOk_cons ht (hN.nk (by simp)) (by decide) (substOk_cons hts (hN.nk (by simp)) (by decide)
          (substOk_cons (hN.natS i) (hN.nk (by simp)) (by decide) substOk_nil))) ?_ ?_ ?_
      · intro x; simp [Term.vars, Term.varsL, vT, vTS, vN]
      · simp [Term.subst, Term.substs, vT, vTS, vN, Subst.lookup]
        exact axEq_two hc (hN.sLit i)
      · simp [Term.subst, Term.substs, vT, vTS, vN, Subst.lookup]
        exact idx ts i (by simpa using hi) fun u hu => h u (by simp [hu])

theorem rat (n : ℕ) : EqStar M E (.app "#rat" [.app "#_" [natLit n]]) (natLit n) := by
  have h1 := hN.tests.2.2.2.2.1
  simp only [Bool.and_eq_true] at h1
  refine eqTop1 (hN.mem_eq (st := eRat) (by simp)) [(("R", "Rat"), natLit n)]
    (substOk_cons ((hN.natS n).up (subB_sound h1.2)) (hN.nk (by simp)) (by decide) substOk_nil) ?_ ?_ ?_
  · intro x; simp [Term.vars, Term.varsL]
  · simp [Term.subst, Term.substs, Subst.lookup]; exact .refl
  · simp [Term.subst, Subst.lookup]; exact .ax .refl

theorem boolS (b : Bool) : HasSort M (boolC b) "Bool" := by cases b <;> exact .const

theorem xor (a b : Bool) : EqStar M E (.app "_xor_" [boolC a, boolC b]) (boolC (a ^^ b)) := by
  have hF : ∀ b, EqStar M E (.app "_xor_" [falseT, boolC b]) (boolC b) := by
    intro b
    refine eqTop1 (hN.mem_eq (st := eXorF) (by simp)) [(("A", "Bool"), boolC b)]
      (substOk_cons (hN.boolS b) (hN.nk (by simp)) (by decide) substOk_nil) ?_ ?_ ?_
    · intro x; simp [Term.vars, Term.varsL, vA, falseT]
    · simp [Term.subst, Term.substs, Subst.lookup, vA, falseT]; exact .refl
    · simp [Term.subst, Subst.lookup, vA]; exact .ax .refl
  match a, b with
  | false, b => simpa [boolC] using hF b
  | true, true =>
    refine eqTop1 (hN.mem_eq (st := eXor) (by simp)) [(("A", "Bool"), trueT)]
      (substOk_cons (hN.boolS true) (hN.nk (by simp)) (by decide) substOk_nil) ?_ ?_ ?_
    · intro x; simp [Term.vars, Term.varsL, vA]
    · simp [Term.subst, Term.substs, Subst.lookup, vA, boolC]; exact .refl
    · simp [Term.subst, falseT, boolC]; exact .ax .refl
  | true, false =>
    have := hN.tests.2.2.2.2.2.1
    simp only [xorComm, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨d, hd, ⟨hn, a, ha, hi⟩, hdom⟩ := this
    have hi : Attr.comm ∈ d.attrs := by cases a <;> simp_all [Attr.isComm]
    have hk : ∀ b, InKind M (boolC b) (d.domain.headD "") := by
      intro b; rw [hdom]; exact .mk (hN.boolS b) (by rw [baseSort_of (hN.nk (by simp))]; exact .refl)
    exact .axL (.comm hd hn hi (hk true) (hk false)) (hF true)

theorem and (a b : Bool) : EqStar M E (.app "_and_" [boolC a, boolC b]) (boolC (a && b)) := by
  cases a with
  | false =>
    refine eqTop1 (hN.mem_eq (st := eAndF) (by simp)) [(("A", "Bool"), boolC b)]
      (substOk_cons (hN.boolS b) (hN.nk (by simp)) (by decide) substOk_nil) ?_ ?_ ?_
    · intro x; simp [Term.vars, Term.varsL, vA, falseT]
    · simp [Term.subst, Term.substs, Subst.lookup, vA, falseT, boolC]; exact .refl
    · simp [Term.subst, falseT, boolC]; exact .ax .refl
  | true =>
    refine eqTop1 (hN.mem_eq (st := eAndT) (by simp)) [(("A", "Bool"), boolC b)]
      (substOk_cons (hN.boolS b) (hN.nk (by simp)) (by decide) substOk_nil) ?_ ?_ ?_
    · intro x; simp [Term.vars, Term.varsL, vA, trueT]
    · simp [Term.subst, Term.substs, Subst.lookup, vA, trueT, boolC]; exact .refl
    · simp [Term.subst, Subst.lookup, vA]; exact .ax .refl

theorem or (a b : Bool) : EqStar M E (.app "_or_" [boolC a, boolC b]) (boolC (a || b)) := by
  refine eqTop1 (hN.mem_eq (st := eOr) (by simp)) [(("A", "Bool"), boolC a), (("B", "Bool"), boolC b)]
    (substOk_cons (hN.boolS a) (hN.nk (by simp)) (by decide) (substOk_cons (hN.boolS b) (hN.nk (by simp)) (by decide) substOk_nil)) ?_ ?_ ?_
  · intro x; simp [Term.vars, Term.varsL, vA, vB]
  · simp [Term.subst, Term.substs, Subst.lookup, vA, vB]; exact .refl
  · simp [Term.subst, Term.substs, Subst.lookup, vA, vB]
    refine (star2 (hN.and a b) (hN.xor a b)).trans' ((hN.xor _ _).trans' ?_)
    cases a <;> cases b <;> exact .ax .refl

end Na
end

end Maude
