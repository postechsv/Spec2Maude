import Spec2MaudeLean.FunDo
import Spec2MaudeLean.FunSt

/-!
# Updates in Maude (step H7 of `PLAN.md`)

`dotU`: `{ F₁ ; field(A, V) ; F₂ }[. A = W]` is `{ F₁ ; field(A, W) ; F₂ }`. `setIdx`: `ts[i = k]` replaces the
element `i`; out of range the last element of the result is a stuck term.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true
open DefMaude Check Encode RuleTr

theorem AsId.app2 {M : Module} {R h : Name} {e : Term} (hg : AsId M R h e) (ht : HasSort M t R) {xs ys : List Term} (hx : ∀ x ∈ xs, HasSort M x R)
    (hy : ∀ x ∈ ys, HasSort M x R) : AxEq M (.app h [seqOf h e xs, .app h [t, seqOf h e ys]]) (seqOf h e (xs ++ t :: ys)) := by
  obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.axioms
  refine .trans ?_ (hg.split ht hy hx)
  have := AxEq.assoc (M := M) (f := h) (xs := [seqOf h e xs]) (ys := [t, seqOf h e ys]) (zs := []) hd hn ha
    (fun x hx' => hk x (by simp at hx'; rcases hx' with rfl | rfl | rfl; exacts [hg.seqSort hx, ht, hg.seqSort hy])) (by simp) (by simp)
  simpa using this

def eDotU : Stmt := mkEq
  (.app "_[._=_]" [.app "{_}" [.app "_;_" [.var "RECORD-PREFIX" "RecordFields", .app "field" [.var "FIELD" "Qid", .var "VALUE" "SpectecTerminals"],
    .var "RECORD-SUFFIX" "RecordFields"]], .var "FIELD" "Qid", .var "NEW-VALUE" "SpectecTerminals"])
  (.app "{_}" [.app "_;_" [.var "RECORD-PREFIX" "RecordFields", .app "_;_" [.app "field" [.var "FIELD" "Qid", .var "NEW-VALUE" "SpectecTerminals"],
    .var "RECORD-SUFFIX" "RecordFields"]]])
def vK : Term := .var "NEW-K" "SpectecTerminal"
def eSet0 : Stmt := mkEq (.app "_[_=_]" [.app "__" [vT, vTS], natLit 0, vK]) (.app "__" [vK, vTS])
def eSet1 : Stmt := mkEq (.app "_[_=_]" [.app "__" [vT, vTS], .app "s_" [vN], vK]) (.app "__" [vT, .app "_[_=_]" [vTS, vN, vK]])

def wrB (M : Module) : Bool := hasEq M eDotU && hasEq M eSet0 && hasEq M eSet1

section
variable {M : Module} {E : Engine} {R : Rep}

theorem star3 (h₁ : EqStar M E a a') (h₂ : EqStar M E b b') (h₃ : EqStar M E c c') : EqStar M E (.app f [a, b, c]) (.app f [a', b', c']) :=
  ((EqStar.cong (xs := []) (ys := [b, c]) h₁).trans' (EqStar.cong (xs := [a']) (ys := [c]) h₂)).trans' (EqStar.cong (xs := [a', b']) (ys := []) h₃)

theorem dotU (h : dotB M R.emptyT = true) (hw : wrB M = true) {as : List Formal.Atom} {ts : List Term} (hs : ∀ t ∈ ts, HasSort M t STs) {w : Term}
    (hw' : HasSort M w STs) {i : ℕ} (h₁ : i < as.length) (h₂ : i < ts.length) :
    EqStar M E (.app "_[._=_]" [.app "{_}" [fieldsT R (List.zipWith fieldT as ts)], qid as[i], w]) (.app "{_}" [fieldsT R (List.zipWith fieldT as (ts.set i w))]) := by
  have hg := dotB_as h
  simp only [dotB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨-, hrec⟩, hq⟩, hst⟩, -⟩ := h
  simp only [recB, Bool.and_eq_true] at hrec
  simp only [wrB, Bool.and_eq_true] at hw
  have hf : ∀ a t, HasSort M t STs → HasSort M (fieldT a t) "RecordFields" := fun a t ht => by
    refine appB_sound hrec.1.1.2 rfl fun j h₁ h₂ => ?_
    match j with
    | 0 => exact .const
    | 1 => exact ht
    | j + 2 => simp at h₁
  have hz : ∀ (as : List Formal.Atom) (ts : List Term), (∀ t ∈ ts, HasSort M t STs) → ∀ x ∈ List.zipWith fieldT as ts, HasSort M x "RecordFields" := by
    intro as ts hs x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_zipWith]
    exact hf _ _ (hs _ (List.getElem_mem _))
  have hsp : ∀ {ts : List Term} (h₂ : i < ts.length), List.zipWith fieldT as ts = List.zipWith fieldT (as.take i) (ts.take i) ++ fieldT as[i] ts[i] ::
      List.zipWith fieldT (as.drop (i + 1)) (ts.drop (i + 1)) := by
    intro ts h₂
    rw [← List.take_append_drop i (List.zipWith fieldT as ts), List.take_zipWith, List.drop_zipWith]
    congr 1
    rw [List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂]; rfl
  have s1 := hz (as.take i) (ts.take i) fun t ht => hs t (List.mem_of_mem_take ht)
  have s2 := hz (as.drop (i + 1)) (ts.drop (i + 1)) fun t ht => hs t (List.mem_of_mem_drop ht)
  have ht := hs ts[i] (List.getElem_mem _)
  have h3 : List.zipWith fieldT as (ts.set i w) = List.zipWith fieldT (as.take i) (ts.take i) ++ fieldT as[i] w ::
      List.zipWith fieldT (as.drop (i + 1)) (ts.drop (i + 1)) := by
    rw [hsp (ts := ts.set i w) (by simpa using h₂)]; simp [List.take_set, List.drop_set, List.set_eq_of_length_le (show (List.take i ts).length ≤ i by simp)]
  rw [fieldsT_eq, fieldsT_eq, hsp h₂, h3]
  refine eqTop1 (hasEq_mem hw.1.1) [(("RECORD-PREFIX", "RecordFields"), seqOf "_;_" R.emptyT (List.zipWith fieldT (as.take i) (ts.take i))),
    (("FIELD", "Qid"), qid as[i]), (("VALUE", "SpectecTerminals"), ts[i]),
    (("RECORD-SUFFIX", "RecordFields"), seqOf "_;_" R.emptyT (List.zipWith fieldT (as.drop (i + 1)) (ts.drop (i + 1)))), (("NEW-VALUE", "SpectecTerminals"), w)]
    (substOk_cons (hg.seqSort s1) hg.sort.1 hg.sort.2 (substOk_cons .const hq (by decide) (substOk_cons ht hst (by decide)
      (substOk_cons (hg.seqSort s2) hg.sort.1 hg.sort.2 (substOk_cons hw' hst (by decide) substOk_nil))))) ?_ ?_ ?_
  · intro x; simp [Term.vars, Term.varsL]; tauto
  · simp only [Term.subst, Term.substs, Subst.lookup]
    simp only [String.reduceEq, and_self, and_false, false_and, if_true, if_false, Option.getD_some]
    exact .cong (xs := []) (.cong (xs := []) (ys := []) (hg.split (hf _ _ ht) s2 s1))
  · simp only [Term.subst, Term.substs, Subst.lookup]
    simp only [String.reduceEq, and_self, and_false, false_and, if_true, if_false, Option.getD_some]
    exact .ax (.cong (xs := []) (ys := []) (hg.app2 (hf _ _ hw') s1 s2))

theorem Na.setIdx {F : Name → Prop} (hN : Na M E R F) (hw : wrB M = true) {k : Term} (hk : HasSort M k RuleTr.ST) : ∀ (ts : List Term) (i : ℕ), i < ts.length →
    (∀ u ∈ ts, HasSort M u RuleTr.ST) → EqStar M E (.app "_[_=_]" [seqOf "__" R.nilT ts, natLit i, k]) (seqOf "__" R.nilT (ts.set i k))
  | t :: ts, i, hi, h => by
    have ht := h t (by simp)
    have hu : ∀ u ∈ ts, HasSort M u RuleTr.STs := fun u hu => HasSort.up (h u (by simp [hu])) hN.up
    have hts := hN.sm.seqSort hu
    have hc := hN.consAx (ts := ts) (ht.up hN.up) hu
    simp only [wrB, Bool.and_eq_true] at hw
    match i with
    | 0 =>
      refine eqTop1 (hasEq_mem hw.1.2) [(("T", "SpectecTerminal"), t), (("TS", "SpectecTerminals"), seqOf "__" R.nilT ts), (("NEW-K", "SpectecTerminal"), k)]
        (substOk_cons ht (hN.nk (by simp)) (by decide) (substOk_cons hts (hN.nk (by simp)) (by decide) (substOk_cons hk (hN.nk (by simp)) (by decide) substOk_nil))) ?_ ?_ ?_
      · intro x; simp [Term.vars, Term.varsL, vT, vTS, vK, natLit]
      · simp [Term.subst, Term.substs, vT, vTS, vK, Subst.lookup, RuleTr.subst_natLit]; exact .cong (xs := []) hc
      · simp [Term.subst, Term.substs, vK, vTS, Subst.lookup]; exact .ax (hN.consAx (hk.up hN.up) hu)
    | i + 1 =>
      refine eqTop1 (hasEq_mem hw.2) [(("T", "SpectecTerminal"), t), (("TS", "SpectecTerminals"), seqOf "__" R.nilT ts), (("N", "Nat"), natLit i), (("NEW-K", "SpectecTerminal"), k)]
        (substOk_cons ht (hN.nk (by simp)) (by decide) (substOk_cons hts (hN.nk (by simp)) (by decide)
          (substOk_cons (hN.natS i) (hN.nk (by simp)) (by decide) (substOk_cons hk (hN.nk (by simp)) (by decide) substOk_nil)))) ?_ ?_ ?_
      · intro x; simp [Term.vars, Term.varsL, vT, vTS, vN, vK]
      · simp [Term.subst, Term.substs, vT, vTS, vN, vK, Subst.lookup]
        exact .trans (.cong (xs := []) hc) (.cong (xs := [_]) (ys := [k]) (hN.sLit i))
      · simp [Term.subst, Term.substs, vT, vTS, vN, vK, Subst.lookup]
        refine (star2 (.ax .refl) (Na.setIdx hN (by simp [wrB, hw]) hk ts i (by simpa using hi) fun u hu => h u (by simp [hu]))).trans' (.ax (hN.consAx (ht.up hN.up) fun u hu' => ?_))
        rcases List.mem_or_eq_of_mem_set hu' with h | rfl
        exacts [hu u h, hk.up hN.up]

/-- An update out of range leaves a stuck term at the end. -/
theorem StM.setOut {K : List Name} (h : StM M E R K) (hw : wrB M = true) {k : Term} (hk : HasSort M k RuleTr.ST) (hkc : Canonical M E k) : ∀ (ts : List Term) (i : ℕ),
    ts.length ≤ i → (∀ u ∈ ts, HasSort M u RuleTr.ST) → (∀ u ∈ ts, Canonical M E u) → (∀ u ∈ ts, Maude.Atom M STs R.nilT (freeB M K "__" · = true) u) →
    ∃ u b, EqStar M E (.app "_[_=_]" [seqOf "__" R.nilT ts, natLit i, k]) u ∧ Stuck M E R K b ∧ Seq M STs "__" R.nilT (freeB M K "__" · = true) u (ts ++ [b]) ∧
      (∃ i, b = .app "_[_=_]" [R.nilT, natLit i, k]) ∧ ∀ μ : Name → ℕ, μ "__" = 0 → (∀ a ∈ ts, cnt μ a = 0) → cnt μ b = 0 → cnt μ u = 0
  | [], i, _, _, _, _ => by
    have hn : Canonical M E R.nilT := by simpa [seqOf] using h.sk.hN.sm.canonicalL h.sk.hN.hE h.sk.idxF.2.2 .unit (by simp)
    have := h.idx (a := R.nilT) (b := natLit i) (c := k) (ts := []) .unit hn (h.sk.hN.natC i) hkc (.inl rfl)
    exact ⟨_, _, .ax .refl, this, h.bad_seq this.bad, ⟨_, rfl⟩, fun _ _ _ h => h⟩
  | t :: ts, i, hi, hs, hc, ha => by
    have hN := h.sk.hN
    have ht := hs t (by simp)
    have hu : ∀ u ∈ ts, HasSort M u RuleTr.STs := fun u hu => HasSort.up (hs u (by simp [hu])) hN.up
    have hts := hN.sm.seqSort hu
    have hc' := hN.consAx (ts := ts) (ht.up hN.up) hu
    match i with
    | 0 => simp at hi
    | i + 1 =>
      obtain ⟨u, b, h1, h2, h3, h4, h5⟩ := h.setOut hw hk hkc ts i (by simpa using hi) (fun u hu => hs u (by simp [hu])) (fun u hu => hc u (by simp [hu])) fun u hu => ha u (by simp [hu])
      refine ⟨.app "__" [t, u], b, ?_, h2, .app (by simp) (by simpa using SeqL.cons (.atom (ha t (by simp))) (.cons h3 .nil)), h4, fun μ hμ ha hb => by
        simp [cnt, cntL, hμ, ha t (by simp), h5 μ hμ (fun a h => ha a (by simp [h])) hb]⟩
      simp only [wrB, Bool.and_eq_true] at hw
      refine eqTop1 (hasEq_mem hw.2) [(("T", "SpectecTerminal"), t), (("TS", "SpectecTerminals"), seqOf "__" R.nilT ts), (("N", "Nat"), natLit i), (("NEW-K", "SpectecTerminal"), k)]
        (substOk_cons ht (hN.nk (by simp)) (by decide) (substOk_cons hts (hN.nk (by simp)) (by decide)
          (substOk_cons (hN.natS i) (hN.nk (by simp)) (by decide) (substOk_cons hk (hN.nk (by simp)) (by decide) substOk_nil)))) ?_ ?_ ?_
      · intro x; simp [Term.vars, Term.varsL, vT, vTS, vN, vK]
      · simp [Term.subst, Term.substs, vT, vTS, vN, vK, Subst.lookup]
        exact .trans (.cong (xs := []) hc') (.cong (xs := [_]) (ys := [k]) (hN.sLit i))
      · simp [Term.subst, Term.substs, vT, vTS, vN, vK, Subst.lookup]
        exact star2 (.ax .refl) h1

end

end Maude
