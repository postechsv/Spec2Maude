import Spec2MaudeLean.FunEv
import Spec2MaudeLean.FunDo
import Spec2MaudeLean.FunIx
import Spec2MaudeLean.RuleCr

/-!
# Bodies that read a component of the arguments

`AccT τ e P`: the IL expression `e : τ` selects fields, and `P` is its translation. `BdT`: at most one
index at the end, `IxT`: the indices. `bd_eval`: the two have the same value, or both have none.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The values of `τ` are numbers `m(n)`, written `n` in Maude. -/
def IxV (R : Rep) (τ : Typ) (m : Mixop) : Prop :=
  ∀ v t, Enc R .own τ v t → ∃ n t₀, v = .inj t₀ m (.tup [.num (.nat n)]) (some trueqpr) ∧ t = natLit n

inductive AccT (R : Rep) (O : List VE) : Typ → Exp → Term → Prop
  | var {v : VE} (h : v ∈ O) : AccT R O v.τ (.var v.y) (.var v.X v.s)
  | dot {fs : List (Atom × Typ)} {i : ℕ} (h : AccT R O (.var x as) e P) (hx : R.shape x = some (.struct fs)) (hf : fs[i]? = some (a, τ))
      (hc : R.clsOf τ ≠ .native) : AccT R O τ (.acc e (.dot .root a)) (.app "_._" [P, qid a])

/-- An index: a variable, or an element of a list of numbers. -/
inductive IxT (R : Rep) (O : List VE) : Exp → Term → Prop
  | var {v : VE} (h : v ∈ O) (hm : IxV R v.τ m) : IxT R O (.sel (.acc (.var v.y) (.proj .root m)) 0) (.var v.X v.s)
  | nat {v : VE} (h : v ∈ O) (hτ : v.τ = natT) : IxT R O (.var v.y) (.var v.X v.s)
  | rat {v : VE} (h : v ∈ O) (hm : IxV R v.τ m) (ha : AccT R O (.iter τ .star) e P) (hc : R.clsOf τ = .native) (hn : AlNat R τ) :
      IxT R O (.acc e (.idx .root (.sel (.acc (.var v.y) (.proj .root m)) 0))) (.app "#rat" [.app "_[_]" [P, .var v.X v.s]])

inductive BdT (R : Rep) (A : List Id) (O : List VE) : Typ → Exp → Term → Prop
  | acc (h : AccT R O τ e P) : BdT R A O τ e P
  | idx (h : AccT R O (.iter τ .star) e P) (hc : R.clsOf τ = .other) (hA : ∃ x as, τ = .var x as ∧ x ∈ A) (hi : IxT R O i I) : BdT R A O τ (.acc e (.idx .root i)) (.app "_[_]" [P, I])

/-- `e` has no value. -/
def NoV (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L : List Id) (η : Id → Exp) (e : Exp) : Prop :=
  ∀ ρ : Id → Exp → Prop, (∀ y w, ρ y w → w = strip (η y)) → ∀ w, ¬ Den Fresh Bi S L ρ e w

/-- What the evaluation needs of the module and the table. -/
structure BdM (M : Module) (E : Engine) (R : Rep) (K : List Name) (T : SrtT) (A : List Id) : Prop where
  ma : MaOk M R STs (freeB M K "__" · = true) (· ∈ A) (· ∈ semis M R K A)
  sk : Sk M E R K
  hR : RepWF R
  srt : srtB M R T = true
  dot : dotB M R.emptyT = true
  canon : ∀ {τ v t}, Enc R .own τ v t → Canonical M E t

/-- The variables hold the values `η`. -/
def Vars (M : Module) (R : Rep) (L : List Id) (O : List VE) (η : Id → Exp) (σ : Maude.Subst) : Prop :=
  ∀ v ∈ O, v.y ∈ L ∧ ∃ t, Enc R .own v.τ (η v.y) t ∧ AxEq M (Term.subst σ (.var v.X v.s)) t

/-- A stuck term: `_[_]` of a sequence that does not reduce. -/
inductive Stk (M : Module) (E : Engine) (R : Rep) (K : List Name) : Term → Prop
  | nil : Canonical M E (.app "_[_]" [R.nilT, natLit k]) → Stk M E R K (.app "_[_]" [R.nilT, natLit k])
  | rat {t : Typ} (hs : Enc R .own (.iter t .star) v s) (hc : Canonical M E (.app "_[_]" [s, .app "#rat" [.app "_[_]" [R.nilT, natLit k]]])) :
      Stk M E R K (.app "_[_]" [s, .app "#rat" [.app "_[_]" [R.nilT, natLit k]]])

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {M : Module} {E : Engine} {R : Rep} {K : List Name} {T : SrtT}
  {A : List Id} {O : List VE} {σ : Maude.Subst}

theorem Stk.canon (h : Stk M E R K u) : Canonical M E u := by cases h <;> assumption

theorem EV.var {y : Id} (hy : y ∈ L) (hv : IsVal (η y)) : EV Fresh Bi S L η (.var y) (strip (η y)) :=
  ⟨fun _ hρ _ h => hρ _ _ (den_var h), fun e' hi => by cases hi with | var h => obtain ⟨-, rfl⟩ := h; exact ⟨_, .val hv, rfl⟩⟩

theorem acc_eval (hM : BdM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (h : AccT R O τ e P) :
    ∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV Fresh Bi S L η e (strip v) := by
  induction h with
  | var h => obtain ⟨h1, t, h2, h3⟩ := hO _ h; exact ⟨_, t, h2, .ax h3, .var h1 (hη _ h1)⟩
  | @dot x as e P a τ fs i _ hx hf hc ih =>
    obtain ⟨v, t, h1, h2, h3⟩ := ih
    cases h1 with
    | syn hx' | ctor _ hx' | transp _ hx' | whole _ hx' | natw _ _ hx' => rw [hx] at hx'; cases hx'
    | @str _ _ _ efs ts t₀ hx' hl₁ hl₂ ha hi =>
      rw [hx] at hx'; cases hx'
      obtain ⟨hi₀, hfi⟩ := List.getElem?_eq_some_iff.mp hf
      have h4 := hi i (by omega) hi₀ (by omega)
      have h5 : Enc R .own τ efs[i].e ts[i] := by
        rw [hfi] at h4
        generalize hg : ts[i] = u at h4
        cases h4 with
        | fieldNat h => exact (hc h).elim
        | fieldOther _ h => exact h
      have hs : ∀ t ∈ ts, HasSort M t STs := fun t ht => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact enc_sort hM.srt (hi j (by omega) (by omega) hj)
      have hai : (fs.map (·.1))[i]'(by simpa using hi₀) = a := by simp [hfi]
      refine ⟨_, _, h5, ?_, ?_⟩
      · simp only [Term.subst, Term.substs, qid]
        refine (star2 h2 (.ax .refl)).trans' ?_
        have := dotE (E := E) hM.dot (as := fs.map (·.1)) (ts := ts) hs (i := i) (by simpa using hi₀) (by omega)
        rwa [hai] at this
      · refine EV.dot (fs := efs.map stripFd) (n := i) (f := stripFd efs[i]) (by simpa [strip, stripF_eq] using h3) ?_ ?_ ?_
        · have := hM.hR.atoms _ _ hx
          convert this using 1
          refine List.ext_getElem (by simpa using hl₁) fun j h₁ h₂ => ?_
          simp only [List.length_map] at h₁ h₂
          simpa [stripFd, ExpField.a] using (ha j h₁ h₂).1
        · simp [List.getElem?_eq_getElem (show i < efs.length by omega)]
        · have := (ha i (by omega) hi₀).1
          rw [hfi] at this; simpa [stripFd, ExpField.a] using this

theorem ixv_eval (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (h : v ∈ O) (hm : IxV R v.τ m) :
    ∃ n, EqStar M E (Term.subst σ (.var v.X v.s)) (natLit n) ∧ EV Fresh Bi S L η (.sel (.acc (.var v.y) (.proj .root m)) 0) (.num (.nat n)) := by
  obtain ⟨-, t, h1, h2⟩ := hO _ h
  obtain ⟨n, t₀, h3, rfl⟩ := hm _ _ h1
  exact ⟨n, .ax h2, .proj0 hη h3⟩

/-- An index out of range has no value. -/
theorem idx_none {e i : Exp} (h₁ : EV Fresh Bi S L η e (.list ws)) (h₂ : EV Fresh Bi S L η i (.num (.nat n))) (hn : ws.length ≤ n) :
    NoV Fresh Bi S L η (.acc e (.idx .root i)) := by
  intro ρ hρ w hD
  cases hD with
  | other h => simp [known] at h
  | idx h h' hb =>
    cases h with
    | other h => simp [known] at h
    | root h =>
      have h3 := h₁.1 ρ hρ _ h; have h4 := h₂.1 ρ hρ _ h'
      cases h3; cases h4
      rw [List.getElem?_eq_none hn] at hb; cases hb

theorem idx_noneI {e i : Exp} (h : NoV Fresh Bi S L η i) : NoV Fresh Bi S L η (.acc e (.idx .root i)) := by
  intro ρ hρ w hD
  cases hD with
  | other h => simp [known] at h
  | idx _ h' _ => exact h ρ hρ _ h'

/-- The sequence of a list value. -/
theorem list_inv (hM : BdM M E R K T A) (h : Enc R .own (.iter τ .star) v t) : ∃ vs ts, v = .list vs ∧ t = seqOf "__" R.nilT ts ∧ vs.length = ts.length ∧
    (∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem τ vs[i] ts[i]) ∧ ∀ u ∈ ts, HasSort M u RuleTr.ST := by
  cases h with
  | @list _ vs ts hl h =>
    refine ⟨vs, ts, rfl, by match ts with | [] | [_] | _ :: _ :: _ => rfl, hl, h, fun u hu => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact (enc_sort hM.srt (h i (by omega) hi)).2

theorem nil_can (hM : BdM M E R K T A) (k : ℕ) : Canonical M E (.app "_[_]" [R.nilT, natLit k]) := by
  have : Enc R .own (.iter natT .star) (.list []) (seqT R []) := .list rfl (by simp)
  exact hM.sk.canI .unit (hM.canon this) (hM.sk.hN.natC k) (.inl rfl)

theorem ix_eval (hM : BdM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (h : IxT R O i I) :
    (∃ n, EqStar M E (I.subst σ) (natLit n) ∧ EV Fresh Bi S L η i (.num (.nat n))) ∨
      (NoV Fresh Bi S L η i ∧ ∃ k, EqStar M E (I.subst σ) (.app "#rat" [.app "_[_]" [R.nilT, natLit k]])) := by
  cases h with
  | var h hm => exact .inl (ixv_eval hη hO h hm)
  | nat h hτ =>
    obtain ⟨h0, t, h1, h2⟩ := hO _ h
    rw [hτ] at h1
    generalize hg : η _ = u at h1
    cases h1 with
    | nat n => exact .inl ⟨n, .ax h2, by have := EV.var (Fresh := Fresh) (Bi := Bi) (S := S) h0 (hη _ h0); rwa [hg] at this⟩
  | @rat m τ e P v h hm ha hc hn =>
    obtain ⟨n, h1, h2⟩ := ixv_eval (Fresh := Fresh) (Bi := Bi) (S := S) (E := E) hη hO h hm
    obtain ⟨w, t, h3, h4, h5⟩ := acc_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM hη hO ha
    obtain ⟨vs, ts, rfl, rfl, hl, h6, h7⟩ := list_inv hM h3
    simp only [strip, stripL_eq] at h5
    have hs : EqStar M E (Term.subst σ (.app "#rat" [.app "_[_]" [P, .var v.X v.s]])) (.app "#rat" [.app "_[_]" [seqOf "__" R.nilT ts, natLit n]]) := by
      simp only [Term.subst, Term.substs] at h1 ⊢
      exact star1 (star2 h4 h1)
    by_cases hr : n < ts.length
    · left
      have h8 := h6 n (by omega) hr
      generalize he : ts[n] = u at h8
      cases h8 with
      | elemSeq h => rw [hc] at h; cases h
      | elemOther h => rw [hc] at h; cases h
      | elemNat _ h =>
        obtain ⟨k, h9, rfl⟩ := hn _ _ h
        refine ⟨k, hs.trans' ((star1 (hM.sk.hN.idx ts n hr h7)).trans' ?_), .idx h5 h2 ?_⟩
        · rw [he]; exact hM.sk.hN.rat k
        · simp [List.getElem?_eq_getElem (show n < vs.length by omega), h9, strip]
    · right
      obtain ⟨k, h8⟩ := hM.sk.hN.idxOut ts n (by omega) h7
      exact ⟨idx_none h5 h2 (by simp; omega), k, hs.trans' (star1 h8)⟩

/-- **The body.** -/
theorem bd_eval (hM : BdM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (h : BdT R A O τ e P) :
    (∃ v t, Enc R .own τ v t ∧ EqStar M E (P.subst σ) t ∧ EV Fresh Bi S L η e (strip v)) ∨
      (NoV Fresh Bi S L η e ∧ ∃ u, EqStar M E (P.subst σ) u ∧ Stk M E R K u) := by
  cases h with
  | acc h => exact .inl (acc_eval hM hη hO h)
  | @idx e P i I ha hc hA hi =>
    obtain ⟨w, t, h3, h4, h5⟩ := acc_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM hη hO ha
    have h3' := h3
    obtain ⟨vs, ts, rfl, rfl, hl, h6, h7⟩ := list_inv hM h3
    simp only [strip, stripL_eq] at h5
    rcases ix_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM hη hO hi with ⟨n, h1, h2⟩ | ⟨h1, k, h2⟩
    · have hs : EqStar M E (Term.subst σ (.app "_[_]" [P, I])) (.app "_[_]" [seqOf "__" R.nilT ts, natLit n]) := by
        simp only [Term.subst, Term.substs]; exact star2 h4 h1
      by_cases hr : n < ts.length
      · left
        have h8 := h6 n (by omega) hr
        have h9 : Enc R .own τ (vs[n]'(by omega)) ts[n] := by
          generalize hg : ts[n] = u at h8
          cases h8 with
          | elemSeq h => rw [hc] at h; cases h
          | elemNat h => rw [hc] at h; cases h
          | elemOther _ h => exact h
        refine ⟨_, _, h9, hs.trans' (hM.sk.hN.idx ts n hr h7), .idx h5 h2 ?_⟩
        simp [List.getElem?_eq_getElem (show n < vs.length by omega)]
      · right
        obtain ⟨k, h8⟩ := hM.sk.hN.idxOut ts n (by omega) h7
        exact ⟨idx_none h5 h2 (by simp; omega), _, hs.trans' h8, .nil (nil_can hM k)⟩
    · right
      obtain ⟨x, as, rfl, hA⟩ := hA
      have hu : Seq M STs "__" R.nilT (freeB M K "__" · = true) (seqOf "__" R.nilT ts) ts := seq_seqOf fun u hu => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        exact hM.ma.el _ _ _ _ hA (h6 j (by omega) hj)
      refine ⟨idx_noneI h1, _, ?_, .rat (k := k) h3' ?_⟩
      · simp only [Term.subst, Term.substs]; exact star2 h4 h2
      · exact hM.sk.canI hu (hM.canon h3') (hM.sk.canR .unit (nil_can hM k)) (.inr ⟨_, rfl⟩)

end

end RuleTr
