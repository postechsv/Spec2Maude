import Spec2MaudeLean.MtStep
import Spec2MaudeLean.RuleGu

/-!
# Every result of a `MATCH` comes from its first clause that applies (step H7 of `PLAN.md`)

`Gd Q e`: every value that `e` reduces to has a shape in `Q`. It holds for the `MATCH` of a definition
if `Cs Q ws` holds for its clauses: for the argument shapes `ws`, the body of a clause gives shapes in `Q` when
its patterns match and its premises hold, and the later clauses do so when it is skipped.
-/

namespace RuleTr

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-! ## Guesses bind every quantified variable -/

theorem no_okVar {E : Env} (hE : ∀ x, lookupExp E x = none) {j : J} (h : Holds Fresh Bi j) : ∀ x t, j ≠ .okExp E (.var x) t := by
  induction h with
  | okExp_VAR h => rintro x t ⟨⟩; rw [hE] at h; cases h
  | _ => rintro x t ⟨⟩ <;> simp_all

theorem guess_cov {s : Subst} {qs : List Param} (h : Holds Fresh Bi (.okSubst (storeenv S) s qs)) (hq : ∀ q ∈ qs, isExpParam q = true) :
    ∀ x ∈ nm qs, ∃ a, (x, a) ∈ s.exp := by
  intro x hx
  obtain ⟨q, hm, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have h0 := hq _ (List.getElem_mem hi)
  cases h with
  | okSubst hl₁ hl₂ hl₃ ha hp hk =>
    have h1 := ha i hi (by omega); have h2 := hp i hi (by omega); have h3 := hk i (by omega) (by omega) (by omega)
    generalize qs[i] = q at *
    cases q with
    | exp x t =>
      simp only [paramarg] at h1
      by_contra hno
      have hno : ∀ a, (x, a) ∉ s.exp := fun a h => hno ⟨a, h⟩
      revert h1 h2 h3
      rename_i as' ps' ss _
      generalize as'[i] = a; generalize ps'[i] = p; generalize ss[i] = s'
      intro h3 h1 h2
      cases h1 with
      | arg_EXP h1 =>
        cases h1 with
        | exp_VAR_subst h1 _ => exact hno _ h1
        | exp_VAR => cases h2 with
          | param_EXP _ => cases h3 with
            | okArg_EXP h3 => exact no_okVar (fun x => rfl) h3 _ _ rfl
    | _ => simp [isExpParam] at h0

/-! ## Denotations of matched values -/

/-- The variables `N` have the shapes `η`. -/
def Rk (N : List Id) (η : Id → Exp) (ρ : Id → Exp → Prop) : Prop := ∀ x ∈ N, ∀ w, ρ x w → w = η x

theorem den_core {L : List Id} {ρ : Id → Exp → Prop} {η : Id → Exp} (hc : core a = true) (hρ : ∀ x ∈ pvs a, ∀ w, ρ x w → w = η x) :
    ∀ w, Den Fresh Bi S L ρ a w → w = ish η a := by
  refine exp_ind (P := fun a => core a = true → (∀ x ∈ pvs a, ∀ w, ρ x w → w = η x) → ∀ w, Den Fresh Bi S L ρ a w → w = ish η a)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ a le_rfl (core_pt hc) hc hρ
  · intro x _ h w hD
    cases hD with
    | other h => simp [known] at h
    | var hD => exact h x (by simp [pvs]) w hD
  · intro e h h' _ _ _ hd _ _ _ w hD; rw [h, ← h']; exact hD.data_eq hd
  · intro es ih hc h w hD
    simp only [core, coreL_iff] at hc; simp only [pvs, pvsL_eq, List.mem_flatMap] at h
    cases hD with
    | other h => simp [known] at h
    | tup hl hD =>
      simp only [ish, ishL_eq]
      exact congrArg _ (List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by
        simp only [List.length_map] at h₂
        rw [List.getElem_map]
        exact ih _ (List.getElem_mem h₂) (hc _ (List.getElem_mem h₂)) (fun x hx => h x ⟨_, List.getElem_mem h₂, hx⟩) _ (hD i h₂ h₁))
  · intro es ih hc h w hD
    simp only [core, coreL_iff] at hc; simp only [pvs, pvsL_eq, List.mem_flatMap] at h
    cases hD with
    | other h => simp [known] at h
    | list hl hD =>
      simp only [ish, ishL_eq]
      exact congrArg _ (List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by
        simp only [List.length_map] at h₂
        rw [List.getElem_map]
        exact ih _ (List.getElem_mem h₂) (hc _ (List.getElem_mem h₂)) (fun x hx => h x ⟨_, List.getElem_mem h₂, hx⟩) _ (hD i h₂ h₁))
  · intro t m e q ih hc h w hD
    cases hD with
    | other h => simp [known] at h
    | inj hD => simp only [ish]; rw [ih hc h _ hD]
  · intro e ih hc h w hD
    cases hD with
    | other h => simp [known] at h
    | some hD => simp only [ish]; rw [ih hc h _ hD]
  · intro t fs ih hc h w hD
    simp only [core, coreF_iff] at hc; simp only [pvs, pvsF_eq, List.mem_flatMap] at h
    cases hD with
    | other h => simp [known] at h
    | str hl hD =>
      simp only [ish, ishF_eq]
      exact congrArg _ (List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by
        simp only [List.length_map] at h₂
        simp only [List.getElem_zipWith, List.getElem_map, ishFd]
        rw [ih _ (List.getElem_mem h₂) (hc _ (List.getElem_mem h₂)) (fun x hx => h x ⟨_, List.getElem_mem h₂, hx⟩) _ (hD i h₂ (by omega))])
  · intro ps q _ _ hc; simp [core] at hc
  · intro b it z t q _ hc; simp [core] at hc

/-! ## Clauses -/

def IfO (p : Prem) : Prop := p = .else_ ∨ ∃ e, p = .if_ e

/-- The premises are conditions or `otherwise`. -/
def IfE (prs : List Prem) : Prop := ∀ p ∈ prs, p = .else_ ∨ ∃ e, p = .if_ e ∧ nom e = true

variable (Fresh Bi S) in
/-- Every condition holds. -/
def PrT (L : List Id) (ρ : Id → Exp → Prop) (prs : List Prem) : Prop := ∀ e, Prem.if_ e ∈ prs → Den Fresh Bi S L ρ e (.bool true)

variable (Fresh Bi S) in
/-- The body gives shapes in `Q` when the patterns match. -/
def AP (Q : Exp → Prop) (qs : List Param) (ems : List ExpMatch) (b : Exp) (prs : List Prem) : Prop :=
  ∀ η, Sh η → Mt η ems → ∀ L ρ, Rk (nm qs) η ρ → PrT Fresh Bi S L ρ prs → ∀ w, Den Fresh Bi S L ρ b w → Q w

variable (Fresh Bi S) in
/-- The clause may be skipped: nothing matches, or a condition is false. -/
def SK (qs : List Param) (ems : List ExpMatch) (prs : List Prem) : Prop :=
  (∀ η, Sh η → ¬ Mt η ems) ∨ ∃ η, Sh η ∧ Mt η ems ∧ ∃ L ρ, Rk (nm qs) η ρ ∧ ∃ e, Prem.if_ e ∈ prs ∧ Den Fresh Bi S L ρ e (.bool false)

/-- Renamings of bound variables. -/
def Ren (Fresh : Id → Prop) : Exp → Exp → Prop := Relation.ReflTransGen fun a b => SubstR Fresh (.exp {} a b)

/-- Renamings, and steps of the arguments and the clauses. -/
def RSt (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (a b : Exp) : Prop :=
  SubstR Fresh (.exp {} a b) ∨ ∃ as cls, a = .match_ as cls ∧
    ((∃ (n : ℕ) (x x' : Arg), as[n]? = some x ∧ Holds Fresh Bi (.stepArg S x (some x')) ∧ b = .match_ (as.set n x') cls) ∨
      ∃ (n : ℕ) (x x' : Clause), cls[n]? = some x ∧ Holds Fresh Bi (.stepClause S x (some x')) ∧ b = .match_ as (cls.set n x'))
def RS (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Exp → Exp → Prop := Relation.ReflTransGen (RSt Fresh Bi S)

/-- The `MATCH` that is left when a clause is skipped. -/
inductive WB (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (Q : Exp → Prop) : Exp → Prop
  | den (h : ∀ e', RS Fresh Bi S e e' → ∀ L ρ w, Den Fresh Bi S L ρ e' w → Q w) : WB Fresh Bi S Q e
  | mt {as : List Exp} {cls : List Clause} (ha : ∀ a ∈ as, core a = true)
      (h : ∀ c ∈ cls, ∃ (ps : List Exp) (e : Exp), c = .mk [] (ps.map .exp) (.mk e []) ∧ (∀ p ∈ ps, core p = true))
      (h' : ∀ (ps : List Exp) (e : Exp), Clause.mk [] (ps.map .exp) (.mk e []) ∈ cls → WB Fresh Bi S Q e) : WB Fresh Bi S Q (.match_ (as.map .exp) cls)

/-- Every value reached from the expression has a shape in `Q`. -/
inductive Gd2 (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (Q : Exp → Prop) : Exp → Prop
  | body (h : ∀ L ρ w, Den Fresh Bi S L ρ e w → Q w) : Gd2 Fresh Bi S Q e
  | wb (h : WB Fresh Bi S Q e) : Gd2 Fresh Bi S Q e
  | cl (F : Flag) {ems : List ExpMatch} {qs : List Param} {rest : List Clause} (hq : ∀ q ∈ qs, isExpParam q = true) (hp : PM Fresh Bi S (· ∈ nm qs) ems) (hn : nom b = true)
      (hpr : (∀ p ∈ prs, IfO p) ∧ IfE prs.tail ∧ ((qs ≠ [] ∨ ems ≠ []) → IfE prs))
      (ha : AP Fresh Bi S Q qs ems b prs)
      (hr : (F.on → SK Fresh Bi S qs ems prs) → WB Fresh Bi S Q (.match_ ((ems.map (·.1)).map .exp) rest)) :
      Gd2 Fresh Bi S Q (.match_ ((ems.map (·.1)).map .exp) (.mk qs ((ems.map (·.2)).map .exp) (.mk b prs) :: rest))

/-! ### Substitution with values -/

theorem subD_nil : SubD {} := ⟨rfl, rfl, by simp⟩

theorem Ren.den (h : Ren Fresh e e') (hn : nom e = true) : nom e' = true ∧ ∀ L ρ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L ρ e w := by
  induction h with
  | refl => exact ⟨hn, fun _ _ _ h => h⟩
  | tail _ h ih =>
    refine ⟨nom_subst h (by simp) ih.1, fun L ρ w hD => ih.2 L ρ w ((den_subst' h subD_nil ih.1 hD).mono ?_)⟩
    rintro x w (⟨e, h, -⟩ | ⟨-, h⟩)
    exacts [by simp at h, h]

/-- The premises after a substitution `s`: each condition is renamed and then substituted. -/
def PrS (Fresh : Id → Prop) (s : Subst) (prs prs' : List Prem) : Prop :=
  List.Forall₂ (fun p p' => (p = .else_ ∧ p' = .else_) ∨ ∃ e e₁ e', p = .if_ e ∧ p' = .if_ e' ∧ Ren Fresh e e₁ ∧ SubstR Fresh (.exp s e₁ e')) prs prs'

theorem refresh_if : ∀ {prs prs' : List Prem} {s' : Subst}, IfE prs → SubstR Fresh (.refreshPrems prs prs' s') → s' = {} ∧
    List.Forall₂ (fun p p' => (p = .else_ ∧ p' = .else_) ∨ ∃ e e₁, p = .if_ e ∧ p' = .if_ e₁ ∧ Ren Fresh e e₁) prs prs'
  | [], _, _, _, h => by cases h; exact ⟨rfl, .nil⟩
  | p :: prs, _, _, hi, h => by
    cases h with
    | refreshPrems_cons h₁ hl h₂ h₃ =>
      rename_i p' s₁ qrs prs' s₂
      have hs : s₁ = {} ∧ p' = p := by
        rcases hi p (.head _) with rfl | ⟨e, rfl, -⟩ <;> cases h₁ <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hs
      have hq : ∀ i (h₁ : i < prs.length) (h₂ : i < qrs.length), (prs[i] = .else_ ∧ qrs[i] = .else_) ∨ ∃ e e₁, prs[i] = .if_ e ∧ qrs[i] = .if_ e₁ ∧ nom e = true ∧ SubstR Fresh (.exp {} e e₁) := by
        intro i a b
        have h4 := h₂ i a b
        rcases hi _ (.tail _ (List.getElem_mem a)) with h5 | ⟨e, h5, h6⟩
        · rw [h5] at h4
          generalize qrs[i] = q at *
          cases h4; exact .inl ⟨h5, rfl⟩
        · rw [h5] at h4
          generalize qrs[i] = q at *
          cases h4 with | prem_IF h => exact .inr ⟨e, _, h5, rfl, h6, h⟩
      obtain ⟨rfl, h7⟩ := refresh_if (prs := qrs) (fun q hq' => by
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hq'
        rcases hq i (by omega) hi' with ⟨-, h⟩ | ⟨e, e₁, -, h, h8, h9⟩
        exacts [.inl h, .inr ⟨e₁, h, nom_subst h9 (by simp) h8⟩]) h₃
      refine ⟨rfl, .cons ?_ ?_⟩
      · rcases hi _ (.head _) with h | ⟨e, h, -⟩
        exacts [.inl ⟨h, h⟩, .inr ⟨e, e, h, h, .refl⟩]
      · refine List.forall₂_iff_get.mpr ⟨hl.trans h7.length_eq, fun i a b => ?_⟩
        have h10 := (List.forall₂_iff_get.mp h7).2 i (hl ▸ a) b
        simp only [List.get_eq_getElem] at h10 ⊢
        rcases hq i a (hl ▸ a) with ⟨h, h'⟩ | ⟨e, e₁, h, h', -, h9⟩
        · rcases h10 with ⟨-, h11⟩ | ⟨e, e₁, h11, -⟩
          · exact .inl ⟨h, h11⟩
          · rw [h'] at h11; cases h11
        · rcases h10 with ⟨h11, -⟩ | ⟨e₂, e₃, h11, h12, h13⟩
          · rw [h'] at h11; cases h11
          · rw [h'] at h11; cases h11; exact .inr ⟨e, e₃, h, h12, .head h9 h13⟩
termination_by prs => prs.length

theorem ifE_subst {s : Subst} (h : IfE prs) (h' : SubstR Fresh (.expprems s (.mk b prs) epr')) :
    ∃ b' prs', epr' = .mk b' prs' ∧ SubstR Fresh (.exp s b b') ∧ PrS Fresh s prs prs' := by
  cases h' with
  | expprems h₁ h₂ hl h₃ =>
    obtain ⟨rfl, h4⟩ := refresh_if h h₁
    rw [show s ++ ({} : Subst) = s from by show Subst.mk _ _ _ _ = _; simp] at h₂
    refine ⟨_, _, rfl, h₂, List.forall₂_iff_get.mpr ⟨h4.length_eq.trans hl, fun i a b => ?_⟩⟩
    have h5 := (List.forall₂_iff_get.mp h4).2 i a (by omega)
    have h6 := h₃ i (by omega) b
    simp only [List.get_eq_getElem] at h5 ⊢
    rcases h5 with ⟨h7, h8⟩ | ⟨e, e₁, h7, h8, h9⟩
    · rw [h8] at h6
      generalize (_ : List Prem)[i]'b = q at h6 ⊢
      cases h6; exact .inl ⟨h7, rfl⟩
    · rw [h8] at h6
      generalize (_ : List Prem)[i]'b = q at h6 ⊢
      cases h6 with | prem_IF h => exact .inr ⟨e, e₁, _, h7, rfl, h9, h⟩

/-- What the conditions after a substitution say about the conditions before it. -/
theorem PrS.back {s : Subst} (h : PrS Fresh s prs prs') (hi : IfE prs) (hs : SubD s) (hv : ∀ x a, (x, a) ∈ s.exp → noc a = true) :
    IfE prs' ∧ (∀ L ρ, PrT Fresh Bi S L ρ prs' → True) ∧
    (∀ e, Prem.if_ e ∈ prs → ∃ e', Prem.if_ e' ∈ prs' ∧ ∀ L ρ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L (pull Fresh Bi S L s ρ) e w) ∧
    (∀ e', Prem.if_ e' ∈ prs' → ∃ e, Prem.if_ e ∈ prs ∧ ∀ L ρ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L (pull Fresh Bi S L s ρ) e w) := by
  have key : ∀ i (a : i < prs.length) (b : i < prs'.length), (prs[i] = .else_ ∧ prs'[i] = .else_) ∨ ∃ e e', prs[i] = .if_ e ∧ prs'[i] = .if_ e' ∧ nom e' = true ∧
      ∀ L ρ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L (pull Fresh Bi S L s ρ) e w := by
    intro i a b
    have h1 := (List.forall₂_iff_get.mp h).2 i a b
    simp only [List.get_eq_getElem] at h1
    rcases h1 with h1 | ⟨e, e₁, e', h1, h2, h3, h4⟩
    · exact .inl h1
    · have hn : nom e = true := by
        rcases hi _ (List.getElem_mem a) with h | ⟨e₂, h, h'⟩ <;> rw [h1] at h <;> cases h; exact h'
      obtain ⟨n1, n2⟩ := Ren.den (Bi := Bi) (S := S) h3 hn
      exact .inr ⟨e, e', h1, h2, nom_subst h4 hv n1, fun L ρ w hD => n2 _ _ _ (den_subst' h4 hs n1 hD)⟩
  refine ⟨fun p hp => ?_, fun _ _ _ => trivial, fun e he => ?_, fun e' he => ?_⟩
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
    rcases key i (by rw [h.length_eq]; exact hi') hi' with ⟨-, h⟩ | ⟨e, e', -, h, h', -⟩
    exacts [.inl h, .inr ⟨e', h, h'⟩]
  · obtain ⟨i, hi', hi''⟩ := List.getElem_of_mem he
    rcases key i hi' (by rw [← h.length_eq]; exact hi') with ⟨h1, -⟩ | ⟨e₂, e', h1, h2, -, h3⟩
    · rw [hi''] at h1; cases h1
    · rw [hi''] at h1; cases h1; exact ⟨e', h2 ▸ List.getElem_mem _, h3⟩
  · obtain ⟨i, hi', hi''⟩ := List.getElem_of_mem he
    rcases key i (by rw [h.length_eq]; exact hi') hi' with ⟨-, h1⟩ | ⟨e, e₂, h1, h2, -, h3⟩
    · rw [hi''] at h1; cases h1
    · rw [hi''] at h2; cases h2; exact ⟨e, h1 ▸ List.getElem_mem _, h3⟩

theorem core_noc (h : core a = true) : noc a = true := by
  refine exp_ind (P := fun e => core e = true → noc e = true) (fun x _ => rfl) (fun e _ _ _ _ _ hd _ _ => noc_data hd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ a le_rfl (core_pt h) h
  · intro es ih h; simp only [core, coreL_iff] at h; simp only [noc, nocL_iff]; exact fun e he => ih e he (h e he)
  · intro es ih h; simp only [core, coreL_iff] at h; simp only [noc, nocL_iff]; exact fun e he => ih e he (h e he)
  · intro t m e q ih h; exact ih h
  · intro e ih h; exact ih h
  · intro t fs ih h; simp only [core, coreF_iff] at h; simp only [noc, nocF_iff]; exact fun f hf => ih f hf (h f hf)
  · intro ps q _ _ h; simp [core] at h
  · intro b it z t q _ h; simp [core] at h

/-! ### Patterns without quantified variables -/

def BC (ems : List ExpMatch) : Prop := ∀ p ∈ ems, core p.1 = true ∧ core p.2 = true

def NilJ : J → Prop
  | .stepExpmatchPlain _ ems (some ems') => BC ems → BC ems'
  | .stepExpmatch _ qs ems s qs' (some ems') => qs = [] → BC ems → s = {} ∧ qs' = [] ∧ BC ems'
  | .stepArgmatchPlain _ ams (some ams') => ∀ ems, ams = ems.map tA → BC ems → ∃ ems', ams' = ems'.map tA ∧ BC ems'
  | .stepArgmatch _ qs ams s qs' (some ams') => ∀ ems, qs = [] → ams = ems.map tA → BC ems → s = {} ∧ qs' = [] ∧ ∃ ems', ams' = ems'.map tA ∧ BC ems'
  | _ => True

theorem bc_zip {as ps : List Exp} (h : ∀ a ∈ as, core a = true) (h' : ∀ a ∈ ps, core a = true) : BC (as.zip ps) :=
  fun _ hp => ⟨h _ (List.of_mem_zip hp).1, h' _ (List.of_mem_zip hp).2⟩

theorem nil_all {j : J} (h : Holds Fresh Bi j) : NilJ j := by
  induction h
  case stepExpmatchPlain_ctx1 h _ => exact fun hb => by obtain ⟨a, b⟩ := hb _ (.head _); simpa [BC] using ⟨core_step a h, b⟩
  case stepExpmatchPlain_ctx2 h _ => exact fun hb => by obtain ⟨a, b⟩ := hb _ (.head _); simpa [BC] using ⟨a, core_step b h⟩
  case stepExpmatchPlain_eq => exact fun _ => by simp [BC]
  case stepExpmatchPlain_TUP => exact fun hb => by obtain ⟨a, b⟩ := hb _ (.head _); simp only [core, coreL_iff] at a b; exact bc_zip a b
  case stepExpmatchPlain_LIST_good => exact fun hb => by obtain ⟨a, b⟩ := hb _ (.head _); simp only [core, coreL_iff] at a b; exact bc_zip a b
  case stepExpmatchPlain_INJ_good => exact fun hb => by obtain ⟨a, b⟩ := hb _ (.head _); simpa [BC] using ⟨a, b⟩
  case stepExpmatchPlain_OPT_good_none => exact fun _ => by simp [BC]
  case stepExpmatchPlain_OPT_good_some => exact fun hb => by obtain ⟨a, b⟩ := hb _ (.head _); simpa [BC] using ⟨a, b⟩
  case stepExpmatchPlain_STR =>
    intro hb; obtain ⟨a, b⟩ := hb _ (.head _); simp only [core, coreF_iff] at a b
    refine bc_zip (fun e he => ?_) fun e he => ?_ <;> obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exacts [a f hf, b f hf]
  case stepExpmatch_plain ih => exact fun hq hb => ⟨rfl, hq, ih hb⟩
  case stepExpmatch_ctx hfr hl h₁ hl' h₂ h₃ ih =>
    intro hq hb
    simp only [List.append_eq_nil_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    obtain ⟨rfl, rfl, h4⟩ := ih rfl (fun p hp => by rw [List.mem_singleton.mp hp]; exact hb _ (by simp))
    refine ⟨rfl, by simpa using hl.symm, fun p hp => ?_⟩
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact hb p (by simp [hp])
    · exact h4 p hp
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨a, b⟩ := hb _ (List.mem_append_right _ (.tail _ (List.getElem_mem (hl' ▸ hi))))
      exact ⟨core_subst (h₂ i (hl' ▸ hi) hi) subD_nil a, core_subst (h₃ i (hl' ▸ hi) hi) subD_nil b⟩
  case stepArgmatchPlain_ctx1 h _ =>
    intro ems he hb
    obtain ⟨e, e', rfl, rfl, rfl⟩ := tA_single he
    obtain ⟨a, b⟩ := hb _ (.head _)
    cases h with | stepArg_EXP_ctx h => exact ⟨[(_, e')], rfl, by simpa [BC] using ⟨core_step a h, b⟩⟩
  case stepArgmatchPlain_ctx2 h _ =>
    intro ems he hb
    obtain ⟨e, e', rfl, rfl, rfl⟩ := tA_single he
    obtain ⟨a, b⟩ := hb _ (.head _)
    cases h with | stepArg_EXP_ctx h => exact ⟨[(e, _)], rfl, by simpa [BC] using ⟨a, core_step b h⟩⟩
  case stepArgmatch_plain ih => exact fun ems hq he hb => ⟨rfl, hq, ih ems he hb⟩
  case stepArgmatch_EXP_exp ih =>
    intro ems hq he hb
    obtain ⟨e, e', rfl, h, h'⟩ := tA_single he
    cases h; cases h'
    obtain ⟨a, b, c⟩ := ih hq hb
    exact ⟨a, b, _, rfl, c⟩
  case stepArgmatch_ctx hfr hl h₁ hl' h₂ h₃ ih =>
    intro ems hq he hb
    simp only [List.append_eq_nil_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    obtain ⟨e₁, e₂', rfl, rfl, he2⟩ := List.append_eq_map_iff.mp he
    obtain ⟨e, e₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp he2
    obtain ⟨rfl, rfl, ems', rfl, h4⟩ := ih [e] rfl rfl (fun p hp => by rw [List.mem_singleton.mp hp]; exact hb _ (by simp))
    refine ⟨rfl, by simpa using hl.symm, ?_⟩
    rename_i ams₂' _
    have key : ∀ i (a : i < e₂.length) (b : i < ams₂'.length), ∃ m : ExpMatch, ams₂'[i] = tA m ∧ core m.1 = true ∧ core m.2 = true := by
      intro i a b
      have a1 := h₂ i (by simpa using a) b
      have a2 := h₃ i (by simpa using a) b
      obtain ⟨c1, c2⟩ := hb _ (List.mem_append_right _ (.tail _ (List.getElem_mem a)))
      generalize ams₂'[i] = q at *
      obtain ⟨u, v⟩ := q
      simp only [List.getElem_map, tA] at a1 a2
      cases a1 with | arg_EXP a1 => cases a2 with | arg_EXP a2 =>
      exact ⟨(_, _), rfl, core_subst a1 subD_nil c1, core_subst a2 subD_nil c2⟩
    obtain ⟨ms, h5, h6⟩ := choose_list' (n := ams₂'.length) (P := fun i (m : ExpMatch) => ∀ (b : i < ams₂'.length), ams₂'[i] = tA m ∧ core m.1 = true ∧ core m.2 = true) fun i hi => by
      obtain ⟨m, h⟩ := key i (by simp at hl'; omega) hi; exact ⟨m, fun _ => h⟩
    have h7 : ams₂' = ms.map tA := List.ext_getElem (by simp [h5]) fun i a b => by rw [List.getElem_map]; exact (h6 i (by omega) a).1
    refine ⟨e₁ ++ ems' ++ ms, by simp [h7], fun p hp => ?_⟩
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact hb p (by simp [hp])
    · exact h4 p hp
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact (h6 i hi (by omega)).2
  all_goals first
    | trivial
    | (simp only [NilJ]; done)
    | (intro hb; have := (hb _ (.head _)).2; simp [core] at this; done)
    | (intro _ hb; have := (hb _ (.head _)).2; simp [core] at this; done)
    | (intro ems hq; simp at hq; done)

/-! ### The skipped rest -/

theorem prems_nil {b e' : Exp} {epr' : ExpPrems} {s : Subst} (h : SubstR Fresh (.expprems s (.mk b []) epr')) : ∃ b', epr' = .mk b' [] ∧ SubstR Fresh (.exp s b b') := by
  cases h with
  | expprems h₁ h₂ hl _ =>
    cases h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    exact ⟨_, rfl, by rwa [show s ++ ({} : Subst) = s from by show Subst.mk _ _ _ _ = _; simp] at h₂⟩

/-- The arguments after a substitution. -/
theorem args_subst {s : Subst} {as : List Exp} {as' : List Arg} (hl : (as.map Arg.exp).length = as'.length) (h : All2 (fun a b => SubstR Fresh (.arg s a b)) (as.map .exp) as') :
    ∃ bs : List Exp, as' = bs.map .exp ∧ List.Forall₂ (fun a b => SubstR Fresh (.exp s a b)) as bs := by
  obtain ⟨bs, h1, h2⟩ := choose_list' (n := as'.length) (P := fun i (b : Exp) => ∀ (h₁ : i < as.length) (h₂ : i < as'.length), as'[i] = .exp b ∧ SubstR Fresh (.exp s as[i] b)) fun i hi => by
    have h3 := h i (by omega) hi
    rw [List.getElem_map] at h3
    generalize hg : as'[i] = a at h3
    cases h3 with | arg_EXP h3 => exact ⟨_, fun _ _ => ⟨hg, h3⟩⟩
  simp only [List.length_map] at hl
  refine ⟨bs, List.ext_getElem (by simp [h1]) fun i a b => ?_, List.forall₂_iff_get.mpr ⟨by omega, fun i a b => (h2 i b a (by omega)).2⟩⟩
  rw [List.getElem_map]; exact (h2 i (by omega) (by omega) a).1

theorem arg_set {as : List Exp} {n : ℕ} {a a' : Arg} (hn : (as.map Arg.exp)[n]? = some a) (h : Holds Fresh Bi (.stepArg S a (some a'))) :
    ∃ (hi : n < as.length) (e' : Exp), Holds Fresh Bi (.stepExp S as[n] (some e')) ∧ (as.map Arg.exp).set n a' = (as.set n e').map .exp := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn
  simp only [List.length_map] at hi
  simp only [List.getElem_map] at he; subst he
  cases h with | stepArg_EXP_ctx h => exact ⟨hi, _, h, by simp [List.map_set]⟩

variable {Q : Exp → Prop}

theorem wb_sub (h : WB Fresh Bi S Q e) : ∀ {e'}, SubstR Fresh (.exp {} e e') → WB Fresh Bi S Q e' := by
  induction h with
  | den h => exact fun h' => .den fun e₂ h₂ => h e₂ (.head (.inl h') h₂)
  | @mt as cls ha h h' ih =>
    intro e' hs
    cases hs with
    | exp_MATCH hl h₁ hl' h₂ =>
      rename_i as' cls'
      obtain ⟨bs, rfl, h3⟩ := args_subst hl h₁
      have key : ∀ c' ∈ cls', ∃ (ps : List Exp) (e : Exp), c' = .mk [] (ps.map .exp) (.mk e []) ∧ (∀ p ∈ ps, core p = true) ∧ WB Fresh Bi S Q e := by
        intro c' hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have h4 := h₂ i (by omega) hi
        have hm := List.getElem_mem (l := cls) (n := i) (by omega)
        obtain ⟨ps, e, h5, h6⟩ := h _ hm
        rw [h5] at h4 hm
        have h7 := @ih ps e hm
        generalize cls'[i] = c at h4 ⊢
        cases h4 with
        | clause g₁ _ g₂ _ g₃ g₄ g₅ =>
          cases g₁
          obtain rfl := List.length_eq_zero_iff.mp g₂.symm
          obtain ⟨b', rfl, g₆⟩ := prems_nil (e' := e) g₅
          obtain ⟨qs, rfl, g₇⟩ := args_subst g₃ g₄
          refine ⟨qs, b', rfl, fun p hp => ?_, h7 g₆⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          exact core_subst ((List.forall₂_iff_get.mp g₇).2 j (by rw [g₇.length_eq]; exact hj) hj) subD_nil (h6 _ (List.getElem_mem _))
      refine .mt (fun a ha' => ?_) (fun c hc => by obtain ⟨ps, e, a, b, -⟩ := key c hc; exact ⟨ps, e, a, b⟩) fun ps e hc => ?_
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
        exact core_subst ((List.forall₂_iff_get.mp h3).2 j (by rw [h3.length_eq]; exact hj) hj) subD_nil (ha _ (List.getElem_mem _))
      · obtain ⟨ps', e', a, -, b⟩ := key _ hc
        simp only [Clause.mk.injEq, ExpPrems.mk.injEq, true_and, and_true] at a
        rw [a.2]; exact b

theorem zip_tA {as ps : List Exp} : (as.map Arg.exp).zip (ps.map .exp) = (as.zip ps).map tA := by
  rw [List.zip_map]; rfl

theorem tA_fst (l : List ExpMatch) : (l.map tA).map (·.1) = (l.map (·.1)).map .exp := by simp [tA, Function.comp_def]
theorem tA_snd (l : List ExpMatch) : (l.map tA).map (·.2) = (l.map (·.2)).map .exp := by simp [tA, Function.comp_def]

theorem wb_step {as : List Exp} {cls : List Clause} (ha : ∀ a ∈ as, core a = true)
    (h : ∀ c ∈ cls, ∃ (ps : List Exp) (e : Exp), c = .mk [] (ps.map .exp) (.mk e []) ∧ (∀ p ∈ ps, core p = true) ∧ WB Fresh Bi S Q e)
    (hs : Holds Fresh Bi (.stepExp S (.match_ (as.map .exp) cls) (some e'))) : WB Fresh Bi S Q e' := by
  have mk : ∀ {as : List Exp} {cls : List Clause}, (∀ a ∈ as, core a = true) →
      (∀ c ∈ cls, ∃ (ps : List Exp) (e : Exp), c = .mk [] (ps.map .exp) (.mk e []) ∧ (∀ p ∈ ps, core p = true) ∧ WB Fresh Bi S Q e) → WB Fresh Bi S Q (.match_ (as.map .exp) cls) :=
    fun ha h => .mt ha (fun c hc => by obtain ⟨ps, e, a, b, -⟩ := h c hc; exact ⟨ps, e, a, b⟩) fun ps e hc => by
      obtain ⟨ps', e', a, -, b⟩ := h _ hc
      simp only [Clause.mk.injEq, ExpPrems.mk.injEq, true_and, and_true] at a
      rw [a.2]; exact b
  generalize hA : as.map Arg.exp = as₀ at hs
  cases hs with
  | stepExp_MATCH_match hl h₁ h₂ =>
    subst hA
    obtain ⟨ps, e, h3, h4, h5⟩ := h _ (.head _)
    cases h3
    rw [zip_tA] at h₁
    obtain ⟨rfl, rfl, ems', rfl, h6⟩ := nil_all h₁ _ rfl rfl (bc_zip ha h4)
    obtain ⟨b', rfl, h7⟩ := prems_nil (e' := e) h₂
    rw [tA_fst, tA_snd]
    refine mk (by simpa using fun a b hm => (h6 _ hm).1) fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, _, rfl, by simpa using fun a b hm => (h6 _ hm).2, wb_sub h5 h7⟩
    · exact ⟨_, _, rfl, by simpa using fun a b hm => (h6 _ hm).1, mk ha fun c hc => h c (.tail _ hc)⟩
  | stepExp_MATCH_match_fail => subst hA; exact mk ha fun c hc => h c (.tail _ hc)
  | stepExp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ _ hne =>
    obtain ⟨ps, e, h3, -⟩ := h _ (.head _)
    simp only [Clause.mk.injEq] at h3; exact (hne h3.1).elim
  | stepExp_MATCH_true =>
    obtain ⟨ps, e, h3, -, h5⟩ := h _ (.head _)
    simp only [Clause.mk.injEq, ExpPrems.mk.injEq, and_true] at h3
    rw [h3.2.2]; exact h5
  | stepExp_MATCH_false => obtain ⟨ps, e, h3, -⟩ := h _ (.head _); simp at h3
  | stepExp_MATCH_ctx1 hn h' =>
    subst hA
    obtain ⟨hi, e₂, h3, h4⟩ := arg_set hn h'
    rw [h4]
    refine mk (fun a hm => ?_) h
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    exacts [ha a hm, core_step (ha _ (List.getElem_mem hi)) h3]
  | stepExp_MATCH_ctx2 hn h' =>
    subst hA
    refine mk ha fun c hc => ?_
    rcases List.mem_or_eq_of_mem_set hc with hc | rfl
    · exact h c hc
    · obtain ⟨ps, e, rfl, h4, h5⟩ := h _ (List.mem_of_getElem? hn)
      generalize hP : ps.map Arg.exp = ps₀ at h'
      cases h' with
      | stepClause_CLAUSE_ctx1 hn => simp at hn
      | stepClause_CLAUSE_ctx2 hn h' =>
        subst hP
        obtain ⟨hi, e₂, h6, h7⟩ := arg_set hn h'
        rw [h7]
        refine ⟨_, _, rfl, fun a hm => ?_, h5⟩
        rcases List.mem_or_eq_of_mem_set hm with hm | rfl
        exacts [h4 a hm, core_step (h4 _ (List.getElem_mem hi)) h6]

theorem wb_den : ∀ {L : List Id} {ρ : Id → Exp → Prop} {e w : Exp}, Den Fresh Bi S L ρ e w → WB Fresh Bi S Q e → Q w
  | _, _, _, _, hD, .den h => h _ .refl _ _ _ hD
  | _, _, _, _, .mt hs hD, .mt ha h h' =>
    wb_den hD (wb_step ha (fun c hc => by obtain ⟨ps, e, rfl, b⟩ := h c hc; exact ⟨ps, e, rfl, b, h' ps e hc⟩) hs)
  | _, _, _, _, .other hk, .mt _ _ _ => by simp [known] at hk

theorem wb_ctx1 {as : List Arg} {n : ℕ} {a a' : Arg} (hw : WB Fresh Bi S Q (.match_ as cls)) (hn : as[n]? = some a) (h : Holds Fresh Bi (.stepArg S a (some a'))) :
    WB Fresh Bi S Q (.match_ (as.set n a') cls) := by
  generalize hE : Exp.match_ as cls = E at hw
  cases hw with
  | den hw => exact .den fun e' he => hw e' (.head (.inr ⟨as, cls, hE.symm, .inl ⟨n, a, a', hn, h, rfl⟩⟩) he)
  | mt ha h₁ h₂ =>
    cases hE
    exact wb_step ha (fun c hc => by obtain ⟨ps, e, rfl, b⟩ := h₁ c hc; exact ⟨ps, e, rfl, b, h₂ ps e hc⟩) (.stepExp_MATCH_ctx1 hn h)

theorem wb_ctx2 {as : List Arg} {n : ℕ} {c c' : Clause} (hw : WB Fresh Bi S Q (.match_ as cls)) (hn : cls[n]? = some c) (h : Holds Fresh Bi (.stepClause S c (some c'))) :
    WB Fresh Bi S Q (.match_ as (cls.set n c')) := by
  generalize hE : Exp.match_ as cls = E at hw
  cases hw with
  | den hw => exact .den fun e' he => hw e' (.head (.inr ⟨as, cls, hE.symm, .inr ⟨n, c, c', hn, h, rfl⟩⟩) he)
  | mt ha h₁ h₂ =>
    cases hE
    exact wb_step ha (fun c hc => by obtain ⟨ps, e, rfl, b⟩ := h₁ c hc; exact ⟨ps, e, rfl, b, h₂ ps e hc⟩) (.stepExp_MATCH_ctx2 hn h)

/-! ### Changing one pair -/

theorem sc_congr : ∀ {ems ems' : List ExpMatch}, List.Forall₂ (fun a b => pvs b.1 = pvs a.1 ∧ pvs b.2 = pvs a.2) ems ems' → Sc ems → Sc ems'
  | [], _, h, _ => by cases h; trivial
  | m :: ems, _, h, hs => by
    cases h with
    | cons h h' =>
      obtain ⟨h1, h2, h3, h4⟩ := hs
      refine ⟨h.2 ▸ h1, by rw [h.1, h.2]; exact h2, fun q hq x hx => ?_, sc_congr h' h4⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have h5 := (List.forall₂_iff_get.mp h').2 i (by rw [h'.length_eq]; exact hi) hi
      simp only [List.get_eq_getElem] at h5
      rw [h.1, h.2]; exact h3 _ (List.getElem_mem _) x (h5.2 ▸ hx)

theorem pm_set [Flag] {N : Id → Prop} {ems : List ExpMatch} {n : ℕ} (hp : PM Fresh Bi S N ems) (hi : n < ems.length) {m : ExpMatch} (h1 : core m.1 = true ∧ wn Fresh Bi S m.1)
    (h2 : pt m.2 = true ∧ wn Fresh Bi S m.2) (h3 : pvs m.1 = pvs ems[n].1 ∧ pvs m.2 = pvs ems[n].2)
    (h4 : ∀ η, Sh η → (ish η m.1 = ish η m.2 ↔ ish η ems[n].1 = ish η ems[n].2)) :
    PM Fresh Bi S N (ems.set n m) ∧ ∀ η, Sh η → (Mt η (ems.set n m) ↔ Mt η ems) := by
  have hF : List.Forall₂ (fun a b : ExpMatch => pvs b.1 = pvs a.1 ∧ pvs b.2 = pvs a.2) ems (ems.set n m) := by
    refine List.forall₂_iff_get.mpr ⟨by simp, fun i a b => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_set]
    split
    · rename_i h; subst h; exact h3
    · exact ⟨rfl, rfl⟩
  refine ⟨⟨fun p hm => ?_, fun p hm => ?_, sc_congr hF hp.sc, fun p hm x hx => ?_⟩, fun η hη => ⟨fun h p hm => ?_, fun h p hm => ?_⟩⟩
  · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    exacts [hp.l p hm, h1]
  · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    exacts [hp.r p hm, h2]
  · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact hp.n p hm x hx
    · rw [h3.1, h3.2] at hx; exact hp.n _ (List.getElem_mem hi) x hx
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hm
    by_cases hin : n = i
    · subst hin; exact (h4 η hη).mp (h m (List.mem_set hi' _))
    · have := h ((ems.set n m)[i]'(by simpa using hi')) (List.getElem_mem _)
      rwa [List.getElem_set_ne hin] at this
  · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    exacts [h p hm, (h4 η hη).mpr (h _ (List.getElem_mem hi))]

theorem fst_set {ems : List ExpMatch} {n : ℕ} (hi : n < ems.length) (a : Exp) : (ems.map (·.1)).set n a = (ems.set n (a, ems[n].2)).map (·.1) ∧ (ems.set n (a, ems[n].2)).map (·.2) = ems.map (·.2) := by
  refine ⟨by rw [List.map_set], ?_⟩
  rw [List.map_set]; exact List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all
theorem snd_set {ems : List ExpMatch} {n : ℕ} (hi : n < ems.length) (a : Exp) : (ems.map (·.2)).set n a = (ems.set n (ems[n].1, a)).map (·.2) ∧ (ems.set n (ems[n].1, a)).map (·.1) = ems.map (·.1) := by
  refine ⟨by rw [List.map_set], ?_⟩
  rw [List.map_set]; exact List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all

/-! ### Premises -/

/-- What a change of the premises says about the premises before. -/
def PB (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (prs prs' : List Prem) : Prop :=
  (∀ L ρ, PrT Fresh Bi S L ρ prs' → PrT Fresh Bi S L ρ prs) ∧ ∀ L ρ e', Prem.if_ e' ∈ prs' → Den Fresh Bi S L ρ e' (.bool false) → ∃ e, Prem.if_ e ∈ prs ∧ Den Fresh Bi S L ρ e (.bool false)

theorem den_bool {b b' : Bool} (h : Den Fresh Bi S L ρ (.bool b) (.bool b')) : b = b' := by
  cases h with
  | bool => rfl
  | other h => simp [known] at h

theorem prem_step : ∀ {ps : List Prem} {p : Prem} {s : Subst} {o : Option (List Prem)}, Holds Fresh Bi (.stepPrems S ps s o) → ps = [p] → IfO p → ∀ ps', o = some ps' →
    s = {} ∧ ((p = .if_ (.bool true) ∧ ps' = []) ∨ (p = .else_ ∧ ps' = [.if_ (.bool true)]) ∨ ∃ e e', p = .if_ e ∧ ps' = [.if_ e'] ∧ Holds Fresh Bi (.stepExp S e (some e'))) := by
  intro ps p s o h
  generalize hj : J.stepPrems S ps s o = j at h
  induction h generalizing ps p s o with
  | stepPrems_ctx h hr hl hs ih =>
    cases hj
    rintro he hp ps' ⟨⟩
    rename_i pr _ _ prs₂ _ _ _ prs₁
    obtain ⟨rfl, rfl, rfl⟩ : prs₁ = [] ∧ pr = p ∧ prs₂ = [] := by
      match prs₁, he with
      | [], he => simp at he; exact ⟨rfl, he.1, he.2⟩
      | _ :: _, he => simp at he
    cases hr
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    obtain ⟨rfl, h2⟩ := ih rfl rfl hp _ rfl
    exact ⟨rfl, by simpa using h2⟩
  | stepPrems_IF_true => cases hj; rintro ⟨⟩ _ _ ⟨⟩; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | stepPrems_ELSE => cases hj; rintro ⟨⟩ _ _ ⟨⟩; exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  | stepPrems_IF_ctx h _ => cases hj; rintro ⟨⟩ _ _ ⟨⟩; exact ⟨rfl, .inr (.inr ⟨_, _, rfl, rfl, h⟩)⟩
  | _ => first | (cases hj; done) | (cases hj; rintro ⟨⟩ hp; rcases hp with h | ⟨_, h⟩ <;> cases h; done) | (cases hj; rintro _ _ _ ⟨⟩; done)

theorem IfE.o (h : IfE prs) : ∀ p ∈ prs, IfO p := fun p hp => (h p hp).imp id fun ⟨e, h, _⟩ => ⟨e, h⟩

/-! ### Without the condition on annotations -/

mutual
theorem wn_off [F : Flag] (k : ¬ F.on) : ∀ e : Exp, wn Fresh Bi S e
  | .tup es | .list es => by simp only [wn]; exact wnL_off k es
  | .inj t m e q => ⟨⟨trivial, fun _ _ _ _ _ _ _ _ _ _ _ h => (k h).elim, fun _ _ h => (k h).elim⟩, wn_off k e⟩
  | .opt (some e) => by simp only [wn]; exact wn_off k e
  | .str t fs => ⟨⟨trivial, fun _ _ _ _ _ _ _ _ _ _ h => (k h).elim⟩, wnF_off k fs⟩
  | .cat a b => ⟨wn_off k a, wn_off k b⟩
  | .iter b _ eps => ⟨wnb_off k b, wnE_off k eps⟩
  | .opt none | .num _ | .bool _ | .text _ | .var _ | .un .. | .bin .. | .cmp .. | .sel .. | .len _ | .lift _ | .acc .. | .upd .. | .ext .. | .mem .. | .call .. | .cvt .. | .sub .. | .match_ .. => by simp [wn]
theorem wnL_off [F : Flag] (k : ¬ F.on) : ∀ es : List Exp, wnL Fresh Bi S es
  | [] => trivial
  | e :: es => ⟨wn_off k e, wnL_off k es⟩
theorem wnF_off [F : Flag] (k : ¬ F.on) : ∀ fs : List ExpField, wnF Fresh Bi S fs
  | [] => trivial
  | .mk _ e q :: fs => ⟨⟨fun _ _ h => (k h).elim, wn_off k e⟩, wnF_off k fs⟩
theorem wnE_off [F : Flag] (k : ¬ F.on) : ∀ eps : List ExpPull, wnE Fresh Bi S eps
  | [] => trivial
  | .mk _ t e :: eps => ⟨⟨trivial, wn_off k e⟩, wnE_off k eps⟩
theorem wnb_off [F : Flag] (k : ¬ F.on) : ∀ b : Exp, wnb Fresh Bi S b
  | .iter b _ [.mk _ t _] => ⟨trivial, wnb_off k b⟩
  | e => by unfold wnb; split; exacts [⟨trivial, wnb_off k _⟩, trivial]
end

/-! ## Steps -/

theorem no_nil_plain (h : Holds Fresh Bi (.stepArgmatchPlain S [] o)) : False := by cases h
theorem no_nil_match (h : Holds Fresh Bi (.stepArgmatch S qs ams s qs' o)) (he : ams = []) : False := by
  cases h with
  | stepArgmatch_plain h => subst he; exact no_nil_plain h
  | stepArgmatch_plain_fail h => subst he; exact no_nil_plain h
  | _ => simp at he

/-- The shapes of the variables before the substitution `s`. -/
noncomputable def etaB (s : Subst) (η' : Id → Exp) (x : Id) : Exp := open Classical in if h : ∃ a, (x, a) ∈ s.exp then ish η' h.choose else η' x

theorem etaB_in {s : Subst} (hn : (s.exp.map Prod.fst).Nodup) (h : (x, a) ∈ s.exp) : etaB s η' x = ish η' a := by
  have hx : ∃ a, (x, a) ∈ s.exp := ⟨a, h⟩
  have := List.inj_on_of_nodup_map hn hx.choose_spec h rfl
  simp only [Prod.mk.injEq, true_and] at this
  rw [etaB, dif_pos hx, this]
theorem etaB_out {s : Subst} (h : ∀ a, (x, a) ∉ s.exp) : etaB s η' x = η' x := by rw [etaB, dif_neg (by simpa using h)]
theorem etaB_sh {s : Subst} (hs : ∀ x a, (x, a) ∈ s.exp → core a = true) (h : Sh η') : Sh (etaB s η') := by
  intro x; unfold etaB; split
  · rename_i hx; exact ish_core h (hs _ _ hx.choose_spec)
  · exact h x

theorem guess_subD {s : Subst} {qs : List Param} (hq : ∀ q ∈ qs, isExpParam q = true) (hv : ∀ x e, (x, e) ∈ s.exp → IsVal e ∧ ∃ t, Param.exp x t ∈ qs)
    (hd : (∀ x t, (x, t) ∈ s.typ → Param.typ x ∈ qs) ∧ (∀ x y, (x, y) ∈ s.fun_ → ∃ ps t, Param.fun_ x ps t ∈ qs) ∧ (∀ x g, (x, g) ∈ s.gram → ∃ ps t, Param.gram x ps t ∈ qs)) : SubD s := by
  refine ⟨?_, ?_, fun x a h => core_of_data (isVal_data (hv x a h).1)⟩
  · rw [List.eq_nil_iff_forall_not_mem]; rintro ⟨x, t⟩ h
    have := hq _ (hd.1 x t h); simp [isExpParam] at this
  · rw [List.eq_nil_iff_forall_not_mem]; rintro ⟨x, y⟩ h
    obtain ⟨_, _, h⟩ := hd.2.1 x y h
    have := hq _ h; simp [isExpParam] at this

def shT : Id → Exp := fun _ => .bool true
theorem sh_shT : Sh shT := fun _ => rfl

theorem core_red {a b : Arg} (h : Holds Fresh Bi (.reduceArg S a (some b))) : ∀ e v, a = .exp e → b = .exp v → core e = true → IsVal v → pvs e = [] := by
  letI F0 : Flag := ⟨False⟩
  generalize hj : J.reduceArg S a (some b) = j at h
  induction h generalizing a with
  | reduceArg_refl => cases hj; rintro e v rfl h _ hv; cases h; exact (data_ish shT (isVal_data hv)).2
  | reduceArg_step h _ _ ih =>
    cases hj
    rintro e v rfl rfl hc hv
    cases h with
    | stepArg_EXP_ctx h =>
      have h1 := core_ish sh_shT hc (wn_off (F := F0) id e) h
      rw [← h1.2.1]; exact ih rfl _ _ rfl rfl h1.1.1 hv
  | _ => cases hj

theorem sc_nil : ∀ {ems : List ExpMatch}, (∀ p ∈ ems, pvs p.1 = [] ∧ pvs p.2 = []) → Sc ems
  | [], _ => trivial
  | p :: ems, h => ⟨by simp [(h p (.head _)).2], by simp [(h p (.head _)).2], fun q hq x hx => by rw [(h q (.tail _ hq)).2] at hx; simp at hx, sc_nil fun q hq => h q (.tail _ hq)⟩

theorem fst_snd_zip (ems : List ExpMatch) : (ems.map (·.1)).zip (ems.map (·.2)) = ems := by
  induction ems with
  | nil => rfl
  | cons p ems ih => simp [ih]

theorem gd_match {F : Flag} {ems : List ExpMatch} {qs qs' : List Param} {rest : List Clause} {s : Subst} {ams : List ArgMatch} {b : Exp} {prs : List Prem} {epr' : ExpPrems}
    (hq : ∀ q ∈ qs, isExpParam q = true) (hp : PM Fresh Bi S (· ∈ nm qs) ems) (hn : nom b = true) (hpr : IfE prs) (ha : AP Fresh Bi S Q qs ems b prs)
    (hr : (F.on → SK Fresh Bi S qs ems prs) → WB Fresh Bi S Q (.match_ ((ems.map (·.1)).map .exp) rest))
    (h₁ : Holds Fresh Bi (.stepArgmatch S qs (ems.map tA) s qs' (some ams))) (h₂ : SubstR Fresh (.expprems s (.mk b prs) epr')) :
    Gd2 Fresh Bi S Q (.match_ (ams.map (·.1)) [.mk qs' (ams.map (·.2)) epr', .mk [] (ams.map (·.1)) (.mk (.match_ ((ems.map (·.1)).map .exp) rest) [])]) := by
  obtain ⟨ems', rfl, D⟩ := mt_all h₁ (· ∈ nm qs) ems rfl hq hp (fun x _ => Classical.em _)
  obtain ⟨b', prs', rfl, hb, hP⟩ := ifE_subst hpr h₂
  have hsd : SubD s := ⟨D.ty, D.fn, fun x a h => (D.va x a h).1.1⟩
  have hv : ∀ x a, (x, a) ∈ s.exp → noc a = true := fun x a h => core_noc (D.va x a h).1.1
  obtain ⟨p1, -, p2, p3⟩ := hP.back (Bi := Bi) (S := S) hpr hsd hv
  have back : ∀ η', Sh η' → Mt η' ems' → Sh (etaB s η') ∧ Mt (etaB s η') ems ∧ ∀ L ρ, Rk (nm qs') η' ρ → Rk (nm qs) (etaB s η') (pull Fresh Bi S L s ρ) := by
    intro η' hη hm
    refine ⟨etaB_sh hsd.core hη, D.fw η' _ hη ⟨fun x a h => etaB_in D.nd h, fun x _ h => etaB_out h⟩ hm, fun L ρ hk x hx w hw => ?_⟩
    rcases hw with ⟨a, h, hD⟩ | ⟨h, hw⟩
    · rw [etaB_in D.nd h]
      refine den_core (D.va x a h).1.1 (fun y hy w hw => hk y ?_ w hw) w hD
      obtain ⟨p, hp', hy'⟩ := (D.va x a h).2.2 y hy
      exact (D.nx y (hp.n p hp' y (.inl hy'))).resolve_right fun ⟨c, hc⟩ => D.va' x a h y hy c hc
    · rw [etaB_out h]; exact hk x ((D.nx x hx).resolve_right fun ⟨c, hc⟩ => h c hc) w hw
  rw [tA_fst, tA_snd]
  refine .cl F D.ps ⟨D.pm.l, D.pm.r, D.pm.sc, fun p hp x hx => (D.pm.n p hp x hx).elim (fun ⟨h, h'⟩ => (D.nx x h).resolve_right fun ⟨a, ha⟩ => h' a ha) id⟩
    (nom_subst hb hv hn) ⟨p1.o, fun p hp => p1 p (List.mem_of_mem_tail hp), fun _ => p1⟩ (fun η' hη hm L ρ hk ht w hD => ?_) fun hS => ?_
  · obtain ⟨b1, b2, b3⟩ := back η' hη hm
    exact ha _ b1 b2 L _ (b3 L ρ hk) (fun e he => by obtain ⟨e', h, k⟩ := p2 e he; exact k _ _ _ (ht e' h)) w (den_subst' hb hsd hn hD)
  · have hw := hr fun k => by
      rcases hS k with h | ⟨η', hη, hm, L, ρ, hk, e', he, hD⟩
      · exact .inl fun η hη hm => by obtain ⟨η', h1, -, h3, -⟩ := D.bw η hη hm; exact h η' h1 h3
      · obtain ⟨b1, b2, b3⟩ := back η' hη hm
        obtain ⟨e, h, k⟩ := p3 e' he
        exact .inr ⟨_, b1, b2, L, _, b3 L ρ hk, e, h, k _ _ _ hD⟩
    refine .mt (by simpa using fun a b h => (D.pm.l _ h).1) (fun c hc => ?_) fun ps e hc => ?_
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨_, _, rfl, by simpa using fun a b h => (D.pm.l _ h).1⟩
    · simp only [List.mem_singleton, Clause.mk.injEq, ExpPrems.mk.injEq, true_and, and_true] at hc
      rw [hc.2]; exact hw

theorem map_exp_inj {as bs : List Exp} (h : as.map Arg.exp = bs.map .exp) : as = bs :=
  List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) h

theorem step_param {q q' : Param} (hq : isExpParam q = true) (h : Holds Fresh Bi (.stepParam S q (some q'))) : isExpParam q' = true ∧ q'.name = q.name := by
  cases h with
  | stepParam_EXP_ctx h => exact ⟨rfl, rfl⟩
  | _ => simp [isExpParam] at hq

theorem red_exp {a b : Arg} (h : Holds Fresh Bi (.reduceArg S a (some b))) : ∀ e, a = .exp e → ∃ v, b = .exp v := by
  generalize hj : J.reduceArg S a (some b) = j at h
  induction h generalizing a with
  | reduceArg_refl => cases hj; exact fun e h => ⟨e, h⟩
  | reduceArg_step h _ _ ih => cases hj; rintro e rfl; cases h with | stepArg_EXP_ctx h => exact ih rfl _ rfl
  | _ => cases hj

theorem gd2_step (h : Holds Fresh Bi (.stepExp S e (some e'))) (hg : Gd2 Fresh Bi S Q e) : Gd2 Fresh Bi S Q e' := by
  cases hg with
  | body hg => exact .body fun L ρ w hD => hg L ρ w (den_step h hD)
  | wb hg =>
    cases hg with
    | den hg => exact .body fun L ρ w hD => hg _ .refl L ρ w (den_step h hD)
    | mt ha h₁ h₂ => exact .wb (wb_step ha (fun c hc => by obtain ⟨ps, e, rfl, b⟩ := h₁ c hc; exact ⟨ps, e, rfl, b, h₂ ps e hc⟩) h)
  | @cl b prs F ems qs rest hq hp hn hpr ha hr =>
    generalize hA : (ems.map (·.1)).map Arg.exp = as at h
    generalize hB : (ems.map (·.2)).map Arg.exp = ps at h
    cases h with
    | stepExp_MATCH_match hl h₁ h₂ =>
      subst hA hB
      rw [zip_tA, fst_snd_zip] at h₁
      have hne : ems ≠ [] := fun h => no_nil_match h₁ (by simp [h])
      exact gd_match hq hp hn (hpr.2.2 (.inr hne)) ha hr h₁ h₂
    | stepExp_MATCH_match_fail hl h =>
      subst hA hB
      rw [zip_tA, fst_snd_zip] at h
      exact .wb (hr fun k => .inl (mt_all h k _ ems rfl hp))
    | stepExp_MATCH_guess h₁ hv hn' ht hd hl h₂ h₃ hb hra hra' hm hprs hne =>
      subst hA hB
      rename_i s as'' b' prs' bs bs'
      have hpr' := hpr.2.2 (.inl hne)
      have hsd := guess_subD hq hv hd
      have hvn : ∀ x a, (x, a) ∈ s.exp → noc a = true := fun x a h => core_noc (hsd.core x a h)
      obtain ⟨b₂, prs₂, h4, hb', hP⟩ := ifE_subst hpr' h₃
      cases h4
      obtain ⟨p1, -, p2, -⟩ := hP.back (Bi := Bi) (S := S) hpr' hsd hvn
      obtain ⟨ps', rfl, hps⟩ := args_subst hl h₂
      obtain ⟨cl, cr, cn⟩ : (∀ p ∈ ems, core p.1 = true) ∧ (∀ p ∈ ems, pt p.2 = true) ∧ ∀ p ∈ ems, ∀ x, x ∈ pvs p.1 ∨ x ∈ pvs p.2 → x ∈ nm qs :=
        ⟨fun p h => (hp.l p h).1, fun p h => (hp.r p h).1, hp.n⟩
      clear hp hr
      let F0 : Flag := ⟨False⟩
      have hln : ems.length = ps'.length := by simpa using hps.length_eq
      have cov := guess_cov h₁ hq
      have hvp : ∀ x a, (x, a) ∈ s.exp → pvs a = [] := fun x a h => (data_ish shT (isVal_data (hv x a h).1)).2
      have hfst : ∀ p ∈ ems, pvs p.1 = [] := by
        intro p hp'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
        have h5 := hra i (by simpa using hi) (by rw [hb.1]; simpa using hi)
        have h6 := hm i (by rw [hb.1]; simpa using hi) (by rw [hb.2]; simpa using hln ▸ hi)
        simp only [List.getElem_map] at h5
        generalize bs[i]'(by rw [hb.1]; simpa using hi) = x at h5 h6
        generalize bs'[i]'(by rw [hb.2]; simpa using hln ▸ hi) = y at h6
        have h7 : ∃ v, x = .exp v ∧ IsVal v := by
          have := red_exp h5 _ rfl
          obtain ⟨v, rfl⟩ := this
          cases y with
          | exp w => exact ⟨v, rfl, h6.1⟩
          | _ => simp [SameArg] at h6
        obtain ⟨v, rfl, h8⟩ := h7
        exact core_red h5 _ _ rfl rfl (cl _ (List.getElem_mem _)) h8
      have key : ∀ i (h₁ : i < ems.length) (h₂ : i < ps'.length), @PSu F0 Fresh Bi S s ems[i].2 ps'[i] := fun i a c =>
        @pt_subst Fresh Bi S F0 s hsd.typ (fun x a h => ⟨hsd.core x a h, wn_off (F := F0) id a⟩) _ (cr _ (List.getElem_mem a)) (wn_off (F := F0) id _)
          _ (by have := (List.forall₂_iff_get.mp hps).2 i (by simpa using a) c; simpa using this)
      have hsnd : ∀ i (h₁ : i < ems.length) (h₂ : i < ps'.length), pvs ps'[i] = [] := by
        intro i a c
        refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
        rcases (key i a c).2.2.1.2 x hx with ⟨h5, h6⟩ | ⟨z, a', h5, -, h6⟩
        · obtain ⟨a', h7⟩ := cov x (cn _ (List.getElem_mem a) x (.inr h5)); exact h6 a' h7
        · rw [hvp z a' h5] at h6; simp at h6
      obtain ⟨ems', hE1, hE2⟩ : ∃ ems' : List ExpMatch, ems'.map (·.1) = ems.map (·.1) ∧ ems'.map (·.2) = ps' :=
        ⟨(ems.map (·.1)).zip ps', List.map_fst_zip (by simp [hln]), List.map_snd_zip (by simp [hln])⟩
      have hle : ems'.length = ems.length := by simpa using congrArg List.length hE1
      have g1 : ∀ i (h₁ : i < ems'.length) (h₂ : i < ems.length), ems'[i].1 = ems[i].1 := fun i a c => by
        have := List.getElem_of_eq hE1 (i := i) (by simpa using a); simpa using this
      have g2 : ∀ i (h₁ : i < ems'.length) (h₂ : i < ps'.length), ems'[i].2 = ps'[i] := fun i a c => by
        have := List.getElem_of_eq hE2 (i := i) (by simpa using a); simpa using this
      have hnil : ∀ p ∈ ems', pvs p.1 = [] ∧ pvs p.2 = [] := by
        intro p hp'; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
        rw [g1 i hi (by omega), g2 i hi (by omega)]
        exact ⟨hfst _ (List.getElem_mem _), hsnd i (by omega) (by omega)⟩
      rw [← hE1, ← hE2]
      refine .cl F0 (qs := []) (by simp) ⟨fun p hp' => ?_, fun p hp' => ?_, sc_nil hnil, fun p hp' x hx => ?_⟩ (nom_subst hb' hvn hn) ⟨p1.o, fun p hp => p1 p (List.mem_of_mem_tail hp), fun _ => p1⟩
        (fun η' hη hm L ρ hk ht w hD => ?_) fun _ => .mt ?_ (by simp) (by simp)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
        rw [g1 i hi (by omega)]; exact ⟨cl _ (List.getElem_mem _), wn_off (F := F0) id _⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
        rw [g2 i hi (by omega)]; exact ⟨(key i (by omega) (by omega)).1, wn_off (F := F0) id _⟩
      · rw [(hnil p hp').1, (hnil p hp').2] at hx; simp at hx
      · refine ha (etaB s η') (etaB_sh hsd.core hη) (fun p hp' => ?_) L (pull Fresh Bi S L s ρ) (fun x hx w hw => ?_)
          (fun e he => by obtain ⟨e', h, k⟩ := p2 e he; exact k _ _ _ (ht e' h)) w (den_subst' hb' hsd hn hD)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
          have h5 := hm _ (List.getElem_mem (l := ems') (n := i) (by omega))
          rw [g1 i (by omega) hi, g2 i (by omega) (by omega), (key i hi (by omega)).2.2.2 η' _ ⟨fun x a h => etaB_in hn' h, fun x h => etaB_out h⟩] at h5
          rw [← h5]
          exact ish_congr (core_pt (cl _ (List.getElem_mem hi))) fun x hx => by rw [hfst _ (List.getElem_mem hi)] at hx; simp at hx
        · obtain ⟨a, h⟩ := cov x hx
          rcases hw with ⟨c, h', hD⟩ | ⟨h', -⟩
          · rw [etaB_in hn' h']
            exact den_core (hsd.core x c h') (fun y hy => by rw [hvp x c h'] at hy; simp at hy) w hD
          · exact (h' a h).elim
      · rw [hE1]; simpa using fun a b h => cl _ h
    | stepExp_MATCH_true =>
      have : ems = [] := by simpa using hA
      subst this
      exact .body fun L ρ w hD => ha shT sh_shT (by simp [Mt]) L ρ (by simp [Rk, nm]) (by simp [PrT]) w hD
    | stepExp_MATCH_false =>
      have : ems = [] := by simpa using hA
      subst this
      exact .wb (hr fun _ => .inr ⟨shT, sh_shT, by simp [Mt], [], fun _ _ => False, by simp [Rk, nm], _, .head _, .bool⟩)
    | stepExp_MATCH_ctx1 hn' h' =>
      rename_i a a' n
      subst hA hB
      obtain ⟨hi, e₂, h3, h4⟩ := arg_set hn' h'
      have hw := fun k => wb_ctx1 (hr k) hn' h'
      rw [h4] at hw ⊢
      have hi' : n < ems.length := by simpa using hi
      rw [List.getElem_map] at h3
      obtain ⟨a1, a2⟩ := hp.l _ (List.getElem_mem hi')
      obtain ⟨P, Mi⟩ := pm_set hp hi' (m := (e₂, ems[n].2)) (core_ish sh_shT a1 a2 h3).1 (hp.r ems[n] (List.getElem_mem hi')) ⟨(core_ish sh_shT a1 a2 h3).2.1, rfl⟩
        fun η hη => by rw [(core_ish hη a1 a2 h3).2.2]
      rw [(fst_set hi' e₂).1] at hw ⊢
      rw [← (fst_set hi' e₂).2]
      refine .cl F hq P hn ⟨hpr.1, hpr.2.1, fun k => hpr.2.2 (k.imp id fun h h' => h (by subst h'; rfl))⟩ (fun η hη hm => ha η hη ((Mi η hη).mp hm)) fun k => hw fun kF => ?_
      rcases k kF with h | ⟨η, hη, hm, rest⟩
      · exact .inl fun η hη hm => h η hη ((Mi η hη).mpr hm)
      · exact .inr ⟨η, hη, (Mi η hη).mp hm, rest⟩
    | stepExp_MATCH_ctx2 hn' h' =>
      rename_i c c' n
      subst hA
      match n, hn' with
      | n + 1, hn' =>
        subst hB
        exact .cl F hq hp hn hpr ha fun k => wb_ctx2 (hr k) (by simpa using hn') h'
      | 0, hn' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hn'
        subst hn'
        simp only [List.set_cons_zero]
        cases h' with
        | stepClause_CLAUSE_ctx1 hn₂ h =>
          rename_i q q' n
          subst hB
          obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn₂
          obtain ⟨k1, k2⟩ := step_param (hq _ (he ▸ List.getElem_mem hi)) h
          have hnm : nm (qs.set n q') = nm qs := by
            unfold nm; rw [List.map_set, k2, ← he]; exact List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_set, List.getElem_map]; split <;> simp_all
          refine .cl F (fun q hm => ?_) (hnm ▸ hp) hn ⟨hpr.1, hpr.2.1, fun k => hpr.2.2 (k.imp (fun h h' => h (by subst h'; rfl)) id)⟩ (by unfold AP; rw [hnm]; exact ha) (by unfold SK; rw [hnm]; exact hr)
          rcases List.mem_or_eq_of_mem_set hm with hm | rfl
          exacts [hq q hm, k1]
        | stepClause_CLAUSE_ctx2 hn₂ h =>
          rename_i a a' n
          subst hB
          obtain ⟨hi, e₂, h3, h4⟩ := arg_set hn₂ h
          rw [h4]
          have hi' : n < ems.length := by simpa using hi
          rw [List.getElem_map] at h3
          obtain ⟨a1, a2⟩ := hp.r _ (List.getElem_mem hi')
          obtain ⟨j1, j2, j3, j4⟩ := (pt_step _ a1 a2).1 _ h3
          obtain ⟨P, Mi⟩ := pm_set hp hi' (m := (ems[n].1, e₂)) (hp.l ems[n] (List.getElem_mem hi')) ⟨j1, j2⟩ ⟨rfl, j3⟩
            fun η hη => sm_iff (j4 η) (ish_core hη (hp.l _ (List.getElem_mem hi')).1)
          rw [(snd_set hi' e₂).1]
          rw [← (snd_set hi' e₂).2] at hr ⊢
          refine .cl F hq P hn ⟨hpr.1, hpr.2.1, fun k => hpr.2.2 (k.imp id fun h h' => h (by subst h'; rfl))⟩ (fun η hη hm => ha η hη ((Mi η hη).mp hm)) fun k => hr fun kF => ?_
          rcases k kF with h | ⟨η, hη, hm, rest⟩
          · exact .inl fun η hη hm => h η hη ((Mi η hη).mpr hm)
          · exact .inr ⟨η, hη, (Mi η hη).mp hm, rest⟩
        | stepClause_CLAUSE_ctx4 h₁ hr' hl hs h₂ =>
          have : ems = [] := by simpa using hB
          subst this
          obtain ⟨o1, o2, -⟩ := hpr
          obtain ⟨rfl, hc⟩ := prem_step h₁ rfl (o1 _ (.head _)) _ rfl
          simp only [List.tail_cons] at o2
          obtain ⟨b₂, prs₂, h4, hb', hP⟩ := ifE_subst o2 (.expprems hr' h₂ hl hs)
          cases h4
          obtain ⟨p1, -, p2, p3⟩ := hP.back (Bi := Bi) (S := S) o2 subD_nil (by simp)
          have pn : ∀ {L ρ e w}, Den Fresh Bi S L (pull Fresh Bi S L {} ρ) e w → Den Fresh Bi S L ρ e w := fun h => h.mono fun x w h => by
            rcases h with ⟨_, h, -⟩ | ⟨-, h⟩
            exacts [by simp at h, h]
          refine .cl F (ems := []) (qs := []) (by simp) ⟨by simp, by simp, trivial, by simp⟩ (nom_subst hb' (by simp) hn) ⟨fun p hp => ?_, fun p hp => ?_, by simp⟩
            (fun η hη hm L ρ hk ht w hD => ha η hη hm L ρ hk (fun e he => ?_) w (pn (den_subst' hb' subD_nil hn hD))) fun k => hr fun kF => ?_
          · rcases List.mem_append.mp hp with hp | hp
            · rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e, e', -, rfl, -⟩
              · simp at hp
              all_goals (obtain rfl := List.mem_singleton.mp hp; exact .inr ⟨_, rfl⟩)
            · exact p1.o p hp
          · refine p1 p ?_
            rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e, e', -, rfl, -⟩
            · exact List.mem_of_mem_tail (by simpa using hp)
            all_goals simpa using hp
          · rcases List.mem_cons.mp he with rfl | he
            · rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨e₀, e', h, rfl, h5⟩
              · cases h; exact .bool
              · cases h
              · cases h; exact den_step h5 (ht e' (by simp))
            · obtain ⟨e', h, k⟩ := p2 e he
              exact pn (k _ _ _ (ht e' (by simp [h])))
          · rcases k kF with h | ⟨η, hη, hm, L, ρ, hk, e', he, hD⟩
            · exact (h shT sh_shT (by simp [Mt])).elim
            · refine .inr ⟨η, hη, hm, L, ρ, hk, ?_⟩
              rcases List.mem_append.mp he with he | he
              · rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e₀, e₁, rfl, rfl, h5⟩
                · simp at he
                · cases List.mem_singleton.mp he; exact absurd (den_bool hD) (by simp)
                · cases List.mem_singleton.mp he; exact ⟨e₀, .head _, den_step h5 hD⟩
              · obtain ⟨e, h, k⟩ := p3 e' he
                exact ⟨e, .tail _ h, pn (k _ _ _ hD)⟩

theorem gd2_den : ∀ {L : List Id} {ρ : Id → Exp → Prop} {e w : Exp}, Den Fresh Bi S L ρ e w → Gd2 Fresh Bi S Q e → Q w
  | _, _, _, _, hD, .body h => h _ _ _ hD
  | _, _, _, _, hD, .wb h => wb_den hD h
  | _, _, _, _, .mt hs hD, .cl F a b c d e f => gd2_den hD (gd2_step hs (.cl F a b c d e f))
  | _, _, _, _, .other hk, .cl .. => by simp [known] at hk

end

end RuleTr
