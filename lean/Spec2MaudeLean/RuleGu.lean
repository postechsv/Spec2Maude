import Spec2MaudeLean.RuleIns

/-!
# The instances of a rule (step 13 of `PLAN.md`)

For a rule with quantified variables `qv`, conclusion `e` and at most one premise (`cs`):

* `inst_inv`: an instance replaces each variable by at most one value.
* `inst_ex`: any well-typed values for the variables give an instance.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The quantifiers `y : τ`. -/
def qps (qv : List (Id × Typ)) : List Param := qv.map fun q => .exp q.1 q.2

/-- The renaming `ys` for `L`. -/
def ren (L ys : List Id) : Subst := { exp := L.zip (ys.map .var) }

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

theorem subst_app_nil (s : Subst) : s ++ ({} : Subst) = s := by
  show Subst.mk _ _ _ _ = _; simp
theorem subst_nil_app (s : Subst) : ({} : Subst) ++ s = s := rfl

theorem param_same {s : Subst} (hs : s.typ = []) {q : Id × Typ} (ht : TyOk S q.2) {p' : Param}
    (h : SubstR Fresh (.param s (.exp q.1 q.2) p')) : p' = .exp q.1 q.2 := by
  cases h with | param_EXP h => rw [tyOk_subst_inv ht hs h]

theorem params_same {s : Subst} (hs : s.typ = []) {qv : List (Id × Typ)} (ht : ∀ q ∈ qv, TyOk S q.2) {ps : List Param}
    (hl : (qps qv).length = ps.length) (h : All2 (fun a b => SubstR Fresh (.param s a b)) (qps qv) ps) : ps = qps qv := by
  refine List.ext_getElem hl.symm fun i h₁ h₂ => ?_
  have h3 := h i h₂ h₁
  simp only [qps, List.length_map] at h₂
  simp only [qps, List.getElem_map] at h3 ⊢
  exact param_same hs (ht _ (List.getElem_mem h₂)) h3

theorem refresh_inv : ∀ {qv : List (Id × Typ)} {qs' : List Param} {s' : Subst}, (∀ q ∈ qv, TyOk S q.2) →
    SubstR Fresh (.refreshParams (qps qv) qs' s') →
    ∃ ys : List Id, ys.length = qv.length ∧ ys.Nodup ∧ qs' = qps (ys.zip (qv.map (·.2))) ∧ s' = ren (qv.map (·.1)) ys
  | [], _, _, _, h => by cases h; exact ⟨[], rfl, .nil, rfl, rfl⟩
  | q :: qv, _, _, ht, h => by
    cases h with
    | refreshParams_cons h₁ hd hl h₂ h₃ =>
      obtain ⟨y, ⟨-, rfl⟩, rfl⟩ := h₁
      have := params_same (S := S) (s := { exp := [(q.1, .var y)] }) rfl (fun q hq => ht q (by simp [hq])) hl h₂
      subst this
      obtain ⟨ys, h4, h5, rfl, rfl⟩ := refresh_inv (fun q hq => ht q (by simp [hq])) h₃
      refine ⟨y :: ys, by simp [h4], ?_, rfl, rfl⟩
      refine List.nodup_cons.mpr ⟨fun hm => hd ?_, h5⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      refine List.mem_map.mpr ⟨.exp ys[i] (qv[i]'(by omega)).2, List.mem_map.mpr ⟨(ys[i], (qv[i]'(by omega)).2), ?_, rfl⟩, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

/-- Premises of the covered rules are not changed by refreshing. -/
theorem refreshIf_inv {cs : List Exp} (hc : cs.length ≤ 1) (h : SubstR Fresh (.refreshPrems (cs.map .if_) prs' s')) :
    prs' = cs.map .if_ ∧ s' = {} := by
  match cs, hc with
  | [], _ => cases h; exact ⟨rfl, rfl⟩
  | [c], _ =>
    cases h with
    | refreshPrems_cons h₁ hl _ h₃ =>
      cases h₁
      obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
      cases h₃; exact ⟨rfl, rfl⟩

theorem ifs_inv {s : Subst} : ∀ {cs : List Exp} {prs : List Prem}, (cs.map Prem.if_).length = prs.length →
    All2 (fun a b => SubstR Fresh (.prem s a b)) (cs.map .if_) prs →
    ∃ cs', prs = cs'.map .if_ ∧ cs.length = cs'.length ∧ All2 (fun a b => SubstR Fresh (.exp s a b)) cs cs'
  | [], [], _, _ => ⟨[], rfl, rfl, fun _ h => by simp at h⟩
  | c :: cs, p :: prs, hl, h => by
    obtain ⟨cs', h1, h2, h3⟩ := ifs_inv (cs := cs) (prs := prs) (by simpa using hl) fun i a b =>
      h (i + 1) (by simpa using a) (by simpa using b)
    have h4 := h 0 (by simp) (by simp)
    simp only [List.map_cons, List.getElem_cons_zero] at h4
    cases h4 with
    | @prem_IF _ _ c' h4 =>
      refine ⟨c' :: cs', by simp [h1], by simp [h2], fun i a b => ?_⟩
      cases i with
      | zero => exact h4
      | succ i => exact h3 i (by simpa using a) (by simpa using b)

theorem ifs_mk {s : Subst} {cs cs' : List Exp} (h : All2 (fun a b => SubstR Fresh (.exp s a b)) cs cs') :
    All2 (fun a b => SubstR Fresh (.prem s a b)) (cs.map .if_) (cs'.map .if_) := fun i a b => by
  simp only [List.getElem_map]; exact .prem_IF (h i (by simpa using a) (by simpa using b))

theorem rule_inv {qv : List (Id × Typ)} {e : Exp} {cs : List Exp} (ht : ∀ q ∈ qv, TyOk S q.2) (hc : cs.length ≤ 1)
    (h : SubstR Fresh (.rule {} (.mk (qps qv) (.mk e (cs.map .if_))) (.mk qs (.mk e' prs₀)))) :
    ∃ (ys : List Id) (cs' : List Exp), ys.length = qv.length ∧ ys.Nodup ∧ qs = qps (ys.zip (qv.map (·.2))) ∧
      SubstR Fresh (.exp (ren (qv.map (·.1)) ys) e e') ∧ prs₀ = cs'.map .if_ ∧ cs.length = cs'.length ∧
      All2 (fun a b => SubstR Fresh (.exp (ren (qv.map (·.1)) ys) a b)) cs cs' := by
  cases h with
  | rule h₁ _ hl h₂ h₃ =>
    obtain ⟨ys, h4, h5, rfl, rfl⟩ := refresh_inv ht h₁
    have h6 : ∀ q ∈ ys.zip (qv.map (·.2)), TyOk S q.2 := by
      rintro ⟨a, b⟩ hq
      obtain ⟨q, hq', rfl⟩ := List.mem_map.mp (List.of_mem_zip hq).2
      exact ht q hq'
    have := params_same rfl h6 hl h₂; subst this
    rw [subst_nil_app] at h₃
    cases h₃ with
    | expprems h7 h8 h9 h10 =>
      obtain ⟨rfl, rfl⟩ := refreshIf_inv hc h7
      rw [subst_app_nil] at h8
      obtain ⟨cs', rfl, h11, h12⟩ := ifs_inv h9 h10
      exact ⟨ys, cs', h4, h5, rfl, h8, rfl, h11, h12⟩

theorem ren_mem {L ys : List Id} (h : (y, a) ∈ (ren L ys).exp) : ∃ i, ∃ (h₁ : i < L.length) (h₂ : i < ys.length),
    y = L[i] ∧ a = .var ys[i] := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  simp only [ren, List.length_zip, List.length_map] at hi
  simp only [ren, List.getElem_zip, List.getElem_map, Prod.mk.injEq] at he
  exact ⟨i, by omega, by omega, he.1.symm, he.2.symm⟩

theorem ren_ok {L ys : List Id} (hl : ys.length = L.length) : SubOk L ys (ren L ys) := by
  refine ⟨rfl, rfl, fun x e h => ?_, fun x e h => ?_, fun y hy => ?_⟩
  · obtain ⟨i, _, _, -, rfl⟩ := ren_mem h; rfl
  · obtain ⟨i, h₁, _, rfl, -⟩ := ren_mem h; exact List.getElem_mem _
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨L[i]'(by omega), List.mem_iff_getElem.mpr ⟨i, by simp [ren]; omega, by simp [ren]⟩⟩

theorem nodup_get {L : List Id} (hn : L.Nodup) {i j : ℕ} {h₁ : i < L.length} {h₂ : j < L.length} (h : L[i] = L[j]) : i = j :=
  (List.Nodup.getElem_inj_iff hn).mp h

theorem nodup_key {l : List (Id × Exp)} (hn : (l.map Prod.fst).Nodup) (h : (x, a) ∈ l) (h' : (x, b) ∈ l) : a = b := by
  have := DefMaude.nodup_map_inj hn _ h _ h' rfl
  exact (Prod.mk.inj this).2

/-- The value of a variable in an instance. -/
structure InsV (V : Id → Exp → Prop) : Prop where
  core : ∀ y a, V y a → core a = true
  val : ∀ y a, V y a → IsVal a ∨ ∃ x, a = .var x
  fn : ∀ y a b, V y a → V y b → a = b

theorem inst_inv {qv : List (Id × Typ)} {e arg : Exp} {cs : List Exp} (ht : ∀ q ∈ qv, TyOk S q.2) (hc : cs.length ≤ 1)
    (hn : (qv.map (·.1)).Nodup) (he : insB (qv.map (·.1)) e = true) (hcs : ∀ c ∈ cs, insB (qv.map (·.1)) c = true)
    (h : InstOf Fresh Bi S (.mk (qps qv) (.mk e (cs.map .if_))) arg prs) :
    ∃ V e₂ cs₂, InsV V ∧ prs = cs₂.map .if_ ++ [.if_ (.cmp (.poly .eq) e₂ arg)] ∧ Ins (qv.map (·.1)) [] V e e₂ ∧
      cs.length = cs₂.length ∧ All2 (Ins (qv.map (·.1)) [] V) cs cs₂ := by
  obtain ⟨qs, e', prs₀, s, prs₁, s', prs₂, e₂, h1, -, hg, h3, h4, h5, h6, rfl⟩ := h
  obtain ⟨ys, cs', hl, hny, rfl, h7, rfl, h8, h9⟩ := rule_inv ht hc h1
  obtain ⟨rfl, rfl⟩ := refreshIf_inv (by omega) h3
  rw [subst_app_nil] at h6
  obtain ⟨cs₂, rfl, h10, h11⟩ := ifs_inv h4 h5
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have qmem : ∀ {p}, p ∈ qps (ys.zip (qv.map (·.2))) → ∃ y ∈ ys, ∃ t, p = .exp y t := by
    intro p hp
    obtain ⟨⟨a, b⟩, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨a, (List.of_mem_zip hq).1, b, rfl⟩
  have hs : SubOk ys [] s := by
    refine ⟨?_, List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, y⟩ h => ?_, fun x e h => core_of_data (isVal_data (g1 x e h).1), fun x e h => ?_, by simp⟩
    · refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, t⟩ h => ?_
      obtain ⟨_, _, _, h⟩ := qmem (g3 x t h); cases h
    · obtain ⟨_, _, h⟩ := g4 x y h; obtain ⟨_, _, _, h⟩ := qmem h; cases h
    · obtain ⟨-, t, h⟩ := g1 x e h
      obtain ⟨_, h, _, h'⟩ := qmem h; cases h'; exact h
  have hr := ren_ok (L := qv.map (·.1)) (ys := ys) (by simpa using hl)
  have step : ∀ {a b c}, insB (qv.map (·.1)) a = true → SubstR Fresh (.exp (ren (qv.map (·.1)) ys) a b) →
      SubstR Fresh (.exp s b c) → Ins (qv.map (·.1)) [] (fun y a => ∃ a₁, SubstR Fresh (.exp (ren (qv.map (·.1)) ys) (.var y) a₁) ∧
        SubstR Fresh (.exp s a₁ a)) a c := by
    intro a b c ha hb hc
    refine ins_step (ins_step (V' := fun y a₁ => SubstR Fresh (.exp (ren (qv.map (·.1)) ys) (.var y) a₁)) (ins_refl ha) hb hr ?_) hc hs ?_
    · rintro y _ a' ⟨-, rfl⟩ h; exact h
    · intro y a a' h h'; exact ⟨a, h, h'⟩
  have isv : ∀ {y a}, SubstR Fresh (.exp (ren (qv.map (·.1)) ys) (.var y) a) → ∃ x, a = .var x := by
    intro y a h
    cases h with
    | exp_VAR_subst h _ => obtain ⟨i, _, _, -, rfl⟩ := ren_mem h; exact ⟨_, rfl⟩
    | exp_VAR => exact ⟨_, rfl⟩
  have key : ∀ {x a}, SubstR Fresh (.exp s (.var x) a) → IsVal a ∨ a = .var x := by
    intro x a h
    cases h with
    | exp_VAR_subst h _ => exact .inl (g1 _ _ h).1
    | exp_VAR => exact .inr rfl
  refine ⟨_, e₂, cs₂, ⟨?_, ?_, ?_⟩, rfl, step he h7 h6, h8.trans h10, fun i a b =>
    step (hcs _ (List.getElem_mem a)) (h9 i a (by omega)) (h11 i (by omega) b)⟩
  · rintro y a ⟨a₁, h, h'⟩
    obtain ⟨x, rfl⟩ := isv h
    rcases key h' with h | rfl
    · exact core_of_data (isVal_data h)
    · rfl
  · rintro y a ⟨a₁, h, h'⟩
    obtain ⟨x, rfl⟩ := isv h
    exact (key h').imp id fun h => ⟨x, h⟩
  · rintro y a b ⟨a₁, h, h'⟩ ⟨b₁, k, k'⟩
    have : a₁ = b₁ := by
      cases h with
      | exp_VAR_subst h _ => cases k with
        | exp_VAR_subst k _ =>
          obtain ⟨i, _, _, h1, rfl⟩ := ren_mem h
          obtain ⟨j, _, _, h2, rfl⟩ := ren_mem k
          obtain rfl := nodup_get hn (h1.symm.trans h2); rfl
        | exp_VAR k => exact absurd h (k _)
      | exp_VAR h => cases k with
        | exp_VAR_subst k _ => exact absurd k (h _)
        | exp_VAR => rfl
    subst this
    obtain ⟨x, rfl⟩ := isv h
    cases h' with
    | exp_VAR_subst h _ => cases k' with
      | exp_VAR_subst k _ => exact nodup_key g2 h k
      | exp_VAR k => exact absurd h (k _)
    | exp_VAR h => cases k' with
      | exp_VAR_subst k _ => exact absurd k (h _)
      | exp_VAR => rfl

theorem inst_ex {qv : List (Id × Typ)} {e arg : Exp} {cs : List Exp} (ht : ∀ q ∈ qv, TyOk S q.2) (hc : cs.length ≤ 1)
    (hn : (qv.map (·.1)).Nodup) (he : insB (qv.map (·.1)) e = true) (hcs : ∀ c ∈ cs, insB (qv.map (·.1)) c = true)
    (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {K : ℕ} (hK : szRul K (.mk (qps qv) (.mk e (cs.map .if_))) < K)
    {η : Id → Exp} (hη : ∀ q ∈ qv, IsVal (η q.1) ∧ Holds Fresh Bi (.okExp (storeenv S) (η q.1) q.2)) :
    ∃ e₂ cs₂, InstOf Fresh Bi S (.mk (qps qv) (.mk e (cs.map .if_))) arg (cs₂.map .if_ ++ [.if_ (.cmp (.poly .eq) e₂ arg)]) ∧
      Ins (qv.map (·.1)) [] (fun y a => y ∈ qv.map (·.1) ∧ a = η y) e e₂ ∧
      cs.length = cs₂.length ∧
      All2 (Ins (qv.map (·.1)) [] fun y a => y ∈ qv.map (·.1) ∧ a = η y) cs cs₂ := by
  obtain ⟨⟨qs, ⟨e', prs₀⟩⟩, h1⟩ := rule_ex hF hK {}
  obtain ⟨ys, cs', hl, hny, rfl, h7, rfl, h8, h9⟩ := rule_inv ht hc h1
  have hsz : szRul K (.mk (qps qv) (.mk e (cs.map .if_))) = szPs K (qps qv) + (szEp K (.mk e (cs.map .if_))) := rfl
  let s : Subst := { exp := ys.zip (qv.map fun q => η q.1) }
  have smem : ∀ {x a}, (x, a) ∈ s.exp → ∃ i, ∃ (h₁ : i < ys.length) (h₂ : i < qv.length), x = ys[i] ∧ a = η qv[i].1 := by
    intro x a h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    simp only [s, List.length_zip, List.length_map] at hi
    simp only [s, List.getElem_zip, List.getElem_map, Prod.mk.injEq] at he
    exact ⟨i, by omega, by omega, he.1.symm, he.2.symm⟩
  have sget : ∀ i (h₁ : i < ys.length) (h₂ : i < qv.length), (ys[i], η qv[i].1) ∈ s.exp := fun i h₁ h₂ =>
    List.mem_iff_getElem.mpr ⟨i, by simp [s]; omega, by simp [s]⟩
  have hs : SubOk ys [] s := by
    refine ⟨rfl, rfl, fun x e h => ?_, fun x e h => ?_, by simp⟩
    · obtain ⟨i, _, h₂, rfl, rfl⟩ := smem h; exact core_of_data (isVal_data (hη _ (List.getElem_mem h₂)).1)
    · obtain ⟨i, _, h, rfl, rfl⟩ := smem h; exact List.getElem_mem _
  have hr := ren_ok (L := qv.map (·.1)) (ys := ys) (by simpa using hl)
  -- the substituted expressions exist
  have ex : ∀ {a b}, szE K a < K → SubstR Fresh (.exp (ren (qv.map (·.1)) ys) a b) → ∃ c, SubstR Fresh (.exp s b c) := by
    intro a b ha hb
    have hz : szE K b = szE K a :=
      (size_keep (K := K) hb) ⟨fun x e h => by obtain ⟨_, _, _, -, rfl⟩ := ren_mem h; exact ⟨_, rfl⟩, by simp [ren], by simp [ren]⟩
    exact subst_ex hF K _ (.E b) le_rfl (by simp only [Syn.sz]; omega) s
  have step : ∀ {a b c}, insB (qv.map (·.1)) a = true → SubstR Fresh (.exp (ren (qv.map (·.1)) ys) a b) →
      SubstR Fresh (.exp s b c) →
      Ins (qv.map (·.1)) [] (fun y a => y ∈ qv.map (·.1) ∧ a = η y) a c := by
    intro a b c ha hb hc
    refine ins_step (ins_step (V' := fun y a₁ => ∃ i, ∃ (h₁ : i < ys.length) (h₂ : i < qv.length), y = qv[i].1 ∧ a₁ = .var ys[i])
      (ins_refl ha) hb hr ?_) hc hs ?_
    · rintro y _ a' ⟨hy, rfl⟩ h
      cases h with
      | exp_VAR_subst h _ =>
        obtain ⟨i, h₁, h₂, h3, h4⟩ := ren_mem h
        exact ⟨i, h₂, by simpa using h₁, by simpa using h3, h4⟩
      | exp_VAR h =>
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        exact absurd (List.mem_iff_getElem.mpr ⟨i, by simp [ren] at hi ⊢; omega, by simp [ren]⟩) (h (.var (ys[i]'(by simp at hi; omega))))
    · rintro y _ a' ⟨i, h₁, h₂, rfl, rfl⟩ h
      refine ⟨List.mem_map.mpr ⟨_, List.getElem_mem h₂, rfl⟩, ?_⟩
      cases h with
      | exp_VAR_subst h _ =>
        obtain ⟨j, h₃, h₄, h5, rfl⟩ := smem h
        obtain rfl := nodup_get hny h5; rfl
      | exp_VAR h => exact absurd (sget i h₁ h₂) (h _)
  have hprs : ∀ {cs : List Exp}, ∀ c ∈ cs, szE K c ≤ szPrs K (cs.map .if_) := by
    intro cs
    induction cs with
    | nil => intro c h; cases h
    | cons a cs ih =>
      intro c h
      simp only [List.map_cons, szPrs, szPr]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih c h; omega
  simp only [hsz, szEp] at hK
  obtain ⟨e₂, h10⟩ := ex (by omega) h7
  obtain ⟨cs₂, h11, h12⟩ := all2_ex (R := fun a b => SubstR Fresh (.exp s a b)) (xs := cs') fun b hb => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := hprs _ (List.getElem_mem (by omega : i < cs.length))
    exact ex (by omega) (h9 i (by omega) hi)
  refine ⟨e₂, cs₂, ?_, step he h7 h10, h8.trans h11, fun i a b =>
    step (hcs _ (List.getElem_mem a)) (h9 i a (by omega)) (h12 i (by omega) b)⟩
  have hrf : SubstR Fresh (.refreshPrems (cs'.map .if_) (cs'.map .if_) {}) := by
    match cs', (by omega : cs'.length ≤ 1) with
    | [], _ => exact .refreshPrems_nil
    | [c], _ => exact .refreshPrems_cons (s₁ := {}) (s := {}) .refreshPrem_IF rfl (fun _ h => by simp at h) .refreshPrems_nil
  have hqs : ∀ i (h₁ : i < (qps (ys.zip (qv.map (·.2)))).length) (h₂ : i < ys.length) (h₃ : i < qv.length),
      (qps (ys.zip (qv.map (·.2))))[i] = .exp ys[i] qv[i].2 := by intro i h₁ h₂ h₃; simp [qps]
  have hln : (qps (ys.zip (qv.map (·.2)))).length = qv.length := by simp [qps, hl]
  refine ⟨_, e', _, s, _, {}, cs₂.map .if_, e₂, h1, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hrf, by simp [h11], ifs_mk h12,
    by rw [subst_app_nil]; exact h10, rfl⟩
  · refine .okSubst (as' := qv.map fun q => .exp (η q.1)) (ps' := qps (ys.zip (qv.map (·.2))))
      (ss := (qps (ys.zip (qv.map (·.2)))).zipWith (fun p q => { exp := [(p.name, η q.1)] }) qv) (by simp [hln]) rfl (by simp [hln]) ?_ ?_ ?_
    · intro i a b
      rw [hqs i a (by omega) (by omega)]
      simp only [List.getElem_map]
      exact .arg_EXP (.exp_VAR_subst (sget i (by omega) (by omega)) (.nodup (by simpa [s, List.map_fst_zip, hl] using hny) (sget i (by omega) (by omega))))
    · intro i a b
      rw [hqs i a (by omega) (by omega)]
      exact .param_EXP (tyOk_subst (ht _ (List.getElem_mem (by omega))) rfl)
    · intro i a b c
      simp only [List.getElem_map, List.getElem_zipWith]
      rw [hqs i b (by omega) (by omega)]
      exact .okArg_EXP (hη _ (List.getElem_mem (by omega))).2
  · intro x a h
    obtain ⟨i, h₁, h₂, rfl, rfl⟩ := smem h
    exact ⟨(hη _ (List.getElem_mem h₂)).1, qv[i].2, List.mem_iff_getElem.mpr ⟨i, by omega, hqs i _ h₁ h₂⟩⟩
  · simpa [s, List.map_fst_zip, hl] using hny
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h

end

end RuleTr
