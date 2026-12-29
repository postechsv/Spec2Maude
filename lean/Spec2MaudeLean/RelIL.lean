import Spec2MaudeLean.DefIL

/-!
# Relations of the formal IL, one rule at a time

The formal IL gives relations a small-step meaning: `REL x a* : e` steps to the premises of a
guessed rule instance plus `IF (e'' == e)`, and a premise list is reduced in any order, where
reducing one premise renames bound variables in the premises after it. This file turns that
into the usual reading of inference rules:

* `reducePrems_split`: if a premise list reduces to nothing, every premise holds by itself;
* `reducePrems_join`: if every premise holds by itself, the list reduces to nothing;
* `relHolds_sound` / `relHolds_complete`: a relation instance holds iff there is a rule
  instance (`RuleInst`) whose premises all hold.

`PremOk` allows renamings of bound variables (`Ren`: substitution by the empty substitution,
which only refreshes iteration variables); `PremOk₀` does not. So `complete` starts from
`PremOk₀` and `sound` ends in `PremOk`.

`Tame` excludes `LET`, `NOT` and iterated premises with pushes. `FromIL` never produces
pushes; the Wasm scripts use neither `LET` nor `NOT` in rules.
-/

namespace Formal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- No `LET`, `NOT`, or pushes: reducing the premise binds nothing for later premises. -/
def Tame : Prem → Prop
  | .rel .. | .if_ _ | .else_ => True
  | .not _ | .let_ .. => False
  | .iter pr _ _ eqs => eqs = [] ∧ Tame pr

def Rul.prems : Rul → List Prem | .mk _ (.mk _ prs) => prs

def TameStore (S : Store) : Prop :=
  ∀ x d, lookupRel S x = some d → ∀ r ∈ d.ruls, ∀ pr ∈ r.prems, Tame pr

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

theorem all2_mem {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length)
    (h : All2 R l₁ l₂) : ∀ b ∈ l₂, ∃ a ∈ l₁, R a b := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact ⟨_, List.getElem_mem (hl ▸ hi), h i (hl ▸ hi) hi⟩

theorem all2_mem' {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length)
    (h : All2 R l₁ l₂) : ∀ a ∈ l₁, ∃ b ∈ l₂, R a b := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨_, List.getElem_mem (hl ▸ hi), h i hi (hl ▸ hi)⟩

/-! ## Refreshing and substitution keep premises tame -/

theorem refreshPrem_tame (h : SubstR Fresh (.refreshPrem pr pr' s)) (ht : Tame pr) :
    pr' = pr ∧ s = {} := by
  cases h with
  | refreshPrem_REL | refreshPrem_IF | refreshPrem_ELSE => exact ⟨rfl, rfl⟩
  | refreshPrem_LET => exact ht.elim
  | refreshPrem_ITER h =>
    obtain ⟨rfl, -⟩ := ht
    obtain ⟨ss, hl, hs, -, rfl⟩ := h
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    obtain rfl := List.eq_nil_of_length_eq_zero hs
    exact ⟨rfl, rfl⟩

theorem prem_tame : ∀ {pr pr' : Prem} {s : Subst}, SubstR Fresh (.prem s pr pr') → Tame pr → Tame pr'
  | .rel .., _, _, h, _ => by cases h; trivial
  | .if_ _, _, _, h, _ => by cases h; trivial
  | .else_, _, _, h, _ => by cases h; trivial
  | .not _, _, _, _, ht => ht.elim
  | .let_ .., _, _, _, ht => ht.elim
  | .iter pr _ _ eqs, _, _, h, ht => by
    cases h with
    | prem_ITER _ _ _ _ h₃ h₄ _ _ _ hl' _ =>
      obtain ⟨rfl, htp⟩ := ht
      obtain ⟨rfl, -⟩ := refreshPrem_tame h₃ htp
      exact ⟨List.eq_nil_of_length_eq_zero hl'.symm, prem_tame h₄ htp⟩

/-- Renaming of bound variables: substitution by the empty substitution, repeated. -/
def Ren (Fresh : Id → Prop) : Prem → Prem → Prop :=
  Relation.ReflTransGen fun a b => SubstR Fresh (.prem {} a b)

theorem Ren.tame (h : Ren Fresh a b) (ht : Tame a) : Tame b := by
  induction h with
  | refl => exact ht
  | tail _ h ih => exact prem_tame h ih

theorem refreshPrems_tame : ∀ {prs prs' : List Prem} {s : Subst},
    SubstR Fresh (.refreshPrems prs prs' s) → (∀ p ∈ prs, Tame p) →
      s = {} ∧ prs'.length = prs.length ∧ All2 (Ren Fresh) prs prs'
  | [], _, _, h, _ => by cases h; exact ⟨rfl, rfl, fun i h => by simp at h⟩
  | p :: ps, _, _, h, ht => by
    cases h with
    | @refreshPrems_cons _ _ _ _ qrs ps' _ h₁ hl h₂ h₃ =>
      obtain ⟨rfl, rfl⟩ := refreshPrem_tame h₁ (ht p (by simp))
      have hq : ∀ q ∈ qrs, Tame q := fun q hq => by
        obtain ⟨a, ha, hr⟩ := all2_mem hl h₂ q hq
        exact prem_tame hr (ht a (by simp [ha]))
      obtain ⟨rfl, hl', hr⟩ := refreshPrems_tame h₃ hq
      refine ⟨rfl, by simp [hl', hl], ?_⟩
      intro i h₁ h₂'
      cases i with
      | zero => exact .refl
      | succ i =>
        simp only [List.getElem_cons_succ]
        simp at h₁ h₂'
        exact (Relation.ReflTransGen.single (h₂ i h₁ (hl ▸ h₁))).trans (hr i (hl ▸ h₁) h₂')
termination_by prs => prs.length

theorem rule_tame (h : SubstR Fresh (.rule s r r')) (ht : ∀ p ∈ r.prems, Tame p) :
    ∀ p ∈ r'.prems, Tame p := by
  cases h with
  | rule _ _ _ _ h₃ => cases h₃ with
    | expprems h₁ _ hl h₃ =>
      obtain ⟨-, hl', hr⟩ := refreshPrems_tame h₁ ht
      intro p hp
      obtain ⟨a, ha, h⟩ := all2_mem hl h₃ p hp
      obtain ⟨b, hb, h'⟩ := all2_mem hl'.symm hr a ha
      exact prem_tame h (h'.tame (ht b hb))

theorem transposeN_length {xss cols : List (List α)} (h : transposeN n xss = some cols) :
    cols.length = n := by
  unfold transposeN at h
  split at h
  · cases h; simp
  · cases h

/-! ## One step of a premise list -/

theorem stepPrems_shape (hS : TameStore S) : ∀ {prs prs' : List Prem} {s : Subst},
    Holds Fresh Bi (.stepPrems S prs s (some prs')) → (∀ p ∈ prs, Tame p) →
      s = {} ∧ (∀ p ∈ prs', Tame p) ∧
      ∀ p ∈ prs, (∃ p' ∈ prs', Ren Fresh p p') ∨
        ∃ ps, Holds Fresh Bi (.stepPrems S [p] {} (some ps)) ∧ ∀ q ∈ ps, q ∈ prs' := by
  intro prs prs' s h
  generalize hj : J.stepPrems S prs s (some prs') = j at h
  have single : ∀ {p : Prem} {ps : List Prem},
      Holds Fresh Bi (.stepPrems S [p] {} (some ps)) → (∀ q ∈ ps, Tame q) →
      ({} : Subst) = {} ∧ (∀ p ∈ ps, Tame p) ∧ ∀ p' ∈ [p], (∃ q ∈ ps, Ren Fresh p' q) ∨
        ∃ ps', Holds Fresh Bi (.stepPrems S [p'] {} (some ps')) ∧ ∀ q ∈ ps', q ∈ ps := by
    intro p ps h ht
    refine ⟨rfl, ht, fun p' hp' => ?_⟩
    obtain rfl := List.mem_singleton.mp hp'
    exact .inr ⟨ps, h, fun _ h => h⟩
  induction h generalizing prs prs' s with
  | @stepPrems_ctx _ pr s₀ ps prs₂ prs₂' s' prs₂'' prs₁ h hr hl hs ih =>
    cases hj
    intro ht
    obtain ⟨rfl, htp, -⟩ := ih rfl (fun p hp => ht p (by simp at hp; simp [hp]))
    obtain ⟨rfl, hl', hr'⟩ := refreshPrems_tame hr (fun p hp => ht p (by simp [hp]))
    have hren : All2 (Ren Fresh) prs₂ prs₂'' := fun i h₁ h₂ =>
      (hr' i h₁ (hl' ▸ h₁)).tail (hs i (hl' ▸ h₁) h₂)
    refine ⟨rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · exact ht p (by simp [hp])
      · exact htp p hp
      · obtain ⟨a, ha, h⟩ := all2_mem (by omega) hren p hp
        exact h.tame (ht a (by simp [ha]))
    · intro p hp
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · exact .inl ⟨p, by simp [hp], .refl⟩
      · exact .inr ⟨ps, h, fun q hq => by simp [hq]⟩
      · obtain ⟨b, hb, h⟩ := all2_mem' (by omega) hren p hp
        exact .inl ⟨b, by simp [hb], h⟩
  | stepPrems_REL hd ha hl hrs hm hok hv hn hq hr hl' hp he =>
    cases hj
    intro _
    obtain ⟨r, hr₀, hsub⟩ := all2_mem hl hrs _ hm
    have htr := rule_tame hsub (hS _ _ hd r hr₀)
    refine single (.stepPrems_REL hd ha hl hrs hm hok hv hn hq hr hl' hp he) ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨-, hl₂, hr₂⟩ := refreshPrems_tame hr htr
      obtain ⟨a, ha, h⟩ := all2_mem hl' hp q hq
      obtain ⟨b, hb, h'⟩ := all2_mem hl₂.symm hr₂ a ha
      exact prem_tame h (h'.tame (htr b hb))
    · obtain rfl := List.mem_singleton.mp hq; trivial
  | stepPrems_IF_true => cases hj; intro _; exact single .stepPrems_IF_true (by simp)
  | stepPrems_ELSE => cases hj; intro _; exact single .stepPrems_ELSE (by simp [Tame])
  | stepPrems_LET_good | stepPrems_LET_ctx1 | stepPrems_LET_ctx2 | stepPrems_LET_ctx3 =>
    cases hj; intro ht; exact (ht _ (List.mem_singleton.mpr rfl)).elim
  | stepPrems_NOT_true | stepPrems_NOT_false | stepPrems_NOT_ctx =>
    cases hj; intro ht; exact (ht _ (List.mem_singleton.mpr rfl)).elim
  | stepPrems_ITER_QUEST_good_some hl hp hne hr hs hl' he =>
    cases hj; intro ht
    obtain ⟨rfl, htp⟩ := ht _ (List.mem_singleton.mpr rfl)
    obtain ⟨rfl, -⟩ := refreshPrem_tame hr htp
    refine single (.stepPrems_ITER_QUEST_good_some hl hp hne hr hs hl' he) ?_
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact prem_tame hs htp
  | stepPrems_ITER_QUEST_good_none hp hne =>
    cases hj; intro ht
    obtain ⟨rfl, -⟩ := ht _ (List.mem_singleton.mpr rfl)
    exact single (.stepPrems_ITER_QUEST_good_none hp hne) (by simp)
  | stepPrems_ITER_PLUS hl hp h₀ hn =>
    cases hj; intro ht
    have ht0 := ht _ (List.mem_singleton.mpr rfl)
    refine single (.stepPrems_ITER_PLUS hl hp h₀ hn) ?_
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact (show Tame (.iter _ _ _ _) from ht0)
  | stepPrems_ITER_STAR hl hp h₀ hy hyp =>
    cases hj; intro ht
    have ht0 := ht _ (List.mem_singleton.mpr rfl)
    refine single (.stepPrems_ITER_STAR hl hp h₀ hy hyp) ?_
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact (show Tame (.iter _ _ _ _) from ht0)
  | stepPrems_ITER_SUP_good hl hp htr hn₁ hn₂ hn₃ hn₄ hr hs hk he =>
    cases hj; intro ht
    obtain ⟨rfl, htp⟩ := ht _ (List.mem_singleton.mpr rfl)
    refine single (.stepPrems_ITER_SUP_good hl hp htr hn₁ hn₂ hn₃ hn₄ hr hs hk he) ?_
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hc := transposeN_length htr
    have h₁ := hr i (by omega) (by omega)
    obtain ⟨he, -⟩ := refreshPrem_tame h₁ htp
    exact prem_tame (hs i (by omega) (by omega) hi) (he ▸ htp)
  | stepPrems_IF_ctx h => cases hj; intro _; exact single (.stepPrems_IF_ctx h) (by simp [Tame])
  | stepPrems_ITER_ctx2 h =>
    cases hj; intro ht
    have ht0 := ht _ (List.mem_singleton.mpr rfl)
    refine single (.stepPrems_ITER_ctx2 h) ?_
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact (show Tame (.iter _ _ _ _) from ht0)
  | stepPrems_ITER_ctx3 hn h =>
    cases hj; intro ht
    have ht0 := ht _ (List.mem_singleton.mpr rfl)
    refine single (.stepPrems_ITER_ctx3 hn h) ?_
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact (show Tame (.iter _ _ _ _) from ht0)
  | stepPrems_ITER_ctx4 hn h =>
    cases hj; intro ht
    obtain ⟨rfl, -⟩ := ht _ (List.mem_singleton.mpr rfl)
    simp at hn
  | @stepPrems_ITER_ctx1 _ pr s₁ pr' eqs eqs' it eps h hl hs ih =>
    cases hj; intro ht
    obtain ⟨rfl, htp⟩ := ht _ (List.mem_singleton.mpr rfl)
    obtain ⟨-, h₂, -⟩ := ih rfl (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact htp)
    refine single (.stepPrems_ITER_ctx1 h hl hs) ?_
    intro q hq; obtain rfl := List.mem_singleton.mp hq
    exact ⟨List.eq_nil_of_length_eq_zero hl.symm, h₂ _ (List.mem_singleton.mpr rfl)⟩
  | _ => cases hj

/-! ## Premises that hold -/

/-- The premise reduces to nothing by itself, up to renaming of bound variables. -/
inductive PremOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Prem → Prop
  | step (h : Holds Fresh Bi (.stepPrems S [pr] {} (some prs))) (h' : ∀ q ∈ prs, PremOk Fresh Bi S q) :
      PremOk Fresh Bi S pr
  | ren (h : SubstR Fresh (.prem {} pr pr')) (h' : PremOk Fresh Bi S pr') : PremOk Fresh Bi S pr

/-- The premise reduces to nothing by itself. -/
inductive PremOk₀ (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Prem → Prop
  | step (h : Holds Fresh Bi (.stepPrems S [pr] {} (some prs))) (h' : ∀ q ∈ prs, PremOk₀ Fresh Bi S q) :
      PremOk₀ Fresh Bi S pr

theorem PremOk₀.toOk (h : PremOk₀ Fresh Bi S pr) : PremOk Fresh Bi S pr := by
  induction h with
  | step h _ ih => exact .step h ih

theorem PremOk.ofRen (h : Ren Fresh a b) (h' : PremOk Fresh Bi S b) : PremOk Fresh Bi S a := by
  induction h with
  | refl => exact h'
  | tail _ h ih => exact ih (.ren h h')

/-- **Split.** If a premise list reduces to nothing, every premise holds by itself. -/
theorem reducePrems_split (hS : TameStore S) {prs : List Prem}
    (h : ReducePrems Fresh Bi S prs (some [])) (ht : ∀ p ∈ prs, Tame p) :
    ∀ p ∈ prs, PremOk Fresh Bi S p := by
  unfold ReducePrems at h
  generalize hj : J.reducePrems S prs (some []) = j at h
  induction h generalizing prs with
  | reducePrems_refl => cases hj; simp
  | reducePrems_step h₁ _ _ ih =>
    cases hj
    obtain ⟨-, ht', hs⟩ := stepPrems_shape hS h₁ ht
    have hok := ih ht' rfl
    intro p hp
    rcases hs p hp with ⟨p', hp', hr⟩ | ⟨ps, hst, hsub⟩
    · exact .ofRen hr (hok p' hp')
    · exact .step hst fun q hq => hok q (hsub q hq)
  | _ => cases hj

theorem ReducePrems.trans' {prs prs' : List Prem} {r : Option (List Prem)}
    (h : ReducePrems Fresh Bi S prs (some prs')) (h' : ReducePrems Fresh Bi S prs' r) :
    ReducePrems Fresh Bi S prs r := by
  unfold ReducePrems at h h' ⊢
  generalize hj : J.reducePrems S prs (some prs') = j at h
  induction h generalizing prs with
  | reducePrems_refl => cases hj; exact h'
  | reducePrems_step h₁ _ _ ih => cases hj; exact .reducePrems_step h₁ (ih rfl)
  | _ => cases hj

/-- **Join.** Premises that hold by themselves can be reduced together: the last one first,
so no premise is renamed on the way. -/
theorem reducePrems_join {prs : List Prem} (h : ∀ p ∈ prs, PremOk₀ Fresh Bi S p) :
    ReducePrems Fresh Bi S prs (some []) := by
  -- one premise after any prefix
  have one : ∀ {p}, PremOk₀ Fresh Bi S p → ∀ ps, ReducePrems Fresh Bi S (ps ++ [p]) (some ps) := by
    intro p hp
    induction hp with
    | @step pr prs h hall ih =>
      intro ps
      have h₁ : Holds Fresh Bi (.stepPrems S (ps ++ [pr]) ({} ++ {}) (some (ps ++ prs ++ []))) :=
        .stepPrems_ctx h .refreshPrems_nil rfl (fun i h => by simp at h)
      rw [List.append_nil] at h₁
      refine Holds.reducePrems_step h₁ ?_
      clear h₁ h
      induction prs using List.reverseRecOn with
      | nil => simpa using (Holds.reducePrems_refl : Holds Fresh Bi (.reducePrems S ps (some ps)))
      | append_singleton qs q ihq =>
        have h₂ := ih q (by simp) (ps ++ qs)
        rw [← List.append_assoc]
        exact ReducePrems.trans' h₂ (ihq (fun r hr => hall r (by simp [hr])) (fun r hr => ih r (by simp [hr])))
  induction prs using List.reverseRecOn with
  | nil => exact .reducePrems_refl
  | append_singleton ps p ih =>
    exact ReducePrems.trans' (one (h p (by simp)) ps) (ih fun q hq => h q (by simp [hq]))

/-! ## Relations -/

/-- The guess binds the quantified variables only, once each, and to values (GAP G9). -/
def GuessOk (s : Subst) (qs : List Param) : Prop :=
  (∀ x e, (x, e) ∈ s.exp → IsVal e ∧ ∃ t, Param.exp x t ∈ qs) ∧ (s.exp.map Prod.fst).Nodup ∧
    (∀ x t, (x, t) ∈ s.typ → Param.typ x ∈ qs) ∧
    (∀ x y, (x, y) ∈ s.fun_ → ∃ ps t, Param.fun_ x ps t ∈ qs) ∧
    (∀ x g, (x, g) ∈ s.gram → ∃ ps t, Param.gram x ps t ∈ qs)

/-- `prs` are the premises of an instance of a rule of relation `x` for the arguments `e`,
with the equation between the rule's conclusion and `e` last. -/
def RuleInst (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (x : Id) (as : List Arg) (e : Exp)
    (prs : List Prem) : Prop :=
  ∃ ps t ruls s₀ ruls' qs e' prs₀ s prs₁ s' prs₂ e'',
    lookupRel S x = some ⟨ps, t, ruls⟩ ∧
    SubstR Fresh (.argsForParams as ps s₀) ∧
    ruls.length = ruls'.length ∧ All2 (fun a b => SubstR Fresh (.rule s₀ a b)) ruls ruls' ∧
    Rul.mk qs (.mk e' prs₀) ∈ ruls' ∧
    Holds Fresh Bi (.okSubst (storeenv S) s qs) ∧ GuessOk s qs ∧
    SubstR Fresh (.refreshPrems prs₀ prs₁ s') ∧
    prs₁.length = prs₂.length ∧ All2 (fun a b => SubstR Fresh (.prem s a b)) prs₁ prs₂ ∧
    SubstR Fresh (.exp (s ++ s') e' e'') ∧
    prs = prs₂ ++ [.if_ (.cmp (.poly .eq) e'' e)]

/-- A relation premise only steps to a rule instance. -/
theorem stepRel_inv (h : Holds Fresh Bi (.stepPrems S [.rel x as e] s (some prs))) :
    RuleInst Fresh Bi S x as e prs := by
  generalize hj : J.stepPrems S [.rel x as e] s (some prs) = j at h
  induction h generalizing prs s with
  | @stepPrems_ctx _ pr s₁ ps prs₂ prs₂' s' prs₂'' prs₁ h hr hl hs ih =>
    injection hj with hS hp hs' hps
    subst hS
    obtain ⟨rfl, hq⟩ : prs₁ = [] ∧ prs₂ = [] := by
      have := congrArg List.length hp
      simp at this
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    subst hq
    simp only [List.nil_append, List.cons.injEq, and_true] at hp
    subst hp
    cases hr
    obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
    simp only [List.nil_append, List.append_nil, Option.some.injEq] at hps
    subst hps
    exact ih rfl
  | stepPrems_REL hd ha hl hrs hm hok hv hn hq hr hl' hp he =>
    cases hj
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, ha, hl, hrs, hm, hok, ⟨hv, hn, hq⟩, hr, hl', hp, he, rfl⟩
  | stepPrems_ctx_fail => injection hj with _ _ _ h; cases h
  | _ => cases hj

theorem ruleInst_step (h : RuleInst Fresh Bi S x as e prs) :
    Holds Fresh Bi (.stepPrems S [.rel x as e] {} (some prs)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, ha, hl, hrs, hm, hok, ⟨hv, hn, hq⟩, hr, hl', hp, he, rfl⟩ := h
  exact .stepPrems_REL hd ha hl hrs hm hok hv hn hq hr hl' hp he

/-- **Soundness of the rule reading**: a relation instance that holds is the conclusion of a
rule instance, all of whose premises hold. -/
theorem relHolds_sound (hS : TameStore S) (h : RelHolds Fresh Bi S x as e) :
    ∃ prs, RuleInst Fresh Bi S x as e prs ∧ ∀ p ∈ prs, PremOk Fresh Bi S p := by
  unfold RelHolds ReducePrems at h
  cases h with
  | reducePrems_step h₁ h₂ =>
    obtain ⟨-, ht, -⟩ := stepPrems_shape hS h₁ (by simp [Tame])
    exact ⟨_, stepRel_inv h₁, reducePrems_split hS h₂ ht⟩

/-- **Completeness of the rule reading.** -/
theorem relHolds_complete (h : RuleInst Fresh Bi S x as e prs) (h' : ∀ p ∈ prs, PremOk₀ Fresh Bi S p) :
    RelHolds Fresh Bi S x as e :=
  Holds.reducePrems_step (ruleInst_step h) (reducePrems_join h')

/-! ## Boolean premises -/

/-- A Boolean premise whose expression reduces to `true` holds. -/
theorem premOk₀_if (h : ReduceExp Fresh Bi S e (some (.bool true))) : PremOk₀ Fresh Bi S (.if_ e) := by
  unfold ReduceExp at h
  generalize hj : J.reduceExp S e (some (.bool true)) = j at h
  induction h generalizing e with
  | reduceExp_refl => cases hj; exact .step .stepPrems_IF_true (by simp)
  | reduceExp_step h₁ _ _ ih =>
    cases hj
    exact .step (.stepPrems_IF_ctx h₁) (by intro q hq; obtain rfl := List.mem_singleton.mp hq; exact ih rfl)
  | _ => cases hj

/-- Evaluation of a Boolean to `true`, up to renaming of bound variables on the way. -/
inductive EvalTrue (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Exp → Prop
  | tt : EvalTrue Fresh Bi S (.bool true)
  | step (h : Holds Fresh Bi (.stepExp S e (some e'))) (h' : EvalTrue Fresh Bi S e') : EvalTrue Fresh Bi S e
  | ren (h : SubstR Fresh (.exp {} e e')) (h' : EvalTrue Fresh Bi S e') : EvalTrue Fresh Bi S e

theorem stepIf_inv (h : Holds Fresh Bi (.stepPrems S [.if_ e] s (some prs))) :
    (e = .bool true ∧ prs = []) ∨ ∃ e', Holds Fresh Bi (.stepExp S e (some e')) ∧ prs = [.if_ e'] := by
  generalize hj : J.stepPrems S [.if_ e] s (some prs) = j at h
  induction h generalizing prs s with
  | @stepPrems_ctx _ pr s₁ ps prs₂ prs₂' s' prs₂'' prs₁ h hr hl hs ih =>
    injection hj with hS hp hs' hps
    subst hS
    obtain ⟨rfl, hq⟩ : prs₁ = [] ∧ prs₂ = [] := by
      have := congrArg List.length hp
      simp at this
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    subst hq
    simp only [List.nil_append, List.cons.injEq, and_true] at hp
    subst hp
    cases hr
    obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
    simp only [List.nil_append, List.append_nil, Option.some.injEq] at hps
    subst hps
    exact ih rfl
  | stepPrems_IF_true => cases hj; exact .inl ⟨rfl, rfl⟩
  | stepPrems_IF_ctx h => cases hj; exact .inr ⟨_, h, rfl⟩
  | stepPrems_ctx_fail => injection hj with _ _ _ h; cases h
  | _ => cases hj

/-- A Boolean premise that holds evaluates to `true`. -/
theorem premOk_if (h : PremOk Fresh Bi S (.if_ e)) : EvalTrue Fresh Bi S e := by
  generalize hp : Prem.if_ e = p at h
  induction h generalizing e with
  | step h _ ih =>
    subst hp
    rcases stepIf_inv h with ⟨rfl, -⟩ | ⟨e', hst, rfl⟩
    · exact .tt
    · exact .step hst (ih _ (List.mem_singleton.mpr rfl) rfl)
  | ren h _ ih => subst hp; cases h with | prem_IF h => exact .ren h (ih rfl)

/-- A relation premise that holds: a rule instance, all of whose premises hold. The
arguments are those of the premise up to renaming of bound variables. -/
theorem premOk_rel (h : PremOk Fresh Bi S (.rel x as e)) :
    ∃ as' e' prs, Ren Fresh (.rel x as e) (.rel x as' e') ∧ RuleInst Fresh Bi S x as' e' prs ∧
      ∀ p ∈ prs, PremOk Fresh Bi S p := by
  generalize hp : Prem.rel x as e = p at h
  induction h generalizing as e with
  | step h h' _ => subst hp; exact ⟨as, e, _, .refl, stepRel_inv h, h'⟩
  | ren h _ ih =>
    subst hp
    cases h with
    | prem_REL hl h₁ h₂ =>
      obtain ⟨as', e', prs, hr, hi, hk⟩ := ih rfl
      exact ⟨as', e', prs, .head (.prem_REL hl h₁ h₂) hr, hi, hk⟩

/-- A relation premise whose instance holds. -/
theorem premOk₀_rel (h : RuleInst Fresh Bi S x as e prs) (h' : ∀ p ∈ prs, PremOk₀ Fresh Bi S p) :
    PremOk₀ Fresh Bi S (.rel x as e) := .step (ruleInst_step h) h'

/-! ## `otherwise` -/

/-- The condition of an `otherwise` rule holds if the oracle says so. -/
theorem premOk₀_otherwise {x : Id} {ps : List Param} {t : Typ} {v : Exp}
    (hf : lookupFun S x = some ⟨ps, t, []⟩) (hv : IsVal v) (h : Bi x [.exp v] (.bool true)) :
    PremOk₀ Fresh Bi S (.if_ (.call x [.exp v])) :=
  .step (.stepPrems_IF_ctx (.stepExp_CALL_builtin hf (by simpa using hv) h (.bool _)))
    (by intro q hq; obtain rfl := List.mem_singleton.mp hq; exact .step .stepPrems_IF_true (by simp))

/-- The states of the evaluation of `$x(v)` for a definition `x` without clauses. -/
def OtherwiseSt (Bi : Builtins) (x : Id) (v : Exp) : Exp → Prop
  | .call y as => y = x ∧ ∃ v', as = [.exp v'] ∧ DefIL.isData v' = true ∧ DefIL.strip v' = DefIL.strip v
  | .match_ _ cls => cls = []
  | .bool _ => ∃ v', IsVal v' ∧ DefIL.strip v' = DefIL.strip v ∧ Bi x [.exp v'] (.bool true)
  | _ => False

/-- ... and only if: up to the annotations of `v`, which evaluation may rewrite. -/
theorem premOk_otherwise {x : Id} {ps : List Param} {t : Typ} {v : Exp}
    (hf : lookupFun S x = some ⟨ps, t, []⟩) (hb : ∀ as r, Bi x as r → r = .bool true) (hv : IsVal v)
    (h : PremOk Fresh Bi S (.if_ (.call x [.exp v]))) :
    ∃ v', IsVal v' ∧ SameVal v v' ∧ Bi x [.exp v'] (.bool true) := by
  have key : ∀ {e}, EvalTrue Fresh Bi S e → OtherwiseSt Bi x v e →
      ∃ v', IsVal v' ∧ DefIL.strip v' = DefIL.strip v ∧ Bi x [.exp v'] (.bool true) := by
    intro e h
    induction h with
    | tt => exact id
    | @step e e' h _ ih =>
      intro hs
      apply ih
      cases e with
      | call y as =>
        obtain ⟨rfl, v', rfl, hd, hst⟩ := hs
        cases h with
        | stepExp_CALL_apply h _ => rw [hf] at h; cases h; rfl
        | stepExp_CALL_builtin h ha hbi _ =>
          obtain ⟨e, he, hve⟩ := ha _ (List.mem_singleton.mpr rfl)
          cases he
          obtain rfl := hb _ _ hbi
          exact ⟨_, hve, hst, hbi⟩
        | @stepExp_CALL_ctx _ _ _ _ _ n hn h =>
          obtain ⟨rfl, rfl⟩ : n = 0 ∧ _ := by
            cases n with
            | zero => exact ⟨rfl, (Option.some.inj hn).symm⟩
            | succ n => simp at hn
          obtain ⟨e, rfl, hd', hst'⟩ := DefIL.data_stepJ (j := .stepArg S _ (some _)) h _ rfl hd
          exact ⟨rfl, e, rfl, hd', hst'.trans hst⟩
      | match_ as cls =>
        obtain rfl : cls = [] := hs
        cases h <;> first | rfl | simp_all [OtherwiseSt]
      | bool b => cases h
      | _ => exact hs.elim
    | @ren e e' h _ ih =>
      intro hs
      apply ih
      cases e with
      | call y as =>
        obtain ⟨rfl, v', rfl, hd, hst⟩ := hs
        cases h with
        | exp_CALL h₁ hl h₂ =>
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl.symm)
          have ha := h₂ 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at ha
          cases ha with
          | arg_EXP h =>
            obtain ⟨hd', hst'⟩ := DefIL.data_subst h hd
            refine ⟨?_, _, rfl, hd', hst'.trans hst⟩
            cases h₁ with
            | inl h => simp [lookup] at h
            | inr h => exact h.2
      | match_ as cls =>
        obtain rfl : cls = [] := hs
        cases h with
        | exp_MATCH _ _ hl _ => exact List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
      | bool b => cases h; exact hs
      | _ => exact hs.elim
  obtain ⟨v', h₁, h₂, h₃⟩ := key (premOk_if h) ⟨rfl, v, rfl, DefIL.isVal_data hv, rfl⟩
  exact ⟨v', h₁, DefIL.strip_sameVal hv h₁ h₂.symm, h₃⟩

end

end Formal
