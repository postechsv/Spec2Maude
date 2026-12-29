import Spec2MaudeLean.FunPe
import Spec2MaudeLean.FunAn
import Spec2MaudeLean.FunIt

/-!
# Conditions that hold at given numbers, in Maude (step H7 of `PLAN.md`)

`tabB`: the numbers at which a definition such as `$signif(32) = 23` has a value. `cj_pos`, `cj_neg`: the Maude condition is
`true` at a number where the IL condition is, and stuck at a number where every comparison calls a definition without a value.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Tables -/

def litC : Clause → Option (ℕ × ℕ)
  | .mk [] [.exp (.num (.nat k))] (.mk (.num (.nat v)) []) => some (k, v)
  | _ => none

/-- The numbers with a value: literal clauses, or a name for another definition. -/
def tabB (S : Store) : ℕ → Id → Option (List (ℕ × ℕ))
  | 0, _ => none
  | j + 1, f => (lookupFun S f).bind fun d => match d.cls with
    | [.mk [.exp N _] [.exp (.var N')] (.mk (.call g [.exp (.var N'')]) [])] => if N == N' && N == N'' then tabB S j g else none
    | [] => none
    | cls => cls.mapM litC

theorem litC_eq (h : litC c = some p) : c = .mk [] (aN p.1) (.mk (nE p.2) []) := by
  unfold litC at h; split at h <;> cases h; rfl

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {n : ℕ}

theorem lits_red : ∀ {l : List (ℕ × ℕ)}, l.lookup n = some k →
    Holds Fresh Bi (.reduceExp S (.match_ (aN n) (l.map fun p => .mk [] (aN p.1) (.mk (nE p.2) []))) (some (nE k)))
  | [], h => by simp at h
  | (a, b) :: l, h => by
    by_cases hn : n = a
    · subst hn
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h; subst h
      exact match_eq_all .exp_num 1 [nE n] [nE n] _ rfl rfl (fun i h₁ h₂ => by simp at h₁; subst h₁; exact .num _) (by simp [IsVal.num]) (by simp [IsVal.num])
    · rw [List.lookup_cons, beq_false_of_ne hn] at h
      exact .reduceExp_step (match_fail_step (vs := [nE n]) (qs := [nE a]) (i := 0) rfl (by simp [IsVal.num]) (by simp [IsVal.num]) (by simp) (by simp) (fun h => by simp at h; cases h; exact hn rfl)) (lits_red h)

theorem lits_none : ∀ {l : List (ℕ × ℕ)}, l.lookup n = none → NCall S n (.match_ (aN n) (l.map fun p => .mk [] (aN p.1) (.mk (nE p.2) [])))
  | [], _ => .nil
  | (a, b) :: l, h => by
    by_cases hn : n = a
    · subst hn; simp at h
    · rw [List.lookup_cons, beq_false_of_ne hn] at h
      exact .lit (Ne.symm hn) (lits_none h)

theorem tab_lits {cls : List Clause} {l : List (ℕ × ℕ)} (h : cls.mapM litC = some l) : cls = l.map fun p => .mk [] (aN p.1) (.mk (nE p.2) []) := by
  induction cls generalizing l with
  | nil => simp at h; subst h; rfl
  | cons c cls ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, h1, l', h2, rfl⟩ := h
    rw [litC_eq h1, ih h2]; rfl

/-- **The table of a definition.** -/
theorem tab_sound : ∀ {j : ℕ} {f : Id} {l : List (ℕ × ℕ)}, tabB S j f = some l →
    (∀ k, l.lookup n = some k → Holds Fresh Bi (.reduceExp S (.call f (aN n)) (some (nE k)))) ∧ (l.lookup n = none → NCall S n (.call f (aN n)))
  | 0, _, _, h => by cases h
  | j + 1, f, l, h => by
    obtain ⟨d, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps, t, cls⟩ := d
    have app : Holds Fresh Bi (.stepExp S (.call f (aN n)) (some (.match_ (aN n) cls))) := .stepExp_CALL_apply hx fun e he => by simp at he; subst he; exact .num _
    simp only at h
    split at h
    · rename_i N τ N' g N''
      split_ifs at h with hN
      simp only [Bool.and_eq_true, beq_iff_eq] at hN
      obtain ⟨rfl, rfl⟩ := hN
      obtain ⟨h1, h2⟩ := tab_sound h
      refine ⟨fun k hk => .reduceExp_step app (.reduceExp_step (.stepExp_MATCH_match (s := { exp := [(N, nE n)] }) (qs' := []) (ams := []) (epr' := .mk (.call g (aN n)) []) rfl .stepArgmatch_EXP ?_) (.reduceExp_step .stepExp_MATCH_true (h1 k hk))), fun hn => .call hx (by simp) (.var (h2 hn))⟩
      refine .expprems .refreshPrems_nil (.exp_CALL (.inr ⟨(by intro y hy; exact List.not_mem_nil (show _ ∈ ([] : List (Id × Id)) from hy)), rfl⟩) rfl (all2_one (.arg_EXP (.exp_VAR_subst (List.mem_append_left _ (List.mem_singleton_self _)) ⟨[], [], rfl, by simp⟩)))) rfl (fun _ h => by simp at h)
    · cases h
    · have hne : cls ≠ [] := by rintro rfl; simp_all
      have := tab_lits h
      subst this
      exact ⟨fun k hk => .reduceExp_step app (lits_red hk), fun hn => .call hx hne (lits_none hn)⟩

/-- The values at `n`. -/
def tabT (S : Store) (n : ℕ) (f : Id) : Option ℕ := (tabB S 4 f).bind (·.lookup n)
theorem tabT_red (h : tabT S n f = some k) : Holds Fresh Bi (.reduceExp S (.call f (aN n)) (some (nE k))) := by
  obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp h; exact (tab_sound h1).1 k h2

/-! ## The value in the IL -/

theorem call_den {a : Exp} (h : Den Fresh Bi S L ρ (.call f (aN n)) w) (ha : Den Fresh Bi S L' ρ' a (nE n)) : Den Fresh Bi S L' ρ' (.call f [.exp a]) w := by
  have two : ∀ {vs : List Arg}, (aN n).length = vs.length → (∀ i (h₁ : i < (aN n).length) (h₂ : i < vs.length) e v, (aN n)[i] = .exp e → vs[i] = .exp v → Den Fresh Bi S L ρ e (strip v)) →
      (∀ i (h₁ : i < (aN n).length) (h₂ : i < vs.length), (∃ e, (aN n)[i] = .exp e) → ∃ v, vs[i] = .exp v) → ∃ v, vs = [.exp v] ∧ strip v = nE n := by
    intro vs hl h1 h2
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl.symm
    obtain ⟨v, hv⟩ := h2 0 (by simp) (by simp) ⟨_, rfl⟩
    simp only [List.getElem_cons_zero] at hv; subst hv
    have := h1 0 (by simp) (by simp) _ v rfl rfl
    exact ⟨v, rfl, by simpa [strip] using this.data_eq rfl⟩
  cases h with
  | other h => simp [known] at h
  | call hl h1 h2 h3 hx h4 =>
    obtain ⟨v, rfl, hv⟩ := two hl h1 h3
    refine .call (vs := [.exp v]) rfl (fun i a b e v' g g' => ?_) h2 (fun i a b _ => ?_) hx h4
    · match i with
      | 0 => simp only [List.getElem_cons_zero, Arg.exp.injEq] at g g'; rw [← g, ← g', hv]; exact ha
      | _ + 1 => simp at a
    · match i with
      | 0 => exact ⟨v, rfl⟩
      | _ + 1 => simp at a
  | callB hl h1 h2 h3 hx hb hr =>
    obtain ⟨v, rfl, hv⟩ := two hl h1 h3
    refine .callB (vs := [.exp v]) rfl (fun i a b e v' g g' => ?_) h2 (fun i a b _ => ?_) hx hb hr
    · match i with
      | 0 => simp only [List.getElem_cons_zero, Arg.exp.injEq] at g g'; rw [← g, ← g', hv]; exact ha
      | _ + 1 => simp at a
    · match i with
      | 0 => exact ⟨v, rfl⟩
      | _ + 1 => simp at a

theorem CV.es_get' : ∀ {l : List CV} {i : ℕ} (h : i < l.length) (h' : i < (CV.es l).length), (CV.es l)[i] = l[i].e
  | _ :: _, 0, _, _ => rfl
  | _ :: l, i + 1, h, h' => by simpa [CV.es] using CV.es_get' (l := l) (i := i) (by simpa using h) (by simpa [CV.es] using h')
theorem CV.es_len : ∀ l : List CV, (CV.es l).length = l.length
  | [] => rfl
  | _ :: l => by simp [CV.es, CV.es_len l]
mutual
theorem CV.nf : ∀ v : CV, strip v.e = v.e
  | .n _ | .z _ | .b _ => rfl
  | .t l => by simp only [CV.e, strip, CV.nfs l]
theorem CV.nfs : ∀ l : List CV, stripL (CV.es l) = CV.es l
  | [] => rfl
  | v :: l => by simp only [CV.es, stripL, v.nf, CV.nfs l]
end

mutual
/-- **The value found by `evC` is the value in the IL.** -/
theorem evC_den {T : Id → Option ℕ} {η : Id → Option CV} (hT : ∀ f k, T f = some k → ∀ L ρ, Den Fresh Bi S L ρ (.call f (aN n)) (nE k)) (hη : ∀ x v, η x = some v → ρ x v.e) :
    ∀ (e : Exp) {v : CV}, evC T n η e = some v → Den Fresh Bi S L ρ e v.e
  | .num (.nat _), _, h | .num (.int _), _, h => by simp only [evC, Option.some.injEq] at h; subst h; exact .num
  | .bool _, _, h => by simp only [evC, Option.some.injEq] at h; subst h; exact .bool
  | .var x, _, h => .var (hη _ _ (by simpa [evC] using h))
  | .bin o a b, v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, w, h2, h3⟩ := h
    have g1 := evC_den (L := L) (ρ := ρ) hT hη a h1
    have g2 := evC_den (L := L) (ρ := ρ) hT hη b h2
    unfold cvBin at h3; split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3 <;> subst h3
    · exact .binNum g1 g2 (by simp [numbin])
    · exact .binNum g1 g2 (by simp [numbin])
    · exact .binBool g1 g2
  | .cmp o a b, v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, w, h2, h3⟩ := h
    have g1 := evC_den (L := L) (ρ := ρ) hT hη a h1
    have g2 := evC_den (L := L) (ρ := ρ) hT hη b h2
    unfold cvCmp at h3; split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3 <;> subst h3
    · exact .cmpNum g1 g2 (by simp [numcmp])
    · exact .cmpNum g1 g2 (by simp [numcmp])
    · exact .cmpNum g1 g2 (by simp [numcmp])
    · exact .eq g1 g2 (by simp [CV.e])
  | .cvt a t t', v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h3⟩ := h
    have g1 := evC_den (L := L) (ρ := ρ) hT hη a h1
    unfold cvCvt at h3; split at h3
    · simp only [Option.some.injEq] at h3; subst h3; exact .cvt g1 (by simp [numcvt, numcvtInt])
    · split_ifs at h3 with h4
      simp only [Option.some.injEq] at h3; subst h3; exact .cvt g1 (by simp [numcvt, numcvtNat, h4])
    · cases h3
  | .sel a i, v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h3⟩ := h
    have g1 := evC_den (L := L) (ρ := ρ) hT hη a h1
    split at h3
    · exact .sel g1 (CV.es_get h3)
    · cases h3
  | .tup es, v, h => by
    simp only [evC, Option.map_eq_some_iff] at h
    obtain ⟨l, h1, rfl⟩ := h
    obtain ⟨hl, h2⟩ := evL_den hT hη es h1
    exact .tup hl h2
  | .call f [.exp a], v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h3⟩ := h
    have g1 := evC_den (L := L) (ρ := ρ) hT hη a h1
    split at h3
    · split_ifs at h3 with h4
      obtain ⟨k, h5, rfl⟩ := Option.map_eq_some_iff.mp h3
      subst h4
      exact call_den (hT f k h5 [] fun _ _ => False) g1
    · cases h3
theorem evL_den {T : Id → Option ℕ} {η : Id → Option CV} (hT : ∀ f k, T f = some k → ∀ L ρ, Den Fresh Bi S L ρ (.call f (aN n)) (nE k)) (hη : ∀ x v, η x = some v → ρ x v.e) :
    ∀ (es : List Exp) {l : List CV}, evL T n η es = some l → es.length = (CV.es l).length ∧ ∀ i (h₁ : i < es.length) (h₂ : i < (CV.es l).length), Den Fresh Bi S L ρ es[i] (CV.es l)[i]
  | [], _, h => by simp only [evL, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ h => by simp at h⟩
  | e :: es, l, h => by
    simp only [evL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, h1, l', h2, rfl⟩ := h
    obtain ⟨a, b⟩ := evL_den hT hη es h2
    refine ⟨by simp [CV.es, a], fun i h₁ h₂ => ?_⟩
    match i with
    | 0 => exact evC_den hT hη e h1
    | i + 1 => exact b i (by simpa using h₁) (by simpa [CV.es] using h₂)
end

theorem tabT_den (h : tabT S n f = some k) (L : List Id) (ρ : Id → Exp → Prop) : Den Fresh Bi S L ρ (.call f (aN n)) (nE k) :=
  den_reduce (tabT_red h) _ _ rfl .num

/-- An expression that calls a definition without a value at `n` has no value. -/
theorem stc_red (h' : Holds Fresh Bi (.reduceExp S e (some e'))) : StC S n e → ¬ IsVal e' := by
  generalize hj : J.reduceExp S e (some e') = j at h'
  induction h' generalizing e with
  | reduceExp_refl => cases hj; exact StC.nv
  | reduceExp_step h _ _ ih => cases hj; exact fun k => ih rfl (stc_step k h)
  | _ => cases hj

/-- `e` has no value at `n`, if it contains such a call. -/
theorem pre_noEV (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {K : ℕ} (hK : szE K e < K) (hi : insB [N] e = true) (h : PreC S n N e) {η : Id → Exp} (hη : η N = nE n) :
    ¬ EV Fresh Bi S [N] η e w := by
  intro hE
  obtain ⟨e', he⟩ := subst_ex hF K _ (.E e) le_rfl hK (vals [(N, natT)] η)
  have h1 := vals_ins (qv := [(N, natT)]) (η := η) (by simp [hη, IsVal.num]) hi he
  obtain ⟨r, ⟨hr, h2⟩, -⟩ := hE.2 _ h1
  exact stc_red h2 (pre_sub h rfl ⟨[], [], by simp [vals, hη], by simp⟩ he) hr

end

/-! ## The condition in Maude -/

/-- `P` is the translation of the conjunction `c`. -/
inductive CjT (R : Rep) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) : Exp → Term → Prop
  | cm (h : CmT R O C c P) : CjT R O C c P
  | and (h₁ : CjT R O C c₁ P₁) (h₂ : CjT R O C c₂ P₂) : CjT R O C (.bin (.bool .and) c₁ c₂) (.app "_and_" [P₁, P₂])
  | and' (h₁ : CjT R O C c₁ P₁) (h₂ : CjT R O C c₂ P₂) : CjT R O C (.bin (.bool .and) c₁ c₂) (.app "_and_" [P₂, P₁])

/-- A stuck condition, up to the axioms. -/
def Lf (M : Module) (E : Engine) (R : Rep) (t : Term) : Prop := ∃ a, NSt M E R a ∧ AxEq M a t

section
variable {M : Module} {E : Engine} {R : Rep} {F : Name → Prop} {fr : Id → Prop} {bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {K : List Name} {T : SrtT} {A : List Id}
  {O : List VE} {σ : Maude.Subst} {C : Id → Name → List Typ → Typ → Prop} {n : ℕ} {κ : Id → Option CV}

theorem lf_ok (hU : NuM M E R F) : AfOk M E "_and_" (Lf M E R) := by
  have ng : ∀ {g as}, g ∈ gone → ¬ Lf M E R (.app g as) := fun hg ⟨a, h, hx⟩ => ng_of hU hg (h.nd _ hg) _ hx.symm
  exact ⟨fun hx ⟨a, h, h'⟩ => ⟨a, h, h'.trans hx⟩, ng (by simp [gone]), ng (by simp [gone]), fun ⟨a, h, hx⟩ hk hs => h.ns _ hk (.ax hx hs), fun ⟨a, h, hx⟩ u hu => h.can u (.ax hx hu)⟩

/-- **The condition is true in Maude.** -/
theorem cj_pos (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ)
    (hκ : ∀ x v, κ x = some v → v.e = strip (η x)) (h : CjT R O C c P) : ∀ {v}, evC (tabT S n) n κ c = some v → ∃ b, v = .b b ∧ EqStar M E (P.subst σ) (boolC b) := by
  induction h with
  | cm h =>
    intro v hv
    have hD : Den fr bi S L (fun y w => w = strip (η y)) _ v.e := evC_den (fun f k h => tabT_den h) hκ _ hv
    rcases cm_eval hU hM hη hO hC h with ⟨b, h1, h2⟩ | ⟨⟨h, hm, hn⟩, -⟩
    · have := h2.1 _ (fun _ _ h => h) _ hD
      refine ⟨b, ?_, h1⟩
      cases v <;> simp [CV.e] at this; rw [this]
    · exact (hz_nov hn hm _ (fun _ _ h => h) _ hD).elim
  | and _ _ ih₁ ih₂ =>
    intro v hv
    simp only [evC, Option.bind_eq_some_iff] at hv
    obtain ⟨u, h1, w, h2, h3⟩ := hv
    obtain ⟨a, rfl, k1⟩ := ih₁ h1
    obtain ⟨b, rfl, k2⟩ := ih₂ h2
    simp only [cvBin, Option.some.injEq] at h3; subst h3
    exact ⟨_, rfl, by simpa only [Term.subst, Term.substs] using (star2 k1 k2).trans' (hU.hN.and a b)⟩
  | and' _ _ ih₁ ih₂ =>
    intro v hv
    simp only [evC, Option.bind_eq_some_iff] at hv
    obtain ⟨u, h1, w, h2, h3⟩ := hv
    obtain ⟨a, rfl, k1⟩ := ih₁ h1
    obtain ⟨b, rfl, k2⟩ := ih₂ h2
    simp only [cvBin, Option.some.injEq] at h3; subst h3
    exact ⟨_, rfl, by rw [Bool.and_comm]; simpa only [Term.subst, Term.substs] using (star2 k2 k1).trans' (hU.hN.and b a)⟩

theorem cj_neg' (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ)
    (h : CjT R O C c P) : (∀ p ∈ cj c, ∀ w, ¬ EV fr bi S L η p w) → ∃ u, EqStar M E (P.subst σ) u ∧ AT "_and_" (Lf M E R) u := by
  induction h with
  | @cm c P h =>
    intro hn
    have h1 : cj c = [c] := by cases h <;> rfl
    rcases cm_eval hU hM hη hO hC h with ⟨b, -, h2⟩ | ⟨-, u, h2, h3⟩
    · exact (hn c (by simp [h1]) _ h2).elim
    · exact ⟨u, h2, .leaf ⟨u, h3, .refl⟩⟩
  | and _ _ ih₁ ih₂ =>
    intro hn
    simp only [cj, List.mem_append] at hn
    obtain ⟨u, h1, h2⟩ := ih₁ fun p hp => hn p (.inl hp)
    obtain ⟨w, h3, h4⟩ := ih₂ fun p hp => hn p (.inr hp)
    exact ⟨_, by simpa only [Term.subst, Term.substs] using star2 h1 h3, .app (by simp) (by simp [h2, h4])⟩
  | and' _ _ ih₁ ih₂ =>
    intro hn
    simp only [cj, List.mem_append] at hn
    obtain ⟨u, h1, h2⟩ := ih₁ fun p hp => hn p (.inl hp)
    obtain ⟨w, h3, h4⟩ := ih₂ fun p hp => hn p (.inr hp)
    exact ⟨_, by simpa only [Term.subst, Term.substs] using star2 h3 h1, .app (by simp) (by simp [h2, h4])⟩

/-- **The condition is stuck in Maude.** -/
theorem cj_neg (hP : pairB M "_and_" = true) (hd : pairD M "_and_" = true) (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (h : CjT R O C c P) (hn : ∀ p ∈ cj c, ∀ w, ¬ EV fr bi S L η p w) : ∀ σ', ¬ CondE M E σ (.eq P trueT :: cs) σ' := by
  intro σ' hc
  obtain ⟨u, h1, h2⟩ := cj_neg' hU hM hη hO hC h hn
  obtain ⟨hp1, hp2⟩ := pairB_sound hP
  have hcan := at_can hU.hN.hE hp1 (lf_ok hU) hd (by decide) hU.hN.hf.eqRooted hp2 h2
  cases hc with
  | eq h5 h6 h7 h8 =>
    have := (hU.hN.cond_iff (σ' := σ) h1 hcan (r := trueT) (b := trueT) (.ax .refl) (hU.hN.boolCan true)).1 (.eq h5 h6 h7 .nil)
    exact at_ns hp1 (lf_ok hU) hd (.ax this.2 (hU.hN.boolS true)) h2 (hU.hN.nk (by simp))

end

end RuleTr
