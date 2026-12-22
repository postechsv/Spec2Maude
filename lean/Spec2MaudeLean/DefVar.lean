import Spec2MaudeLean.DefIL

/-!
# The IL side of definitions with pattern variables (step 9c)

Work in progress (see the last entry of `PLAN.md`). A clause `$x(p*) = r` here has quantified
expression variables, no premises, each pattern `p` is a variable or checked closed data, and
the result `r` is a variable, checked closed data, or a call `$g(y)` of a definition `g` made
of closed clauses (step 9), e.g. `$M(N) = $signif(N)`, `$half(LOW, I, J) = I`.

Formal reduction may start evaluating a clause body before the clause has matched
(`CLAUSE-ctx3`): `$g(y)` steps to `MATCH y WITH clause*` with the variable `y` as argument.
Such *open* forms (`OG`) cannot make progress on `y` (a variable never steps and never
matches a pattern of `g`), and become step-9 forms (`CallInv`) once `y` is instantiated.
-/

namespace DefVar

open Formal DefIL

section
variable {Fresh : Id → Prop} {Bi : Builtins}

/-! ## Variables do not step -/

theorem var_noStep {S : Store} {y : Id} {r : Option Exp} :
    ¬ Holds Fresh Bi (.stepExp S (.var y) r) := by
  intro h
  generalize hj : J.stepExp S (.var y) r = j at h
  cases h <;> simp at hj

theorem stepArg_exp {S : Store} {e : Exp} {a' : Arg}
    (h : Holds Fresh Bi (.stepArg S (.exp e) (some a'))) :
    ∃ e', a' = .exp e' ∧ Holds Fresh Bi (.stepExp S e (some e')) := by
  generalize hj : J.stepArg S (.exp e) (some a') = j at h
  cases h <;> simp at hj
  case stepArg_EXP_ctx h => obtain ⟨rfl, rfl, rfl⟩ := hj; exact ⟨_, rfl, h⟩

theorem isData_var (y : Id) : isData (.var y) = false := by simp [isData]

/-! ## A matching pair whose value side is a variable

The pattern side may step (`Step_expmatch_plain/ctx2`), nothing else happens. -/

/-- `r` is data, or a variable. -/
def DV (r : Exp) : Prop := isData r = true ∨ ∃ z, r = .var z

def VJ (y : Id) : J → Prop
  | .stepExpmatchPlain _ ems (some ems') => ∀ r, ems = [(.var y, r)] → DV r →
      ∃ r', ems' = [(.var y, r')] ∧ isData r = true ∧ isData r' = true ∧ strip r' = strip r
  | .stepExpmatch _ qs ems s qs' (some ems') => qs = [] → ∀ r, ems = [(.var y, r)] → DV r →
      s = {} ∧ qs' = [] ∧
      ∃ r', ems' = [(.var y, r')] ∧ isData r = true ∧ isData r' = true ∧ strip r' = strip r
  | .stepArgmatchPlain _ ams (some ams') => ∀ r, ams = [(.exp (.var y), .exp r)] → DV r →
      ∃ r', ams' = [(.exp (.var y), .exp r')] ∧ isData r = true ∧ isData r' = true ∧
        strip r' = strip r
  | .stepArgmatch _ qs ams s qs' (some ams') => qs = [] → ∀ r, ams = [(.exp (.var y), .exp r)] →
      DV r → s = {} ∧ qs' = [] ∧
      ∃ r', ams' = [(.exp (.var y), .exp r')] ∧ isData r = true ∧ isData r' = true ∧
        strip r' = strip r
  | _ => True

theorem single_split {α : Type} {l₁ l₂ : List α} {a b : α} (h : l₁ ++ a :: l₂ = [b]) :
    l₁ = [] ∧ a = b ∧ l₂ = [] := by
  cases l₁ with
  | nil => simpa using h
  | cons c l => simp at h

theorem vj_stepJ (y : Id) {j : J} (h : Holds Fresh Bi j) : VJ y j := by
  induction h
  case stepExpmatchPlain_ctx1 h _ =>
    simp only [VJ]
    intro r he _
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact absurd h var_noStep
  case stepExpmatchPlain_ctx2 h _ =>
    simp only [VJ]
    intro r he hr
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases hr with hr | ⟨z, rfl⟩
    · obtain ⟨h1, h2⟩ := data_step h hr
      exact ⟨_, rfl, hr, h1, h2⟩
    · exact absurd h var_noStep
  case stepExpmatchPlain_eq hv _ _ =>
    simp only [VJ]
    intro r he _
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    cases hv
  case stepExpmatch_plain ih =>
    simp only [VJ] at ih ⊢
    rintro rfl r rfl hr
    exact ⟨trivial, rfl, ih r rfl hr⟩
  case stepExpmatch_ctx =>
    rename_i _ hl _ hl' _ _ ih
    simp only [VJ] at ih ⊢
    intro hq r he hr
    obtain ⟨rfl, rfl, rfl⟩ := single_split he
    simp only [List.append_eq_nil_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    obtain ⟨hs, hq', r', rfl, h1, h2, h3⟩ := ih rfl r rfl hr
    have h₂ : _ = [] := List.length_eq_zero_iff.mp hl.symm
    have h₂' : _ = [] := List.length_eq_zero_iff.mp hl'.symm
    exact ⟨hs, by simp [hq', h₂], r', by simp [h₂'], h1, h2, h3⟩
  case stepArgmatchPlain_ctx1 h _ =>
    simp only [VJ]
    intro r he _
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨_, _, h'⟩ := stepArg_exp h
    exact absurd h' var_noStep
  case stepArgmatchPlain_ctx2 h _ =>
    simp only [VJ]
    intro r he hr
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r', rfl, h'⟩ := stepArg_exp h
    rcases hr with hr | ⟨z, rfl⟩
    · obtain ⟨h1, h2⟩ := data_step h' hr
      exact ⟨_, rfl, hr, h1, h2⟩
    · exact absurd h' var_noStep
  case stepArgmatch_plain ih =>
    simp only [VJ] at ih ⊢
    rintro rfl r rfl hr
    exact ⟨trivial, rfl, ih r rfl hr⟩
  case stepArgmatch_ctx =>
    rename_i _ hl _ hl' _ _ ih
    simp only [VJ] at ih ⊢
    intro hq r he hr
    obtain ⟨rfl, rfl, rfl⟩ := single_split he
    simp only [List.append_eq_nil_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    obtain ⟨hs, hq', r', rfl, h1, h2, h3⟩ := ih rfl r rfl hr
    have h₂ : _ = [] := List.length_eq_zero_iff.mp hl.symm
    have h₂' : _ = [] := List.length_eq_zero_iff.mp hl'.symm
    exact ⟨hs, by simp [hq', h₂], r', by simp [h₂'], h1, h2, h3⟩
  case stepArgmatch_EXP_exp ih =>
    simp only [VJ] at ih ⊢
    rintro rfl r₀ he hr
    simp only [List.cons.injEq, Prod.mk.injEq, Arg.exp.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hs, hq', r', rfl, h1, h2, h3⟩ := ih rfl _ rfl hr
    exact ⟨hs, hq', r', rfl, h1, h2, h3⟩
  all_goals first
    | trivial
    | (simp only [VJ]; done)
    | (simp only [VJ]; intro hq; simp at hq)
    | (simp only [VJ]; intro _ r he; simp at he)
    | (simp only [VJ]; intro r he; simp at he)

theorem subst_var_ren {s : Subst} {y y' : Id} {e : Exp} (h : SubstR Fresh (.exp s (.var y) e))
    (hy : ∀ e₁, (y, e₁) ∈ s.exp → e₁ = .var y') (hy' : (∀ e₁, (y, e₁) ∉ s.exp) → y' = y) :
    e = .var y' := by
  generalize hj : SJ.exp s (.var y) e = j at h
  cases h <;> simp at hj
  case exp_VAR_subst h _ => obtain ⟨rfl, rfl, rfl⟩ := hj; exact hy _ h
  case exp_VAR h => obtain ⟨rfl, rfl, rfl⟩ := hj; rw [hy' h]

/-! ## Matching against variable patterns

At the level of a clause of the outer definition, a matching pair is a data value and a
pattern that is a variable or checked data (`PV`). A step either works on data (no binding) or
binds a variable to its value (`Step_argmatch/EXP`). -/

/-- A pattern instantiated by `σ`. -/
def inst (σ : Id → Exp) : Exp → Exp
  | .var z => σ z
  | e => e

def upd (σ : Id → Exp) (z : Id) (b : Exp) : Id → Exp := fun y => if y = z then b else σ y

/-- A value without `STR` (`PatE`) and a pattern that is data or a variable. -/
def PV (p : ArgMatch) : Prop :=
  ∃ b q, p = (.exp b, .exp q) ∧ PatE b ∧ (isData q = true ∨ ∃ z, q = .var z)

def pvar (p : ArgMatch) : List Id :=
  match p.2 with
  | .exp (.var z) => [z]
  | _ => []

def pvars (ams : List ArgMatch) : List Id := ams.flatMap pvar

/-- The pair matches when its pattern is instantiated by `σ` (up to shape). -/
def MS (σ : Id → Exp) (p : ArgMatch) : Prop := ∃ b q, p = (.exp b, .exp q) ∧ strip b = strip (inst σ q)

def pnames (qs : List Param) : List Id := qs.map Param.name
def AllExp (qs : List Param) : Prop := ∀ q ∈ qs, ∃ z t, q = .exp z t

theorem param_subst_name {s : Subst} {p p' : Param} (h : SubstR Fresh (.param s p p')) :
    p'.name = p.name ∧ (∀ z t, p = .exp z t → ∃ t', p' = .exp z t') := by
  generalize hj : SJ.param s p p' = j at h
  cases h <;> simp at hj <;> obtain ⟨rfl, rfl, rfl⟩ := hj <;> simp [Param.name]

theorem params_subst_names {s : Subst} {qs qs' : List Param} (hl : qs.length = qs'.length)
    (h : All2 (fun a b => SubstR Fresh (.param s a b)) qs qs') :
    pnames qs' = pnames qs ∧ (AllExp qs → AllExp qs') := by
  refine ⟨(map_eq_of_all2 hl fun i h₁ h₂ => (param_subst_name (h i h₁ h₂)).1 :), fun ha q hq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨z, t, hz⟩ := ha _ (List.getElem_mem (h := hl ▸ hi))
  obtain ⟨t', ht'⟩ := (param_subst_name (h i (hl ▸ hi) hi)).2 z t hz
  exact ⟨z, t', ht'⟩

theorem pnames_append (l₁ l₂ : List Param) : pnames (l₁ ++ l₂) = pnames l₁ ++ pnames l₂ := by
  simp [pnames]

theorem allExp_append {l₁ l₂ : List Param} : AllExp (l₁ ++ l₂) ↔ AllExp l₁ ∧ AllExp l₂ := by
  simp only [AllExp, List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (.inl hq), fun q hq => h q (.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

/-! ### Data pairs: no binding, and the step can be replayed without quantifiers -/

def DRJ : J → Prop
  | .stepExpmatch S qs ems s qs' (some ems') => (∀ p ∈ ems, DD p) →
      s = {} ∧ pnames qs' = pnames qs ∧ (AllExp qs → AllExp qs') ∧
      Holds Fresh Bi (.stepExpmatch S [] ems {} [] (some ems'))
  | _ => True

theorem dr_stepJ {j : J} (h : Holds Fresh Bi j) : DRJ (Fresh := Fresh) (Bi := Bi) j := by
  induction h
  case stepExpmatch_plain h _ =>
    simp only [DRJ]
    exact fun _ => ⟨trivial, trivial, id, .stepExpmatch_plain h⟩
  case stepExpmatch_ctx =>
    rename_i hl h₁ hl' h₂ h₃ ih
    simp only [DRJ] at ih ⊢
    intro hd
    obtain ⟨rfl, hn, ha, hr⟩ := ih (fun p hp => hd p (by simp at hp; simp [hp]))
    obtain ⟨hn₂, ha₂⟩ := params_subst_names hl h₁
    refine ⟨rfl, by simp [pnames_append, hn, hn₂], fun h' => ?_, ?_⟩
    · rw [allExp_append, allExp_append] at h' ⊢
      exact ⟨⟨h'.1.1, ha h'.1.2⟩, ha₂ h'.2⟩
    · have := Holds.stepExpmatch_ctx (qs₁ := []) (qs₂ := []) (qs₂' := []) (ems₁ := ‹List ExpMatch›)
        hr rfl (fun _ h => by simp at h) hl' h₂ h₃
      simpa using this
  all_goals first
    | trivial
    | (simp only [DRJ]; done)
    | (simp only [DRJ]; intro hd
       have := hd _ (List.mem_singleton_self _)
       simp [DD, isData] at this)

/-! ### A variable pattern: only the value side steps -/

def RVJ : J → Prop
  | .stepExpmatchPlain _ ems (some ems') => ∀ b z, ems = [(b, .var z)] → isData b = true →
      ∃ b', ems' = [(b', .var z)] ∧ isData b' = true ∧ strip b' = strip b
  | .stepExpmatch _ qs ems s qs' (some ems') => ∀ b z, ems = [(b, .var z)] → isData b = true →
      s = {} ∧ pnames qs' = pnames qs ∧ (AllExp qs → AllExp qs') ∧
      ∃ b', ems' = [(b', .var z)] ∧ isData b' = true ∧ strip b' = strip b
  | _ => True

theorem rv_stepJ {j : J} (h : Holds Fresh Bi j) : RVJ j := by
  induction h
  case stepExpmatchPlain_ctx1 h _ =>
    simp only [RVJ]
    intro b z he hb
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, h2⟩ := data_step h hb
    exact ⟨_, rfl, h1, h2⟩
  case stepExpmatchPlain_ctx2 h _ =>
    simp only [RVJ]
    intro b z he _
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact absurd h var_noStep
  case stepExpmatchPlain_eq hv _ _ =>
    simp only [RVJ]
    intro b z he _
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    cases ‹IsVal (.var z)›
  case stepExpmatch_plain ih =>
    simp only [RVJ] at ih ⊢
    intro b z he hb
    exact ⟨trivial, trivial, id, ih b z he hb⟩
  case stepExpmatch_ctx =>
    rename_i hl h₁ hl' _ _ ih
    simp only [RVJ] at ih ⊢
    intro b z he hb
    obtain ⟨rfl, rfl, rfl⟩ := single_split he
    obtain ⟨rfl, hn, ha, b', rfl, h1, h2⟩ := ih b z rfl hb
    obtain ⟨hn₂, ha₂⟩ := params_subst_names hl h₁
    have h₂' : _ = [] := List.length_eq_zero_iff.mp hl'.symm
    refine ⟨rfl, by simp [pnames_append, hn, hn₂], fun h' => ?_, b', by simp [h₂'], h1, h2⟩
    rw [allExp_append, allExp_append] at h' ⊢
    exact ⟨⟨h'.1.1, ha h'.1.2⟩, ha₂ h'.2⟩
  all_goals first
    | trivial
    | (simp only [RVJ]; done)
    | (simp only [RVJ]; intro b z he; simp at he)

/-! ### Data pairs whose value side has no structure

The reflection "the new pairs match only if the old ones do" of `DecJ` needs one side without
`STR`: `Step_expmatch-plain/STR` matches the fields of the pattern by name, so a value with more
fields still matches. `DecJ` uses the pattern side; after `MATCH-guess`, patterns can be any
values, so here the value side is used. -/

def VP (p : Exp × Exp) : Prop := PatE p.1 ∧ isData p.2 = true

def DecV : J → Prop
  | .stepExpmatchPlain _ ems (some ems') => (∀ p ∈ ems, VP p) →
      (∀ p ∈ ems', VP p) ∧ ((∀ p ∈ ems', strip p.1 = strip p.2) → ∀ p ∈ ems, strip p.1 = strip p.2)
  | .stepExpmatch _ qs ems _ _ (some ems') => qs = [] → (∀ p ∈ ems, VP p) →
      (∀ p ∈ ems', VP p) ∧ ((∀ p ∈ ems', strip p.1 = strip p.2) → ∀ p ∈ ems, strip p.1 = strip p.2)
  | _ => True

theorem patE_zip {es es' : List Exp} (h₁ : PatE (.tup es) ∨ PatE (.list es)) (h₂ : ∀ e ∈ es', isData e = true) :
    ∀ p ∈ es.zip es', VP p := by
  intro p hp
  have hd : ∀ e ∈ es, isData e = true ∧ isPat (strip e) = true := by
    rcases h₁ with ⟨hd, hp'⟩ | ⟨hd, hp'⟩ <;>
    · simp only [isData, isDataL_iff, strip, stripL_eq, isPat, isPatL_iff, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hd hp'
      exact fun e he => ⟨hd e he, hp' e he⟩
  exact ⟨hd _ (mem_zip_fst hp), h₂ _ (mem_zip_snd hp)⟩

theorem decV_stepJ {j : J} (h : Holds Fresh Bi j) : DecV j := by
  induction h
  case stepExpmatchPlain_ctx1 h _ =>
    simp only [DecV, List.forall_mem_singleton]
    intro ⟨hp, hd⟩
    obtain ⟨h1, h2⟩ := data_step h hp.1
    exact ⟨⟨patE_of_strip hp h1 h2, hd⟩, fun h' => by rw [← h2]; exact h'⟩
  case stepExpmatchPlain_ctx2 h _ =>
    simp only [DecV, List.forall_mem_singleton]
    intro ⟨hp, hd⟩
    obtain ⟨h1, h2⟩ := data_step h hd
    exact ⟨⟨hp, h1⟩, fun h' => by rw [← h2]; exact h'⟩
  case stepExpmatchPlain_eq h =>
    simp only [DecV, List.forall_mem_singleton]
    exact fun _ => ⟨by simp, fun _ => sameVal_strip h⟩
  case stepExpmatchPlain_TUP hl =>
    simp only [DecV, List.forall_mem_singleton]
    rintro ⟨hp, hd'⟩
    simp only [isData, isDataL_iff] at hd'
    refine ⟨patE_zip (.inl hp) hd', fun h => ?_⟩
    simp only [strip, stripL_eq]; rw [map_eq_of_zip hl h]
  case stepExpmatchPlain_LIST_good hl =>
    simp only [DecV, List.forall_mem_singleton]
    rintro ⟨hp, hd'⟩
    simp only [isData, isDataL_iff] at hd'
    refine ⟨patE_zip (.inr hp) hd', fun h => ?_⟩
    simp only [strip, stripL_eq]; rw [map_eq_of_zip hl h]
  case stepExpmatchPlain_INJ_good h =>
    subst h
    simp only [DecV, List.forall_mem_singleton]
    rintro ⟨⟨hd, hp⟩, hd'⟩
    simp only [isData] at hd hd'
    exact ⟨⟨⟨hd, by simpa [strip, isPat] using hp⟩, hd'⟩, fun h => by simp [strip, h]⟩
  case stepExpmatchPlain_OPT_good_none => simp [DecV, strip]
  case stepExpmatchPlain_OPT_good_some =>
    simp only [DecV, List.forall_mem_singleton]
    rintro ⟨⟨hd, hp⟩, hd'⟩
    simp only [isData] at hd hd'
    exact ⟨⟨⟨hd, by simpa [strip, isPat] using hp⟩, hd'⟩, fun h => by simp [strip, h]⟩
  case stepExpmatchPlain_STR =>
    simp only [DecV, List.forall_mem_singleton]
    rintro ⟨⟨_, hp⟩, _⟩
    simp [strip, isPat] at hp
  case stepExpmatch_plain ih =>
    simp only [DecV] at ih ⊢
    exact fun _ => ih
  case stepExpmatch_ctx =>
    rename_i S qs emᵢ s qs' ems' qs₂ qs₂' ems₂ ems₂' qs₁ ems₁ _ hl _ hl' h₂ h₃ ih
    simp only [DecV] at ih ⊢
    intro hq hd
    simp only [List.append_eq_nil_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    obtain ⟨hd', hb⟩ := ih rfl (by simpa using hd _ (by simp))
    have key : ∀ i (h₁ : i < ems₂.length) (h₂' : i < ems₂'.length), VP ems₂'[i] ∧
        strip ems₂'[i].1 = strip ems₂[i].1 ∧ strip ems₂'[i].2 = strip ems₂[i].2 := fun i h₁ h₂' => by
      have hv := hd ems₂[i] (by simp)
      obtain ⟨a1, a2⟩ := data_subst (h₂ i h₁ h₂') hv.1.1
      obtain ⟨b1, b2⟩ := data_subst (h₃ i h₁ h₂') hv.2
      exact ⟨⟨patE_of_strip hv.1 a1 a2, b1⟩, a2, b2⟩
    refine ⟨fun p hp => ?_, fun h p hp => ?_⟩
    · simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · exact hd p (by simp [hp])
      · exact hd' p hp
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        exact (key i (hl' ▸ hi) hi).1
    · simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · exact h p (by simp [hp])
      · exact hb (fun p hp => h p (by simp [hp])) _ (by simp)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨_, e1, e2⟩ := key i hi (hl' ▸ hi)
        rw [← e1, ← e2]
        exact h _ (by simp [List.getElem_mem])
  all_goals first
    | trivial
    | (simp only [DecV]; done)
    | (simp only [DecV, List.forall_mem_singleton]; rintro ⟨_, hd'⟩; simp [isData] at hd')
    | (simp only [DecV]; intro _ hd;
       have := (hd _ (List.mem_singleton_self _)).2
       simp [isData] at this)

/-! ### A matching step on outer pairs -/

theorem pvars_append (l₁ l₂ : List ArgMatch) : pvars (l₁ ++ l₂) = pvars l₁ ++ pvars l₂ := by
  simp [pvars]

theorem pvars_cons (a : ArgMatch) (l : List ArgMatch) : pvars (a :: l) = pvar a ++ pvars l := by
  simp [pvars]

theorem pvar_data {a : Arg} {q : Exp} (h : isData q = true) : pvar (a, .exp q) = [] := by
  cases q <;> first | rfl | cases h

theorem inst_data {σ : Id → Exp} {q : Exp} (h : isData q = true) : inst σ q = q := by
  cases q <;> simp_all [inst, isData]

/-- Substituting a substitution that does not bind the pattern variable of a pair. -/
theorem pv_subst {s : Subst} {a a' : ArgMatch} (h₁ : SubstR Fresh (.arg s a.1 a'.1))
    (h₂ : SubstR Fresh (.arg s a.2 a'.2)) (ha : PV a) (hs : ∀ z ∈ pvar a, ∀ e, (z, e) ∉ s.exp) :
    PV a' ∧ pvar a' = pvar a ∧ ∀ σ σ', (∀ z ∈ pvar a, σ' z = σ z) → MS σ a' → MS σ' a := by
  obtain ⟨b, q, rfl, hb, hq⟩ := ha
  obtain ⟨b', hb₁, hb₂, hb₃⟩ := data_substS h₁ b rfl hb.1
  have hb₂' := patE_of_strip hb hb₂ hb₃
  obtain ⟨a₁, a₂⟩ := a'
  simp only at hb₁; subst hb₁
  rcases hq with hq | ⟨z, rfl⟩
  · obtain ⟨q', hq₁, hq₂, hq₃⟩ := data_substS h₂ q rfl hq
    simp only at hq₁; subst hq₁
    refine ⟨⟨b', q', rfl, hb₂', .inl hq₂⟩, ?_, ?_⟩
    · rw [pvar_data hq₂, pvar_data hq]
    · rintro σ σ' - ⟨b₀, q₀, he, hm⟩
      simp only [Prod.mk.injEq, Arg.exp.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨b, q, rfl, ?_⟩
      rw [inst_data hq, ← hq₃, ← hb₃, hm, inst_data hq₂]
  · have hz := hs z (by simp [pvar])
    generalize hj : SJ.arg s (.exp (.var z)) a₂ = j at h₂
    cases h₂ <;> simp at hj
    case arg_EXP =>
      rename_i h'
      obtain ⟨rfl, rfl, rfl⟩ := hj
      obtain rfl := subst_var_ren (y' := z) h' (fun e he => absurd he (hz e)) (fun _ => rfl)
      refine ⟨⟨b', _, rfl, hb₂', .inr ⟨z, rfl⟩⟩, rfl, ?_⟩
      rintro σ σ' hσ ⟨b₀, q₀, he, hm⟩
      simp only [Prod.mk.injEq, Arg.exp.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨b, .var z, rfl, ?_⟩
      simp only [inst] at hm ⊢
      rw [hσ z (by simp [pvar]), ← hm, hb₃]

theorem pvs_subst {s : Subst} {ams ams' : List ArgMatch} (hl : ams.length = ams'.length)
    (h₁ : All2 (fun a b => SubstR Fresh (.arg s a.1 b.1)) ams ams')
    (h₂ : All2 (fun a b => SubstR Fresh (.arg s a.2 b.2)) ams ams') (ha : ∀ p ∈ ams, PV p)
    (hs : ∀ z ∈ pvars ams, ∀ e, (z, e) ∉ s.exp) :
    (∀ p ∈ ams', PV p) ∧ pvars ams' = pvars ams ∧
      ∀ σ σ', (∀ z ∈ pvars ams, σ' z = σ z) → (∀ p ∈ ams', MS σ p) → ∀ p ∈ ams, MS σ' p := by
  have key : ∀ i (h : i < ams.length) (h' : i < ams'.length), PV ams'[i] ∧ pvar ams'[i] = pvar ams[i] ∧
      ∀ σ σ', (∀ z ∈ pvar ams[i], σ' z = σ z) → MS σ ams'[i] → MS σ' ams[i] := fun i h h' =>
    pv_subst (h₁ i h h') (h₂ i h h') (ha _ (List.getElem_mem _))
      (fun z hz => hs z (by simp only [pvars, List.mem_flatMap]; exact ⟨_, List.getElem_mem _, hz⟩))
  refine ⟨fun p hp => ?_, ?_, fun σ σ' hσ hm p hp => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact (key i (hl ▸ hi) hi).1
  · show (ams'.map pvar).flatten = (ams.map pvar).flatten
    exact congrArg List.flatten (map_eq_of_all2 hl fun i h h' => (key i h h').2.1)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    refine (key i hi (hl ▸ hi)).2.2 σ σ' (fun z hz => hσ z ?_) (hm _ (List.getElem_mem _))
    simp only [pvars, List.mem_flatMap]; exact ⟨_, List.getElem_mem _, hz⟩

/-- What a matching step does to outer pairs: work on data, or bind one variable. -/
def MJ : J → Prop
  | .stepArgmatch _ qs ams s qs' (some ams') => (∀ p ∈ ams, PV p) → ((pvars ams).Nodup ∨ qs = []) →
      (∀ p ∈ ams', PV p) ∧
      ((s = {} ∧ pnames qs' = pnames qs ∧ (AllExp qs → AllExp qs') ∧ pvars ams' = pvars ams ∧
          ∀ σ, (∀ p ∈ ams', MS σ p) → ∀ p ∈ ams, MS σ p) ∨
       (∃ z b t qs₁ qs₂ qs₂', s = { exp := [(z, b)] } ∧ isData b = true ∧
          qs = qs₁ ++ .exp z t :: qs₂ ∧ qs' = qs₁ ++ qs₂' ∧ pnames qs₂' = pnames qs₂ ∧
          (AllExp qs₂ → AllExp qs₂') ∧ z ∈ pvars ams ∧ pvars ams' = (pvars ams).erase z ∧
          ∀ σ, (∀ p ∈ ams', MS σ p) → ∀ p ∈ ams, MS (upd σ z b) p))
  | _ => True

theorem ms_upd_of {σ : Id → Exp} {z : Id} {b : Exp} {p : ArgMatch} (hz : z ∉ pvar p) (h : MS σ p) :
    MS (upd σ z b) p := by
  obtain ⟨b₀, q, rfl, hm⟩ := h
  refine ⟨b₀, q, rfl, ?_⟩
  cases q with
  | var x =>
    simp only [pvar, List.mem_singleton] at hz
    simp only [inst, upd] at hm ⊢
    simpa [Ne.symm hz] using hm
  | _ => simpa [inst] using hm

theorem pv_cases {p : ArgMatch} (h : PV p) : ∃ b q, p = (.exp b, .exp q) ∧ PatE b ∧
    ((isData q = true ∧ pvar p = []) ∨ ∃ z, q = .var z ∧ pvar p = [z]) := by
  obtain ⟨b, q, rfl, hb, hq | ⟨z, rfl⟩⟩ := h
  · exact ⟨b, q, rfl, hb, .inl ⟨hq, pvar_data hq⟩⟩
  · exact ⟨b, _, rfl, hb, .inr ⟨z, rfl, rfl⟩⟩

theorem mj_stepJ {j : J} (h : Holds Fresh Bi j) : MJ j := by
  induction h
  case stepArgmatch_plain h _ =>
    simp only [MJ]
    intro hp _
    refine (fun (k : (∀ p ∈ _, PV p) ∧ pvars _ = pvars _ ∧ ∀ σ, (∀ p ∈ _, MS σ p) → ∀ p ∈ _, MS σ p) =>
      ⟨k.1, .inl ⟨trivial, trivial, id, k.2⟩⟩) ?_
    generalize hj : J.stepArgmatchPlain _ _ (some _) = j at h
    cases h <;> simp at hj
    case stepArgmatchPlain_ctx1 h =>
      obtain ⟨rfl, rfl, rfl⟩ := hj
      obtain ⟨b, q, he, hb, hq⟩ := pv_cases (hp _ (List.mem_singleton_self _))
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨b', rfl, h'⟩ := stepArg_exp h
      obtain ⟨h1, h2⟩ := data_step h' hb.1
      have h1' := patE_of_strip hb h1 h2
      refine ⟨fun p hp' => ?_, rfl, fun σ hm p hp' => ?_⟩
      · rw [List.mem_singleton.mp hp']
        rcases hq with ⟨hq, _⟩ | ⟨z, rfl, _⟩
        · exact ⟨b', q, rfl, h1', .inl hq⟩
        · exact ⟨b', _, rfl, h1', .inr ⟨z, rfl⟩⟩
      · rw [List.mem_singleton.mp hp']
        obtain ⟨b₀, q₀, he, hm'⟩ := hm _ (List.mem_singleton_self _)
        simp only [Prod.mk.injEq, Arg.exp.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        exact ⟨b, q, rfl, h2 ▸ hm'⟩
    case stepArgmatchPlain_ctx2 h =>
      obtain ⟨rfl, rfl, rfl⟩ := hj
      obtain ⟨b, q, he, hb, hq⟩ := pv_cases (hp _ (List.mem_singleton_self _))
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨q', rfl, h'⟩ := stepArg_exp h
      rcases hq with ⟨hq, _⟩ | ⟨z, rfl, _⟩
      · obtain ⟨h1, h2⟩ := data_step h' hq
        refine ⟨fun p hp' => ?_, by simp [pvars, pvar_data h1, pvar_data hq], fun σ hm p hp' => ?_⟩
        · rw [List.mem_singleton.mp hp']
          exact ⟨b, q', rfl, hb, .inl h1⟩
        · rw [List.mem_singleton.mp hp']
          obtain ⟨b₀, q₀, he, hm'⟩ := hm _ (List.mem_singleton_self _)
          simp only [Prod.mk.injEq, Arg.exp.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          refine ⟨b, q, rfl, ?_⟩
          rw [inst_data hq, ← h2, hm', inst_data h1]
      · exact absurd h' var_noStep
  case stepArgmatch_ctx =>
    rename_i S qs am s qs' ams' qs₂ qs₂' ams₂ ams₂' qs₁ ams₁ hin hl h₁ hl' h₂ h₃ ih
    simp only [MJ] at ih ⊢
    intro hp hnd
    have hp₁ : ∀ p ∈ ams₁, PV p := fun p hp' => hp p (by simp [hp'])
    have hp₂ : ∀ p ∈ ams₂, PV p := fun p hp' => hp p (by simp [hp'])
    have hpa := hp am (by simp)
    have hnda : (pvars [am]).Nodup := by
      obtain ⟨b, q, rfl, -, hq⟩ := pv_cases hpa
      rcases hq with ⟨-, h⟩ | ⟨z, -, h⟩ <;> simp [pvars, h]
    obtain ⟨hpv', hc⟩ := ih (fun p hp' => by rw [List.mem_singleton.mp hp']; exact hpa) (.inl hnda)
    rcases hc with ⟨rfl, hn, ha, hpv, hr⟩ | ⟨z, b, t, qsa, qsb, qsb', rfl, hb, rfl, rfl, hn, ha, hz, hpv, hr⟩
    · obtain ⟨hp₂', hpv₂, hr₂⟩ := pvs_subst hl' h₂ h₃ hp₂ (fun _ _ _ h => by simp at h)
      obtain ⟨hn₂, ha₂⟩ := params_subst_names hl h₁
      refine ⟨fun p hp' => ?_, .inl ⟨rfl, ?_, fun h' => ?_, ?_, fun σ hm p hp' => ?_⟩⟩
      · simp only [List.mem_append] at hp'
        rcases hp' with (hp' | hp') | hp'
        · exact hp₁ p hp'
        · exact hpv' p hp'
        · exact hp₂' p hp'
      · simp [pnames_append, hn, hn₂]
      · rw [allExp_append, allExp_append] at h' ⊢
        exact ⟨⟨h'.1.1, ha h'.1.2⟩, ha₂ h'.2⟩
      · rw [pvars_append, pvars_append, pvars_append, pvars_cons, hpv, hpv₂]; simp [pvars]
      · simp only [List.mem_append, List.mem_cons] at hp'
        rcases hp' with hp' | rfl | hp'
        · exact hm p (by simp [hp'])
        · exact hr σ (fun q hq => hm q (by simp [hq])) _ (List.mem_singleton_self _)
        · exact hr₂ σ σ (fun _ _ => rfl) (fun q hq => hm q (by simp [hq])) p hp'
    · replace hnd := hnd.resolve_right (by simp)
      rw [pvars_append, pvars_cons] at hnd
      have hzs : ∀ z' ∈ pvars ams₂, z' ≠ z := by
        intro z' hz' he; subst he
        have := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2
        exact this z' (by simpa [pvars] using hz) z' hz' rfl
      have hz₁ : z ∉ pvars ams₁ := fun h' =>
        (List.nodup_append.mp hnd).2.2 z h' z (List.mem_append_left _ (by simpa [pvars] using hz)) rfl
      obtain ⟨hp₂', hpv₂, hr₂⟩ := pvs_subst hl' h₂ h₃ hp₂ (fun z' hz' e he => by
        simp only [List.mem_singleton, Prod.mk.injEq] at he; exact hzs z' hz' he.1)
      obtain ⟨hn₂, ha₂⟩ := params_subst_names hl h₁
      have hza : z ∈ pvar am := by simpa [pvars] using hz
      refine ⟨fun p hp' => ?_, .inr ⟨z, b, t, qs₁ ++ qsa, qsb ++ qs₂, qsb' ++ qs₂', rfl, hb, by simp,
        by simp, by simp [pnames_append, hn, hn₂], fun h' => ?_, ?_, ?_, fun σ hm p hp' => ?_⟩⟩
      · simp only [List.mem_append] at hp'
        rcases hp' with (hp' | hp') | hp'
        · exact hp₁ p hp'
        · exact hpv' p hp'
        · exact hp₂' p hp'
      · rw [allExp_append] at h' ⊢
        exact ⟨ha h'.1, ha₂ h'.2⟩
      · rw [pvars_append, pvars_cons]; simp [hza]
      · rw [pvars_append, pvars_append, pvars_append, pvars_cons, hpv, hpv₂,
          List.erase_append_right _ hz₁, List.erase_append_left _ hza]
        simp [pvars]
      · simp only [List.mem_append, List.mem_cons] at hp'
        rcases hp' with hp' | rfl | hp'
        · exact ms_upd_of (fun h' => hz₁ (by simp only [pvars, List.mem_flatMap]; exact ⟨p, hp', h'⟩))
            (hm p (by simp [hp']))
        · exact hr σ (fun q hq => hm q (by simp [hq])) _ (List.mem_singleton_self _)
        · exact hr₂ σ (upd σ z b) (fun z' hz' => by simp [upd, hzs z' hz'])
            (fun q hq => hm q (by simp [hq])) p hp'
  case stepArgmatch_EXP =>
    simp only [MJ]
    intro hp _
    obtain ⟨b, q, he, hb, _⟩ := hp _ (List.mem_singleton_self _)
    simp only [Prod.mk.injEq, Arg.exp.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨by simp, .inr ⟨_, _, _, [], [], [], rfl, hb.1, rfl, rfl, rfl, id, by simp [pvars, pvar],
      by simp [pvars, pvar], fun σ _ p hp' => ?_⟩⟩
    rw [List.mem_singleton.mp hp']
    exact ⟨_, _, rfl, by simp [inst, upd]⟩
  case stepArgmatch_EXP_exp h _ =>
    simp only [MJ]
    intro hp _
    obtain ⟨b, q, he, hb, hq⟩ := pv_cases (hp _ (List.mem_singleton_self _))
    simp only [Prod.mk.injEq, Arg.exp.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have he1' := he1.symm; have he2' := he2.symm
    subst he1' he2'
    rcases hq with ⟨hq, hpq⟩ | ⟨z, rfl, _⟩
    · obtain ⟨hs, hn, ha, h'⟩ := dr_stepJ h (by simpa [DD] using ⟨hb.1, hq⟩)
      have hd := decV_stepJ h'
      simp only [DecV] at hd
      obtain ⟨hdd, hback⟩ := hd trivial (by simpa [VP] using ⟨hb, hq⟩)
      have hpn : ∀ m ∈ ‹List ExpMatch›, pvar (.exp m.1, .exp m.2) = [] := fun m hm => pvar_data (hdd m hm).2
      refine ⟨fun p hp' => ?_, .inl ⟨hs, hn, ha, ?_, fun σ hm p hp' => ?_⟩⟩
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp'
        exact ⟨m.1, m.2, rfl, (hdd m hm).1, .inl (hdd m hm).2⟩
      · simp only [pvars, List.flatMap_map, List.flatMap_singleton]
        rw [List.flatMap_eq_nil_iff.mpr (fun m hm => hpn m hm), hpq]
      · rw [List.mem_singleton.mp hp']
        refine ⟨b, q, rfl, ?_⟩
        rw [inst_data hq]
        refine hback (fun m hm' => ?_) _ (List.mem_singleton_self _)
        obtain ⟨b₀, q₀, he, hm''⟩ := hm _ (List.mem_map_of_mem hm')
        simp only [Prod.mk.injEq, Arg.exp.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rwa [inst_data (hdd m hm').2] at hm''
    · obtain ⟨hs, hn, ha, b', rfl, h1, h2⟩ := (rv_stepJ h) b z rfl hb.1
      refine ⟨fun p hp' => ?_, .inl ⟨hs, hn, ha, rfl, fun σ hm p hp' => ?_⟩⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp'
        rw [hp']; exact ⟨b', _, rfl, patE_of_strip hb h1 h2, .inr ⟨z, rfl⟩⟩
      · rw [List.mem_singleton.mp hp']
        obtain ⟨b₀, q₀, he, hm'⟩ := hm _ (List.mem_singleton_self _)
        simp only [Prod.mk.injEq, Arg.exp.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨b, _, rfl, h2 ▸ hm'⟩
  all_goals first
    | trivial
    | (simp only [MJ]; done)
    | (simp only [MJ]; intro hp
       obtain ⟨b, q, he, _⟩ := hp _ (List.mem_singleton_self _)
       simp at he)

/-! ### Small facts: no binding without quantifiers, refreshing, closed calls -/

def SNJ : J → Prop
  | .stepArgmatch _ qs _ s _ (some _) => qs = [] → s = {}
  | .stepExpmatch _ qs _ s _ (some _) => qs = [] → s = {}
  | _ => True

theorem snil_stepJ {j : J} (h : Holds Fresh Bi j) : SNJ j := by
  induction h
  case stepArgmatch_ctx ih =>
    simp only [SNJ] at ih ⊢
    intro hq; simp only [List.append_eq_nil_iff] at hq; exact ih hq.1.2
  case stepExpmatch_ctx ih =>
    simp only [SNJ] at ih ⊢
    intro hq; simp only [List.append_eq_nil_iff] at hq; exact ih hq.1.2
  case stepArgmatch_EXP_exp ih => simpa [SNJ] using ih
  all_goals first
    | trivial
    | (simp only [SNJ]; done)
    | (simp only [SNJ]; intro hq; simp at hq)
    | (simp [SNJ])

theorem refresh_shape {qs qs' : List Param} {s : Subst} (h : SubstR Fresh (.refreshParams qs qs' s))
    (ha : AllExp qs) : AllExp qs' ∧ (pnames qs').Nodup ∧ qs'.length = qs.length ∧ s.fun_ = [] ∧
      s.exp = (pnames qs).zip ((pnames qs').map .var) := by
  generalize hj : SJ.refreshParams qs qs' s = j at h
  induction h generalizing qs qs' s <;> simp at hj
  case refreshParams_nil => obtain ⟨rfl, rfl, rfl⟩ := hj; simp [AllExp, pnames]
  case refreshParams_cons =>
    rename_i p₁ p₁' s₁ ps qs₀ ps' s₀ h₁ hd hl h₂ h₃ _ ih
    obtain ⟨rfl, rfl, rfl⟩ := hj
    obtain ⟨x, t, rfl⟩ := ha _ (List.mem_cons_self ..)
    obtain ⟨x', ⟨_, rfl⟩, rfl⟩ := h₁
    obtain ⟨hn₀, ha₀⟩ := params_subst_names hl h₂
    obtain ⟨ha', hnd, hl', hf, he⟩ := ih (ha₀ fun q hq => ha q (List.mem_cons_of_mem _ hq)) rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨x', t, rfl⟩
      · exact ha' q hq
    · show (x' :: pnames ps').Nodup
      exact List.nodup_cons.mpr ⟨hd, hnd⟩
    · simp [hl', ← hl]
    · show [] ++ s₀.fun_ = []
      simpa using hf
    · show [(x, Exp.var x')] ++ s₀.exp = _
      rw [he, hn₀]; rfl

/-! ## Open calls of a closed definition

`OG y e`: `e` is reachable from `$g(y)` with `y` a variable; `g` is made of closed clauses
`clsg` with one parameter. -/

section
variable (g : Id) (clsg : List Clause) (y : Id)

mutual
inductive OG : Exp → Prop
  | call : OG (.call g [.exp (.var y)])
  | mtch {cls : List Clause} (h : ∀ c ∈ cls, OGC c) : OG (.match_ [.exp (.var y)] cls)
inductive OGC : Clause → Prop
  /-- A clause of `g`, possibly with steps inside its pattern and result. -/
  | orig {p r : Exp} (hp : PatE p) (hr : isData r = true)
      (h₀ : ∃ p₀ r₀, Clause.mk [] [.exp p₀] (.mk r₀ []) ∈ clsg ∧ strip p = strip p₀ ∧ strip r = strip r₀) :
      OGC (.mk [] [.exp p] (.mk r []))
  /-- The fallback clause of a matching step. -/
  | fall {cls : List Clause} (h : ∀ c ∈ cls, OGC c) :
      OGC (.mk [] [.exp (.var y)] (.mk (.match_ [.exp (.var y)] cls) []))
end

end

theorem subst_match_shape {s : Subst} {as : List Arg} {cls : List Clause} {e' : Exp}
    (h : SubstR Fresh (.exp s (.match_ as cls) e')) : ∃ as' cls', e' = .match_ as' cls' := by
  generalize hj : SJ.exp s (.match_ as cls) e' = j at h
  cases h <;> simp at hj
  case exp_MATCH => obtain ⟨_, _, rfl⟩ := hj; exact ⟨_, _, rfl⟩

theorem expprems_data {s : Subst} {r : Exp} {ep' : ExpPrems}
    (h : SubstR Fresh (.expprems s (.mk r []) ep')) (hr : isData r = true) :
    ∃ r', ep' = .mk r' [] ∧ isData r' = true ∧ strip r' = strip r := by
  generalize hj : SJ.expprems s (.mk r []) ep' = j at h
  cases h <;> simp at hj
  case expprems h₁ h₂ hl _ =>
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hj
    obtain rfl := refreshPrems_nil h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    obtain ⟨h1, h2⟩ := data_subst h₂ hr
    exact ⟨_, rfl, h1, h2⟩

/-- A substitution with only quantified variables of an empty list is empty. -/
theorem subst_empty {s : Subst} (hv : ∀ x e, (x, e) ∈ s.exp → IsVal e ∧ ∃ t, Param.exp x t ∈ ([] : List Param))
    (hd : (∀ x t, (x, t) ∈ s.typ → Param.typ x ∈ ([] : List Param)) ∧
      (∀ x y, (x, y) ∈ s.fun_ → ∃ ps t, Param.fun_ x ps t ∈ ([] : List Param)) ∧
      (∀ x g, (x, g) ∈ s.gram → ∃ ps t, Param.gram x ps t ∈ ([] : List Param))) : s = {} := by
  obtain ⟨e, t, f, gr⟩ := s
  obtain ⟨ht, hf, hg⟩ := hd
  have he : e = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, v⟩ hm => by simpa using (hv x v hm).2
  have ht' : t = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, v⟩ hm => by simpa using ht x v hm
  have hf' : f = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, v⟩ hm => by simpa using hf x v hm
  have hg' : gr = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, v⟩ hm => by simpa using hg x v hm
  subst he ht' hf' hg'; rfl

theorem refreshParams_nil' {qs' : List Param} {s : Subst}
    (h : SubstR Fresh (.refreshParams [] qs' s)) : qs' = [] ∧ s = {} := by
  cases h; exact ⟨rfl, rfl⟩

theorem refreshPrems_nil' {prs' : List Prem} {s : Subst}
    (h : SubstR Fresh (.refreshPrems [] prs' s)) : prs' = [] ∧ s = {} := by
  cases h; exact ⟨rfl, rfl⟩

theorem subst_append_empty (s : Subst) : s ++ ({} : Subst) = s := by
  obtain ⟨a, b, c, d⟩ := s
  show (⟨a ++ [], b ++ [], c ++ [], d ++ []⟩ : Subst) = ⟨a, b, c, d⟩
  simp

theorem substFun_nil {s : Subst} {x z : Id} (h : SubstFun s x z) (hf : s.fun_ = []) : z = x := by
  rcases h with h | ⟨_, rfl⟩
  · rw [hf] at h; simp at h
  · rfl

/-! ### Substitution renames the open variable, or keeps it -/

section
variable {g : Id} {clsg : List Clause}

/-- What a substitution that maps `y` (if at all) to the variable `y'` and renames no
function does to open forms. -/
def OGS (y y' : Id) : SJ → Prop
  | .exp s e e' => s.fun_ = [] → (∀ e₁, (y, e₁) ∈ s.exp → e₁ = .var y') →
      ((∀ e₁, (y, e₁) ∉ s.exp) → y' = y) → OG g clsg y e → OG g clsg y' e'
  | .clause s c c' => s.fun_ = [] → (∀ e₁, (y, e₁) ∈ s.exp → e₁ = .var y') →
      ((∀ e₁, (y, e₁) ∉ s.exp) → y' = y) → OGC g clsg y c → OGC g clsg y' c'
  | .expprems s ep ep' => s.fun_ = [] → (∀ e₁, (y, e₁) ∈ s.exp → e₁ = .var y') →
      ((∀ e₁, (y, e₁) ∉ s.exp) → y' = y) →
      ∀ cls, ep = .mk (.match_ [.exp (.var y)] cls) [] → (∀ c ∈ cls, OGC g clsg y c) →
      ∃ cls', ep' = .mk (.match_ [.exp (.var y')] cls') [] ∧ ∀ c ∈ cls', OGC g clsg y' c
  | _ => True

theorem subst_args_ren {s : Subst} {y y' : Id} {as' : List Arg}
    (hl : [Arg.exp (.var y)].length = as'.length)
    (h : All2 (fun a b => SubstR Fresh (.arg s a b)) [.exp (.var y)] as')
    (hy : ∀ e₁, (y, e₁) ∈ s.exp → e₁ = .var y') (hy' : (∀ e₁, (y, e₁) ∉ s.exp) → y' = y) :
    as' = [.exp (.var y')] := by
  obtain ⟨a', rfl⟩ : ∃ a', as' = [a'] := by
    match as', hl with
    | [a'], _ => exact ⟨a', rfl⟩
  have := h 0 (by simp) (by simp)
  simp only [List.getElem_cons_zero] at this
  generalize hj : SJ.arg s (.exp (.var y)) a' = j at this
  cases this <;> simp at hj
  case arg_EXP => rename_i h'; obtain ⟨rfl, rfl, rfl⟩ := hj; rw [subst_var_ren h' hy hy']

theorem subst_arg_data {s : Subst} {p : Exp} {a' : Arg} (h : SubstR Fresh (.arg s (.exp p) a'))
    (hp : isData p = true) : ∃ p', a' = .exp p' ∧ isData p' = true ∧ strip p' = strip p :=
  data_substS h p rfl hp

theorem og_substS (y y' : Id) {j : SJ} (h : SubstR Fresh j) : OGS (g := g) (clsg := clsg) y y' j := by
  induction h
  case exp_CALL =>
    rename_i h₁ hl h₂ _
    simp only [OGS]
    intro hf hy hy' ho
    cases ho with
    | call =>
      rw [substFun_nil h₁ hf, subst_args_ren hl h₂ hy hy']
      exact .call
  case exp_MATCH hl h₁ hl' _ _ ih =>
    simp only [OGS] at ih ⊢
    intro hf hy hy' ho
    cases ho with
    | mtch hc =>
      rw [subst_args_ren hl h₁ hy hy']
      refine .mtch fun c' hc' => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
      exact ih i (hl' ▸ hi) hi hf hy hy' (hc _ (List.getElem_mem _))
  case clause h₁ _ hl _ hl' h₃ _ _ _ _ ih =>
    simp only [OGS] at ih ⊢
    intro hf hy hy' hc
    cases hc with
    | orig hp hr h₀ =>
      obtain ⟨rfl, rfl⟩ := refreshParams_nil' h₁
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      rw [subst_append_empty] at h₃ ‹SubstR Fresh (.expprems _ _ _)›
      obtain ⟨a', rfl⟩ := List.length_eq_one_iff.mp hl'.symm
      obtain ⟨p', rfl, hp1, hp2⟩ := subst_arg_data (by simpa using h₃ 0 (by simp) (by simp)) hp.1
      obtain ⟨r', rfl, hr1, hr2⟩ := expprems_data ‹_› hr
      obtain ⟨p₀, r₀, hm, e1, e2⟩ := h₀
      exact .orig (patE_of_strip hp hp1 hp2) hr1 ⟨p₀, r₀, hm, hp2.trans e1, hr2.trans e2⟩
    | fall hc =>
      obtain ⟨rfl, rfl⟩ := refreshParams_nil' h₁
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      rw [subst_append_empty] at h₃ ih
      rw [subst_args_ren hl' h₃ hy hy']
      obtain ⟨cls', rfl, hc'⟩ := ih hf hy hy' _ rfl hc
      exact .fall hc'
  case expprems h₁ h₂ hl _ _ ih _ =>
    simp only [OGS] at ih ⊢
    rintro hf hy hy' cls ⟨⟩ hc
    obtain ⟨rfl, rfl⟩ := refreshPrems_nil' h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    rw [subst_append_empty] at ih h₂
    obtain ⟨_, _, rfl⟩ := subst_match_shape h₂
    have := ih hf hy hy' (.mtch hc)
    cases this with
    | mtch hc' => exact ⟨_, rfl, hc'⟩
  all_goals first
    | trivial
    | (simp only [OGS]; done)
    | (simp only [OGS]; intro _ _ _ ho; cases ho)

end


/-! ### Steps of open calls -/

theorem getElem?_single {α : Type} {a b : α} {n : Nat} (h : [a][n]? = some b) : b = a := by
  cases n <;> simp_all

theorem getElem?_single' {α : Type} {a b : α} {n : Nat} (h : [a][n]? = some b) : n = 0 ∧ b = a := by
  cases n <;> simp_all

section
variable {g : Id} {clsg : List Clause} (hcg : ∀ c ∈ clsg, ClosedCl 1 c)
include hcg

def OGJ (g : Id) (clsg : List Clause) (y : Id) : J → Prop
  | .stepExp S e (some e') => (∃ qs t, lookupFun S g = some ⟨qs, t, clsg⟩) →
      OG g clsg y e → OG g clsg y e' ∧
        ((∃ cls, e = .match_ [.exp (.var y)] cls) → ∃ cls', e' = .match_ [.exp (.var y)] cls')
  | .stepClause S c (some c') => (∃ qs t, lookupFun S g = some ⟨qs, t, clsg⟩) →
      OGC g clsg y c → OGC g clsg y c'
  | _ => True

theorem og_stepJ (y : Id) {j : J} (h : Holds Fresh Bi j) : OGJ g clsg y j := by
  induction h
  case stepExp_CALL_apply hl =>
    simp only [OGJ]
    rintro ⟨qs, t, hl'⟩ ho
    cases ho with
    | call =>
      rw [hl'] at hl; cases hl
      refine ⟨.mtch fun c hc => ?_, fun ⟨_, h⟩ => by cases h⟩
      obtain ⟨ps, r, rfl, hlen, hp, hr⟩ := hcg c hc
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact .orig (hp p (by simp)) hr ⟨p, r, hc, rfl, rfl⟩
  case stepExp_CALL_builtin ha _ _ =>
    simp only [OGJ]
    rintro _ ho
    cases ho with
    | call => obtain ⟨_, he, hv⟩ := ha _ (List.mem_singleton_self _); cases he; cases hv
  case stepExp_CALL_ctx hn h _ =>
    simp only [OGJ]
    rintro _ ho
    cases ho with
    | call =>
      obtain rfl := getElem?_single hn
      obtain ⟨_, _, h'⟩ := stepArg_exp h
      exact absurd h' var_noStep
  case stepExp_MATCH_match =>
    rename_i hl h₁ h₂ _
    simp only [OGJ]
    rintro _ ho
    cases ho with
    | mtch hc =>
      have hv := vj_stepJ y h₁
      simp only [VJ] at hv
      cases hc _ (List.mem_cons_self ..) with
      | orig hp hr h₀ =>
        obtain ⟨rfl, rfl, r', rfl, -, h1, h2⟩ := hv rfl _ rfl (.inl hp.1)
        obtain ⟨r'', rfl, hr1, hr2⟩ := expprems_data h₂ hr
        refine ⟨.mtch fun c hc' => ?_, fun _ => ⟨_, rfl⟩⟩
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl
        · obtain ⟨p₀, r₀, hm, e1, e2⟩ := h₀
          exact .orig (patE_of_strip hp h1 h2) hr1 ⟨p₀, r₀, hm, h2.trans e1, hr2.trans e2⟩
        · exact .fall fun c hc' => hc c (List.mem_cons_of_mem _ hc')
      | fall hc₂ =>
        obtain ⟨_, _, _, _, h', _⟩ := hv rfl _ rfl (.inr ⟨y, rfl⟩)
        simp [isData] at h'
  case stepExp_MATCH_match_fail =>
    simp only [OGJ]
    rintro _ ho
    cases ho with
    | mtch hc => exact ⟨.mtch fun c hc' => hc c (List.mem_cons_of_mem _ hc'), fun _ => ⟨_, rfl⟩⟩
  case stepExp_MATCH_guess =>
    rename_i h₁ hv hn _ hd hl h₂ h₃ _ _ _ _ _ _ _ _ _
    simp only [OGJ]
    rintro _ ho
    cases ho with
    | mtch hc =>
      refine ⟨.mtch fun c hc' => ?_, fun _ => ⟨_, rfl⟩⟩
      rcases List.mem_cons.mp hc' with rfl | hc'
      · cases hc _ (List.mem_cons_self ..) with
        | orig hp hr h₀ =>
          obtain rfl := subst_empty hv hd
          obtain ⟨a', rfl⟩ := List.length_eq_one_iff.mp hl.symm
          obtain ⟨p', rfl, hp1, hp2⟩ := subst_arg_data (by simpa using h₂ 0 (by simp) (by simp)) hp.1
          obtain ⟨r', he, hr1, hr2⟩ := expprems_data h₃ hr; cases he
          obtain ⟨p₀, r₀, hm, e1, e2⟩ := h₀
          exact .orig (patE_of_strip hp hp1 hp2) hr1 ⟨p₀, r₀, hm, hp2.trans e1, hr2.trans e2⟩
        | fall hc₂ =>
          obtain rfl := subst_empty hv hd
          rw [subst_args_ren hl h₂ (by simp) (fun _ => rfl)]
          obtain ⟨cls', he, hcl⟩ := (og_substS (g := g) (clsg := clsg) (Fresh := Fresh) y y h₃ :
            OGS (g := g) (clsg := clsg) y y _) rfl (by simp) (fun _ => rfl) _ rfl hc₂
          cases he
          exact .fall hcl
      · exact hc c (List.mem_cons_of_mem _ hc')
  case stepExp_MATCH_true =>
    simp only [OGJ]; rintro _ ho; cases ho
  case stepExp_MATCH_false =>
    simp only [OGJ]; rintro _ ho; cases ho
  case stepExp_MATCH_ctx1 hn h _ =>
    simp only [OGJ]
    rintro _ ho
    cases ho with
    | mtch _ =>
      obtain rfl := getElem?_single hn
      obtain ⟨_, _, h'⟩ := stepArg_exp h
      exact absurd h' var_noStep
  case stepExp_MATCH_ctx2 hn _ ih =>
    simp only [OGJ] at ih ⊢
    rintro hl ho
    cases ho with
    | mtch hc =>
      refine ⟨.mtch fun c hc' => ?_, fun _ => ⟨_, rfl⟩⟩
      rcases List.mem_or_eq_of_mem_set hc' with hc' | rfl
      · exact hc c hc'
      · exact ih hl (hc _ (List.mem_of_getElem? hn))
  case stepClause_CLAUSE_ctx1 hn _ _ =>
    simp only [OGJ]
    rintro _ hc
    cases hc <;> simp at hn
  case stepClause_CLAUSE_ctx2 hn h _ =>
    simp only [OGJ]
    rintro _ hc
    cases hc with
    | orig hp hr h₀ =>
      obtain ⟨rfl, rfl⟩ := getElem?_single' hn
      obtain ⟨_, rfl, h'⟩ := stepArg_exp h
      obtain ⟨h1, h2⟩ := data_step h' hp.1
      obtain ⟨p₀, r₀, hm, e1, e2⟩ := h₀
      exact .orig (patE_of_strip hp h1 h2) hr ⟨p₀, r₀, hm, h2.trans e1, e2⟩
    | fall hc₂ =>
      obtain rfl := getElem?_single hn
      obtain ⟨_, _, h'⟩ := stepArg_exp h
      exact absurd h' var_noStep
  case stepClause_CLAUSE_ctx3 h ih =>
    simp only [OGJ] at ih ⊢
    rintro hl hc
    cases hc with
    | orig hp hr h₀ =>
      obtain ⟨h1, h2⟩ := data_step h hr
      obtain ⟨p₀, r₀, hm, e1, e2⟩ := h₀
      exact .orig hp h1 ⟨p₀, r₀, hm, e1, h2.trans e2⟩
    | fall hc₂ =>
      obtain ⟨ho, hm⟩ := ih hl (.mtch hc₂)
      obtain ⟨cls', rfl⟩ := hm ⟨_, rfl⟩
      cases ho with
      | mtch hc' => exact .fall hc'
  case stepClause_CLAUSE_ctx4 h _ _ =>
    simp only [OGJ]
    rintro _ hc
    cases hc <;> exact (no_stepPrems_nil h rfl).elim
  all_goals first
    | trivial
    | (simp only [OGJ]; done)
    | (simp only [OGJ]; rintro _ ho; cases ho)

end


/-! ### Instantiating an open call with a value gives a step-9 call -/

theorem subst_var_val {s : Subst} {y : Id} {v e : Exp} (h : SubstR Fresh (.exp s (.var y) e))
    (hy : ∀ e₁, (y, e₁) ∈ s.exp → e₁ = v) (hy' : (y, v) ∈ s.exp) : e = v := by
  generalize hj : SJ.exp s (.var y) e = j at h
  cases h <;> simp at hj
  case exp_VAR_subst h _ => obtain ⟨rfl, rfl, rfl⟩ := hj; exact hy _ h
  case exp_VAR h => obtain ⟨rfl, rfl, rfl⟩ := hj; exact absurd hy' (h v)

theorem subst_args_val {s : Subst} {y : Id} {v : Exp} {as' : List Arg}
    (hl : [Arg.exp (.var y)].length = as'.length)
    (h : All2 (fun a b => SubstR Fresh (.arg s a b)) [.exp (.var y)] as')
    (hy : ∀ e₁, (y, e₁) ∈ s.exp → e₁ = v) (hy' : (y, v) ∈ s.exp) : as' = [.exp v] := by
  obtain ⟨a', rfl⟩ := List.length_eq_one_iff.mp hl.symm
  have := h 0 (by simp) (by simp)
  simp only [List.getElem_cons_zero] at this
  generalize hj : SJ.arg s (.exp (.var y)) a' = j at this
  cases this <;> simp at hj
  case arg_EXP => rename_i h'; obtain ⟨rfl, rfl, rfl⟩ := hj; rw [subst_var_val h' hy hy']

section
variable {g : Id} {clsg : List Clause} {y : Id} {v : Exp} (hv : isData v = true)
include hv

def OGVS (g : Id) (clsg : List Clause) (y : Id) (v : Exp) : SJ → Prop
  | .exp s e e' => s.fun_ = [] → (∀ e₁, (y, e₁) ∈ s.exp → e₁ = v) → (y, v) ∈ s.exp →
      OG g clsg y e → CallInv g clsg [v] e'
  | .clause s c c' => s.fun_ = [] → (∀ e₁, (y, e₁) ∈ s.exp → e₁ = v) → (y, v) ∈ s.exp →
      OGC g clsg y c → CG (ResOf clsg [v]) [.exp v] c'
  | .expprems s ep ep' => s.fun_ = [] → (∀ e₁, (y, e₁) ∈ s.exp → e₁ = v) → (y, v) ∈ s.exp →
      ∀ cls, ep = .mk (.match_ [.exp (.var y)] cls) [] → (∀ c ∈ cls, OGC g clsg y c) →
      ∃ e', ep' = .mk e' [] ∧ Good (ResOf clsg [v]) e'
  | _ => True

theorem ogv_substS {j : SJ} (h : SubstR Fresh j) : OGVS g clsg y v j := by
  induction h
  case exp_CALL =>
    rename_i h₁ hl h₂ _
    simp only [OGVS]
    intro hf hy hy' ho
    cases ho with
    | call =>
      rw [substFun_nil h₁ hf, subst_args_val hl h₂ hy hy']
      exact .inl ⟨_, rfl, by simpa [ArgD] using hv, rfl⟩
  case exp_MATCH hl h₁ hl' _ _ ih =>
    simp only [OGVS] at ih ⊢
    intro hf hy hy' ho
    cases ho with
    | mtch hc =>
      rw [subst_args_val hl h₁ hy hy']
      refine .inr (.mtch (by simpa [ArgD] using hv) fun c' hc' => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
      exact ih i (hl' ▸ hi) hi hf hy hy' (hc _ (List.getElem_mem _))
  case clause h₁ _ hl _ hl' h₃ _ _ _ _ ih =>
    simp only [OGVS] at ih ⊢
    intro hf hy hy' hc
    cases hc with
    | orig hp hr h₀ =>
      obtain ⟨rfl, rfl⟩ := refreshParams_nil' h₁
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      rw [subst_append_empty] at h₃ ‹SubstR Fresh (.expprems _ _ _)›
      obtain ⟨a', rfl⟩ := List.length_eq_one_iff.mp hl'.symm
      obtain ⟨p', rfl, hp1, hp2⟩ := subst_arg_data (by simpa using h₃ 0 (by simp) (by simp)) hp.1
      obtain ⟨r', rfl, hr1, hr2⟩ := expprems_data ‹_› hr
      obtain ⟨p₀, r₀, hm, e1, e2⟩ := h₀
      refine .cond rfl (fun a ha => ?_) (fun hm' => .res ⟨hr1, [p₀], r₀, hm, ?_, hr2.trans e2⟩)
      · rw [List.mem_singleton.mp ha]; exact ⟨p', rfl, patE_of_strip hp hp1 hp2⟩
      · simp only [List.map_cons, List.map_nil, stripA, List.cons.injEq, Arg.exp.injEq,
          and_true] at hm'
        simp [hm', hp2, e1]
    | fall hc₂ =>
      obtain ⟨rfl, rfl⟩ := refreshParams_nil' h₁
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      rw [subst_append_empty] at h₃ ih
      rw [subst_args_val hl' h₃ hy hy']
      obtain ⟨e', rfl, hg⟩ := ih hf hy hy' _ rfl hc₂
      exact .uncond rfl (by simpa [ArgD] using hv) hg
  case expprems h₁ h₂ hl _ _ ih _ =>
    simp only [OGVS] at ih ⊢
    rintro hf hy hy' cls ⟨⟩ hc
    obtain ⟨rfl, rfl⟩ := refreshPrems_nil' h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    rw [subst_append_empty] at ih h₂
    obtain ⟨_, _, rfl⟩ := subst_match_shape h₂
    rcases ih hf hy hy' (.mtch hc) with ⟨_, he, _⟩ | hg
    · cases he
    · exact ⟨_, rfl, hg⟩
  all_goals first
    | trivial
    | (simp only [OGVS]; done)
    | (simp only [OGVS]; intro _ _ _ ho; cases ho)

end


/-! ## Bodies of partially matched clauses

`BOK S RX σ e`: when the clause's patterns match with the variables valued by `σ`, the body `e`
gives only results in `RX`: a variable, an open call `$g(z)`, a step-9 call, or a step-9 good
expression. -/

theorem resOf_arg {cls : List Clause} {a b u : Exp} (h : strip a = strip b) :
    ResOf cls [a] u ↔ ResOf cls [b] u := by
  simp [ResOf, h]

theorem callInv_subst {g : Id} {clsg : List Clause} {w : Exp} {s : Subst} {e e' : Exp}
    (h : SubstR Fresh (.exp s e e')) (hf : s.fun_ = []) (hi : CallInv g clsg [w] e) :
    CallInv g clsg [w] e' := by
  rcases hi with ⟨as, rfl, ha, hs⟩ | hg
  · generalize hj : SJ.exp s (.call g as) e' = j at h
    cases h <;> simp at hj
    case exp_CALL h₁ hl h₂ =>
      obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hj
      obtain ⟨ha', hs'⟩ := args_subst hl h₂ ha argD_subst
      exact .inl ⟨_, by rw [substFun_nil h₁ hf], ha', hs'.trans hs⟩
  · exact .inr (good_subst resOf_data resOf_strip h hg)

section
variable (S : Store) (RX : Exp → Prop)

def BOK (σ : Id → Exp) (e : Exp) : Prop :=
  (∃ z, e = .var z ∧ ∀ w, isData w = true → strip w = strip (σ z) → RX w) ∨
  (∃ g qs t clsg z, lookupFun S g = some ⟨qs, t, clsg⟩ ∧ clsg ≠ [] ∧ (∀ c ∈ clsg, ClosedCl 1 c) ∧
      OG g clsg z e ∧ ∀ w, ResOf clsg [σ z] w → RX w) ∨
  (∃ g qs t clsg w, lookupFun S g = some ⟨qs, t, clsg⟩ ∧ clsg ≠ [] ∧ (∀ c ∈ clsg, ClosedCl 1 c) ∧
      isData w = true ∧ CallInv g clsg [w] e ∧ ∀ u, ResOf clsg [w] u → RX u) ∨
  Good RX e

end

section
variable {S : Store} {RX : Exp → Prop}
  (hR : ∀ {e}, RX e → isData e = true)
  (hR' : ∀ {e e'}, RX e → isData e' = true → strip e' = strip e → RX e')
include hR hR'

theorem bok_step {σ : Id → Exp} {e e' : Exp} (h : Holds Fresh Bi (.stepExp S e (some e')))
    (hb : BOK S RX σ e) : BOK S RX σ e' := by
  rcases hb with ⟨z, rfl, _⟩ | ⟨g, qs, t, clsg, z, hl, hne, hc, ho, hi⟩ |
    ⟨g, qs, t, clsg, w, hl, hne, hc, hw, hci, hi⟩ | hg
  · exact absurd h var_noStep
  · exact .inr (.inl ⟨g, qs, t, clsg, z, hl, hne, hc,
      ((og_stepJ hc z h : OGJ g clsg z _) ⟨qs, t, hl⟩ ho).1, hi⟩)
  · exact .inr (.inr (.inl ⟨g, qs, t, clsg, w, hl, hne, hc, hw,
      callInv_step hl hne (by simpa using hc) h hci, hi⟩))
  · exact .inr (.inr (.inr (good_step hR hR' h hg)))

theorem bok_subst {σ σ' : Id → Exp} {s : Subst} {e e' : Exp} (h : SubstR Fresh (.exp s e e'))
    (hf : s.fun_ = []) (hu : ∀ y e₁ e₂, (y, e₁) ∈ s.exp → (y, e₂) ∈ s.exp → e₁ = e₂)
    (hm : ∀ y e₁, (y, e₁) ∈ s.exp →
      (isData e₁ = true ∧ strip (σ y) = strip e₁) ∨ (∃ y', e₁ = .var y' ∧ σ y = σ' y'))
    (hn : ∀ y, (∀ e₁, (y, e₁) ∉ s.exp) → σ y = σ' y) (hb : BOK S RX σ e) : BOK S RX σ' e' := by
  rcases hb with ⟨z, rfl, hz⟩ | ⟨g, qs, t, clsg, z, hl, hne, hc, ho, hi⟩ |
    ⟨g, qs, t, clsg, w, hl, hne, hc, hw, hci, hi⟩ | hg
  · generalize hj : SJ.exp s (.var z) e' = j at h
    cases h <;> simp at hj
    case exp_VAR_subst e₁ h' _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hj
      rcases hm _ _ h' with ⟨hd, hs⟩ | ⟨y', rfl, hy⟩
      · exact .inr (.inr (.inr (.res (hz _ hd hs.symm))))
      · exact .inl ⟨y', rfl, fun w hd hs => hz w hd (hs.trans (congrArg strip hy.symm))⟩
    case exp_VAR h' =>
      obtain ⟨rfl, rfl, rfl⟩ := hj
      exact .inl ⟨z, rfl, fun w hd hs => hz w hd (hs.trans (congrArg strip (hn z h').symm))⟩
  · by_cases hz : ∃ e₁, (z, e₁) ∈ s.exp
    · obtain ⟨e₁, he₁⟩ := hz
      have hy : ∀ e₂, (z, e₂) ∈ s.exp → e₂ = e₁ := fun e₂ h₂ => hu _ _ _ h₂ he₁
      rcases hm _ _ he₁ with ⟨hd, hs⟩ | ⟨y', rfl, hy'⟩
      · have := (ogv_substS hd h : OGVS g clsg z e₁ _) hf hy he₁ ho
        exact .inr (.inr (.inl ⟨g, qs, t, clsg, e₁, hl, hne, hc, hd, this,
          fun u hu' => hi u ((resOf_arg hs).mpr hu')⟩))
      · have := (og_substS (g := g) (clsg := clsg) z y' h : OGS z y' _) hf hy
          (fun h' => absurd he₁ (h' _)) ho
        exact .inr (.inl ⟨g, qs, t, clsg, y', hl, hne, hc, this, by rw [← hy']; exact hi⟩)
    · simp only [not_exists] at hz
      have := (og_substS (g := g) (clsg := clsg) z z h : OGS z z _) hf
        (fun e₁ h' => absurd h' (hz e₁)) (fun _ => rfl) ho
      exact .inr (.inl ⟨g, qs, t, clsg, z, hl, hne, hc, this, by rw [← hn z hz]; exact hi⟩)
  · exact .inr (.inr (.inl ⟨g, qs, t, clsg, w, hl, hne, hc, hw, callInv_subst h hf hci, hi⟩))
  · exact .inr (.inr (.inr (good_subst hR hR' h hg)))

end


/-! ## The invariant of a call of a definition with variable clauses -/

def pva (a : Arg) : List Id :=
  match a with
  | .exp (.var z) => [z]
  | _ => []

theorem pvar_eq (p : ArgMatch) : pvar p = pva p.2 := rfl

theorem pva_data {q : Exp} (h : isData q = true) : pva (.exp q) = [] := pvar_data (a := .exp q) h

theorem pvars_zip : ∀ {bs ps : List Arg}, ps.length = bs.length → pvars (bs.zip ps) = ps.flatMap pva
  | [], [], _ => rfl
  | b :: bs, p :: ps, hl => by
    rw [List.zip_cons_cons, pvars_cons, pvars_zip (by simpa using hl), pvar_eq]; simp

/-- A pattern argument: data or a variable. -/
def ArgV (a : Arg) : Prop := ∃ q, a = .exp q ∧ (isData q = true ∨ ∃ z, q = .var z)

section
variable (S : Store) (RX : Exp → Prop)

/-- A clause of the definition, possibly partially matched against `bs`: expression
quantifiers with different names, patterns that are data or variables (each variable once and
quantified, unless no quantifier is left), no premises, and a body that gives results in `RX`
whenever the patterns match. -/
def OpenCl (bs : List Arg) (c : Clause) : Prop :=
  ∃ qs ps r, c = .mk qs ps (.mk r []) ∧ ps.length = bs.length ∧ AllExp qs ∧ (pnames qs).Nodup ∧
    (∀ a ∈ ps, ArgV a) ∧ (((ps.flatMap pva).Nodup ∧ ∀ z ∈ ps.flatMap pva, z ∈ pnames qs) ∨ qs = []) ∧
    ∀ σ, (∀ p ∈ bs.zip ps, MS σ p) → BOK S RX σ r

variable (x : Id) (vs : List Exp)

mutual
/-- Expressions reachable from `$x(vs)`. -/
inductive GX : Exp → Prop
  | good {e : Exp} (h : Good RX e) : GX e
  | cinv {e : Exp} {g : Id} {qs : List Param} {t : Typ} {clsg : List Clause} {w : Exp}
      (hl : lookupFun S g = some ⟨qs, t, clsg⟩) (hne : clsg ≠ []) (hc : ∀ c ∈ clsg, ClosedCl 1 c)
      (hw : isData w = true) (h : CallInv g clsg [w] e) (hi : ∀ u, ResOf clsg [w] u → RX u) : GX e
  | og {e : Exp} {g : Id} {qs : List Param} {t : Typ} {clsg : List Clause} {z : Id}
      (hl : lookupFun S g = some ⟨qs, t, clsg⟩) (hc : ∀ c ∈ clsg, ClosedCl 1 c) (h : OG g clsg z e) :
      GX e
  | vr (z : Id) : GX (.var z)
  | callx {as : List Arg} (ha : ∀ a ∈ as, ArgP a) (hs : as.map stripA = (vs.map .exp).map stripA) :
      GX (.call x as)
  | mtch {bs : List Arg} {cls : List Clause} (hb : ∀ a ∈ bs, ArgP a) (hc : ∀ c ∈ cls, CX bs c) :
      GX (.match_ bs cls)
/-- Clauses of such a `MATCH`: fallback clauses, and clauses of the definition. -/
inductive CX : List Arg → Clause → Prop
  | uncond {bs ps : List Arg} {r : Exp} (hl : ps.length = bs.length) (hp : ∀ a ∈ ps, ArgD a)
      (h : GX r) : CX bs (.mk [] ps (.mk r []))
  | opn {bs : List Arg} {c : Clause} (h : OpenCl S RX bs c) : CX bs c
end

end

section
variable {S : Store} {RX : Exp → Prop} {x : Id} {vs : List Exp}

theorem bok_gx {σ : Id → Exp} {e : Exp} (h : BOK S RX σ e) : GX S RX x vs e := by
  rcases h with ⟨z, rfl, _⟩ | ⟨g, qs, t, clsg, z, hl, _, hc, ho, _⟩ |
    ⟨g, qs, t, clsg, w, hl, hne, hc, hw, hci, hi⟩ | hg
  · exact .vr z
  · exact .og hl hc ho
  · exact .cinv hl hne hc hw hci hi
  · exact .good hg

theorem argD_exp {a : Arg} (h : ArgD a) : ∃ e, a = .exp e := let ⟨e, he, _⟩ := h; ⟨e, he⟩

theorem ms_args {bs bs' ps : List Arg} (hb : ∀ a ∈ bs, ArgD a) (hb' : ∀ a ∈ bs', ArgD a)
    (h : bs'.map stripA = bs.map stripA) {σ : Id → Exp} (hm : ∀ p ∈ bs'.zip ps, MS σ p) :
    ∀ p ∈ bs.zip ps, MS σ p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi₁ : i < bs.length := by simp at hi; omega
  have hi₂ : i < ps.length := by simp at hi; omega
  have hl : bs'.length = bs.length := by simpa using congrArg List.length h
  have hi' : i < (bs'.zip ps).length := by simp; omega
  obtain ⟨b₀, q, he, hm'⟩ := hm ((bs'.zip ps)[i]'hi') (List.getElem_mem _)
  simp only [List.getElem_zip, Prod.mk.injEq] at he ⊢
  obtain ⟨e, he'⟩ := argD_exp (hb _ (List.getElem_mem (h := hi₁)))
  have hs := (map_getElem_eq h).2 i (by omega) hi₁
  refine ⟨e, q, by rw [he', he.2], ?_⟩
  rw [he.1, he'] at hs
  simp only [stripA, Arg.exp.injEq] at hs
  rw [← hs]; exact hm'

theorem open_args {bs bs' : List Arg} {c : Clause} (hb : ∀ a ∈ bs, ArgD a) (hb' : ∀ a ∈ bs', ArgD a)
    (h : bs'.map stripA = bs.map stripA) (hc : OpenCl S RX bs c) : OpenCl S RX bs' c := by
  obtain ⟨qs, ps, r, rfl, hl, ha, hn, hv, hlive, hσ⟩ := hc
  have hl' : bs'.length = bs.length := by simpa using congrArg List.length h
  exact ⟨qs, ps, r, rfl, hl.trans hl'.symm, ha, hn, hv, hlive,
    fun σ hm => hσ σ (ms_args hb hb' h hm)⟩

theorem argP_d' {a : Arg} (h : ArgP a) : ArgD a := argP_d h

theorem cx_args {bs bs' : List Arg} {c : Clause} (hb : ∀ a ∈ bs, ArgP a) (hb' : ∀ a ∈ bs', ArgP a)
    (h : bs'.map stripA = bs.map stripA) (hc : CX S RX x vs bs c) : CX S RX x vs bs' c := by
  have hl : bs'.length = bs.length := by simpa using congrArg List.length h
  cases hc with
  | uncond hl' hp hg => exact .uncond (hl'.trans hl.symm) hp hg
  | opn h' => exact .opn (open_args (fun a ha => argP_d (hb a ha)) (fun a ha => argP_d (hb' a ha)) h h')

end


/-! ### Renaming the quantifiers of a clause (refresh) -/

def ren (K K' : List Id) (z : Id) : Id := K'.getD (K.idxOf z) z

theorem getD_eq' {l : List Id} {i : Nat} {d : Id} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem ren_spec {K K' : List Id} (hK : K.Nodup) (hl : K.length = K'.length) {z : Id} {e : Exp}
    (hz : (z, e) ∈ K.zip (K'.map .var)) : z ∈ K ∧ e = .var (ren K K' z) := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
  simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at he
  have hi₁ : i < K.length := by simp at hi; omega
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨List.getElem_mem _, ?_⟩
  simp only [ren, hK.idxOf_getElem i hi₁]
  rw [getD_eq' (by omega)]

theorem ren_mem {K K' : List Id} (hl : K.length = K'.length) {z : Id} (hz : z ∈ K) :
    (z, Exp.var (ren K K' z)) ∈ K.zip (K'.map .var) := by
  have hi := List.idxOf_lt_length_of_mem hz
  have : (K.zip (K'.map Exp.var))[K.idxOf z]'(by simp; omega) = (z, .var (ren K K' z)) := by
    simp only [List.getElem_zip, List.getElem_map, List.getElem_idxOf, ren]
    rw [getD_eq' (by omega)]
  rw [← this]; exact List.getElem_mem _

theorem ren_in {K K' : List Id} (hl : K.length = K'.length) {z : Id} (hz : z ∈ K) : ren K K' z ∈ K' := by
  have hi := List.idxOf_lt_length_of_mem hz
  simp only [ren]; rw [getD_eq' (by omega)]; exact List.getElem_mem _

theorem ren_inj {K K' : List Id} (hK' : K'.Nodup) (hl : K.length = K'.length) {z₁ z₂ : Id}
    (h₁ : z₁ ∈ K) (h₂ : z₂ ∈ K) (h : ren K K' z₁ = ren K K' z₂) : z₁ = z₂ := by
  have i₁ := List.idxOf_lt_length_of_mem h₁
  have i₂ := List.idxOf_lt_length_of_mem h₂
  simp only [ren] at h
  rw [getD_eq' (by omega), getD_eq' (by omega)] at h
  have := (hK'.getElem_inj_iff).mp h
  rw [← List.getElem_idxOf i₁, ← List.getElem_idxOf i₂]
  simp only [this]

theorem subst_empty_append (s : Subst) : ({} : Subst) ++ s = s := by
  obtain ⟨a, b, c, d⟩ := s
  show (⟨[] ++ a, [] ++ b, [] ++ c, [] ++ d⟩ : Subst) = ⟨a, b, c, d⟩
  simp

theorem expprems_inv {s : Subst} {r : Exp} {ep' : ExpPrems}
    (h : SubstR Fresh (.expprems s (.mk r []) ep')) : ∃ r', ep' = .mk r' [] ∧ SubstR Fresh (.exp s r r') := by
  generalize hj : SJ.expprems s (.mk r []) ep' = j at h
  cases h <;> simp at hj
  case expprems h₁ h₂ hl _ =>
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hj
    obtain ⟨rfl, rfl⟩ := refreshPrems_nil' h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    rw [subst_append_empty] at h₂
    exact ⟨_, rfl, h₂⟩

section
variable {s : Subst} {K K' : List Id} (hK : K.Nodup) (hl : K.length = K'.length)
  (hexp : s.exp = K.zip (K'.map .var))
include hK hl hexp

def fr (K K' : List Id) (z : Id) : Id := if z ∈ K then ren K K' z else z

theorem arg_ren {a a' : Arg} (ha : ArgV a) (h : SubstR Fresh (.arg s a a')) :
    (∃ q q', a = .exp q ∧ a' = .exp q' ∧ isData q = true ∧ isData q' = true ∧ strip q' = strip q) ∨
    (∃ z, a = .exp (.var z) ∧ a' = .exp (.var (fr K K' z))) := by
  obtain ⟨q, rfl, hq | ⟨z, rfl⟩⟩ := ha
  · obtain ⟨q', rfl, h1, h2⟩ := data_substS h q rfl hq
    exact .inl ⟨q, q', rfl, rfl, hq, h1, h2⟩
  · refine .inr ⟨z, rfl, ?_⟩
    generalize hj : SJ.arg s (.exp (.var z)) a' = j at h
    cases h <;> simp at hj
    case arg_EXP =>
      rename_i h'
      obtain ⟨rfl, rfl, rfl⟩ := hj
      generalize hj : SJ.exp s (.var z) _ = j at h'
      cases h' <;> simp at hj
      case exp_VAR_subst e₁ h'' _ =>
        obtain ⟨rfl, rfl, rfl⟩ := hj
        rw [hexp] at h''
        obtain ⟨hz, rfl⟩ := ren_spec hK hl h''
        simp [fr, hz]
      case exp_VAR h'' =>
        obtain ⟨rfl, rfl, rfl⟩ := hj
        have hz : z ∉ K := fun hz => h'' _ (by rw [hexp]; exact ren_mem hl hz)
        simp [fr, hz]

end


theorem flatMap_rel {f : Id → Id} : ∀ {ps ps' : List Arg}, ps.length = ps'.length →
    (∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length), pva ps'[i] = (pva ps[i]).map f) →
    ps'.flatMap pva = (ps.flatMap pva).map f
  | [], [], _, _ => rfl
  | p :: ps, p' :: ps', hl, h => by
    simp only [List.flatMap_cons, List.map_append]
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0, flatMap_rel (by simpa using hl) (fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂))]

section
variable {S : Store} {RX : Exp → Prop}
  (hR : ∀ {e}, RX e → isData e = true)
  (hR' : ∀ {e e'}, RX e → isData e' = true → strip e' = strip e → RX e')
include hR hR'

theorem open_ren {bs : List Arg} {qs qs' qs'' : List Param} {ps ps' : List Arg} {r r' : Exp} {s' : Subst}
    (h₁ : SubstR Fresh (.refreshParams qs qs' s')) (hl : qs'.length = qs''.length)
    (h₂ : All2 (fun a b => SubstR Fresh (.param {} a b)) qs' qs'') (hl' : ps.length = ps'.length)
    (h₃ : All2 (fun a b => SubstR Fresh (.arg s' a b)) ps ps') (h₄ : SubstR Fresh (.exp s' r r'))
    (ho : OpenCl S RX bs (.mk qs ps (.mk r []))) : OpenCl S RX bs (.mk qs'' ps' (.mk r' [])) := by
  obtain ⟨qs₀, ps₀, r₀, he, hlen, ha, hn, hv, hlive, hσ⟩ := ho
  simp only [Clause.mk.injEq, ExpPrems.mk.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨ha', hn', hlq, hf, hexp⟩ := refresh_shape h₁ ha
  obtain ⟨hnq, haq⟩ := params_subst_names hl h₂
  have hlK : (pnames qs).length = (pnames qs').length := by simp [pnames, hlq]
  have key : ∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length),
      (∃ q q', ps[i] = .exp q ∧ ps'[i] = .exp q' ∧ isData q = true ∧ isData q' = true ∧ strip q' = strip q) ∨
      (∃ z, ps[i] = .exp (.var z) ∧ ps'[i] = .exp (.var (fr (pnames qs) (pnames qs') z))) :=
    fun i h₁ h₂ => arg_ren hn hlK hexp (hv _ (List.getElem_mem _)) (h₃ i h₁ h₂)
  have hpva : ps'.flatMap pva = (ps.flatMap pva).map (fr (pnames qs) (pnames qs')) := by
    refine flatMap_rel hl' fun i h₁ h₂ => ?_
    rcases key i h₁ h₂ with ⟨q, q', e1, e2, d1, d2, _⟩ | ⟨z, e1, e2⟩
    · rw [e1, e2, pva_data d1, pva_data d2]; rfl
    · rw [e1, e2]; rfl
  refine ⟨qs'', ps', r', rfl, by omega, haq ha', by rw [hnq]; exact hn', fun a ha₀ => ?_, ?_, fun σ' hm => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha₀
    rcases key i (by omega) hi with ⟨q, q', -, e2, -, d2, -⟩ | ⟨z, -, e2⟩
    · exact ⟨q', e2, .inl d2⟩
    · exact ⟨_, e2, .inr ⟨_, rfl⟩⟩
  · rcases hlive with ⟨hnd, hsub⟩ | rfl
    · refine .inl ⟨?_, fun z hz => ?_⟩
      · rw [hpva]
        refine List.Nodup.map_on (fun z₁ h₁ z₂ h₂ he => ?_) hnd
        simp only [fr, hsub z₁ h₁, hsub z₂ h₂, ite_true] at he
        exact ren_inj hn' hlK (hsub z₁ h₁) (hsub z₂ h₂) he
      · rw [hpva] at hz
        obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
        simp only [fr, hsub z₀ hz₀, ite_true]
        rw [hnq]; exact ren_in hlK (hsub z₀ hz₀)
    · right
      have : qs' = [] := List.length_eq_zero_iff.mp (by simpa using hlq)
      subst this
      exact List.length_eq_zero_iff.mp hl.symm
  · let σ : Id → Exp := fun z => σ' (fr (pnames qs) (pnames qs') z)
    have hmσ : ∀ p ∈ bs.zip ps, MS σ p := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi₁ : i < bs.length := by simp at hi; omega
      have hi₂ : i < ps.length := by simp at hi; omega
      have hi' : i < (bs.zip ps').length := by simp; omega
      obtain ⟨b, q₀, he, hm'⟩ := hm _ (List.getElem_mem (h := hi'))
      simp only [List.getElem_zip, Prod.mk.injEq] at he ⊢
      rcases key i hi₂ (by omega) with ⟨q, q', e1, e2, d1, d2, s2⟩ | ⟨z, e1, e2⟩
      · rw [e2] at he
        simp only [Arg.exp.injEq] at he
        refine ⟨b, q, Prod.ext he.1 e1, ?_⟩
        rw [inst_data d1, ← s2, ← inst_data (σ := σ') d2, he.2]; exact hm'
      · rw [e2] at he
        simp only [Arg.exp.injEq] at he
        refine ⟨b, .var z, Prod.ext he.1 e1, ?_⟩
        rw [← he.2] at hm'
        exact hm'
    refine bok_subst hR hR' h₄ hf (fun y e₁ e₂ h₁ h₂ => ?_) (fun y e₁ h₁ => ?_) (fun y hy => ?_) (hσ σ hmσ)
    · rw [hexp] at h₁ h₂
      rw [(ren_spec hn hlK h₁).2, (ren_spec hn hlK h₂).2]
    · rw [hexp] at h₁
      obtain ⟨hy, rfl⟩ := ren_spec hn hlK h₁
      exact .inr ⟨_, rfl, by simp [σ, fr, hy]⟩
    · have : y ∉ pnames qs := fun h' => hy _ (by rw [hexp]; exact ren_mem hlK h')
      simp [σ, fr, this]

end


/-! ### Substituting `{}` (fallback bodies; renames quantifiers of inner clauses) -/

section
variable {S : Store} {RX : Exp → Prop} {x : Id} {vs : List Exp}
  (hR : ∀ {e}, RX e → isData e = true)
  (hR' : ∀ {e e'}, RX e → isData e' = true → strip e' = strip e → RX e')
include hR hR'

def GXS (S : Store) (RX : Exp → Prop) (x : Id) (vs : List Exp) : SJ → Prop
  | .exp s e e' => s = {} → ∀ bs cls, e = .match_ bs cls → (∀ a ∈ bs, ArgP a) →
      (∀ c ∈ cls, CX S RX x vs bs c) → GX S RX x vs e'
  | .clause s c c' => s = {} → ∀ bs, (∀ a ∈ bs, ArgP a) → CX S RX x vs bs c → CX S RX x vs bs c'
  | .expprems s ep ep' => s = {} → ∀ r, ep = .mk r [] → GX S RX x vs r →
      ∃ r', ep' = .mk r' [] ∧ GX S RX x vs r'
  | _ => True

omit hR hR' in
theorem callx_subst {as : List Arg} {e' : Exp} (h : SubstR Fresh (.exp {} (.call x as) e'))
    (ha : ∀ a ∈ as, ArgP a) (hs : as.map stripA = (vs.map .exp).map stripA) : GX S RX x vs e' := by
  generalize hj : SJ.exp {} (.call x as) e' = j at h
  cases h <;> simp at hj
  case exp_CALL h₁ hl h₂ =>
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hj
    obtain ⟨ha', hs'⟩ := args_subst hl h₂ ha argP_subst
    rw [substFun_nil h₁ rfl]
    exact .callx ha' (hs'.trans hs)

theorem gx_subst_of {e e' : Exp} (h : SubstR Fresh (.exp {} e e')) (ih : GXS S RX x vs (.exp {} e e'))
    (hg : GX S RX x vs e) : GX S RX x vs e' := by
  cases hg with
  | good h' => exact .good (good_subst hR hR' h h')
  | cinv hl hne hc hw hci hi => exact .cinv hl hne hc hw (callInv_subst h rfl hci) hi
  | og hl hc ho =>
    exact .og hl hc ((og_substS _ _ h : OGS _ _ _) rfl (by simp) (fun _ => rfl) ho)
  | vr z => rw [subst_var_ren (y' := z) h (by simp) (fun _ => rfl)]; exact .vr z
  | callx ha hs => exact callx_subst h ha hs
  | mtch hb hc => exact ih rfl _ _ rfl hb hc

theorem gx_substS {j : SJ} (h : SubstR Fresh j) : GXS S RX x vs j := by
  induction h
  case exp_MATCH =>
    rename_i hl h₁ hl' _ _ ih
    simp only [GXS] at ih ⊢
    rintro rfl bs cls ⟨⟩ hb hc
    obtain ⟨hb', hs⟩ := args_subst hl h₁ hb argP_subst
    refine .mtch hb' fun c' hc' => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
    exact cx_args hb hb' hs (ih i (hl' ▸ hi) hi rfl _ hb (hc _ (List.getElem_mem _)))
  case clause =>
    rename_i h₁ _ hl h₂ hl' h₃ h₄ _ _ _ ih
    simp only [GXS] at ih ⊢
    rintro rfl bs hb hc
    rw [subst_empty_append] at h₃ h₄ ih
    cases hc with
    | uncond hl₀ hp hg =>
      obtain ⟨rfl, rfl⟩ := refreshParams_nil' h₁
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      obtain ⟨hp', _⟩ := args_subst hl' h₃ hp argD_subst
      obtain ⟨r', rfl, hr⟩ := ih rfl _ rfl hg
      exact .uncond (by omega) hp' hr
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, -⟩ := id ho
      simp only [Clause.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨r', rfl, h₄'⟩ := expprems_inv h₄
      exact .opn (open_ren hR hR' h₁ hl h₂ hl' h₃ h₄' ho)
  case expprems =>
    rename_i h₁ h₂ hl _ _ ih _
    simp only [GXS] at ih ⊢
    rintro rfl r ⟨⟩ hg
    obtain ⟨rfl, rfl⟩ := refreshPrems_nil' h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    rw [subst_nil_append] at h₂ ih
    exact ⟨_, rfl, gx_subst_of hR hR' h₂ ih hg⟩
  all_goals first
    | trivial
    | (simp only [GXS]; done)
    | (simp only [GXS]; rintro _ bs cls ⟨⟩)

theorem gx_subst {e e' : Exp} (h : SubstR Fresh (.exp {} e e')) (hg : GX S RX x vs e) :
    GX S RX x vs e' :=
  gx_subst_of hR hR' h (gx_substS hR hR' h) hg

theorem gx_expprems {r : Exp} {ep' : ExpPrems} (h : SubstR Fresh (.expprems {} (.mk r []) ep'))
    (hg : GX S RX x vs r) : ∃ r', ep' = .mk r' [] ∧ GX S RX x vs r' := by
  obtain ⟨r', rfl, h'⟩ := expprems_inv h
  exact ⟨r', rfl, gx_subst hR hR' h' hg⟩

end


/-! ### Facts for one step of a `MATCH` -/

theorem pvars_map : ∀ (ams : List ArgMatch), pvars ams = (ams.map Prod.snd).flatMap pva
  | [] => rfl
  | a :: l => by rw [pvars_cons, pvar_eq, pvars_map l]; simp

theorem zip_fst_snd {α β : Type} : ∀ (l : List (α × β)), (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl
  | (a, b) :: l => by simp [zip_fst_snd l]

theorem pv_zip {bs ps : List Arg} (hb : ∀ a ∈ bs, ArgP a) (hp : ∀ a ∈ ps, ArgV a) :
    ∀ p ∈ bs.zip ps, PV p := by
  intro p hp'
  obtain ⟨b, hb', hpb⟩ := hb _ (mem_zip_fst hp')
  obtain ⟨q, hq, hq'⟩ := hp _ (mem_zip_snd hp')
  exact ⟨b, q, Prod.ext hb' hq, hpb, hq'⟩

theorem pva_nil_of_data {ps : List Arg} (hp : ∀ a ∈ ps, ArgD a) : ps.flatMap pva = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun a ha => ?_
  obtain ⟨q, rfl, hq⟩ := hp a ha
  exact pva_data hq

theorem pnames_nil {qs : List Param} (h : pnames qs = []) : qs = [] := by
  simpa [pnames] using h

theorem nodup_keys {l : List (Id × Exp)} (h : (l.map Prod.fst).Nodup) {y : Id} {e₁ e₂ : Exp}
    (h₁ : (y, e₁) ∈ l) (h₂ : (y, e₂) ∈ l) : e₁ = e₂ :=
  (Prod.mk.inj (List.inj_on_of_nodup_map h h₁ h₂ rfl)).2

theorem ms_rel {σ : Id → Exp} {bs ps ps' : List Arg} (hl : ps.length = ps'.length)
    (hr : ∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length), ps'[i] = ps[i] ∨
      ∃ q q', ps[i] = .exp q ∧ ps'[i] = .exp q' ∧ isData q = true ∧ isData q' = true ∧
        strip q' = strip q)
    (hm : ∀ p ∈ bs.zip ps', MS σ p) : ∀ p ∈ bs.zip ps, MS σ p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi₁ : i < bs.length := by simp at hi; omega
  have hi₂ : i < ps.length := by simp at hi; omega
  have hi' : i < (bs.zip ps').length := by simp; omega
  obtain ⟨b, q₀, he, hm'⟩ := hm _ (List.getElem_mem (h := hi'))
  simp only [List.getElem_zip, Prod.mk.injEq] at he ⊢
  rcases hr i hi₂ (by omega) with e | ⟨q, q', e1, e2, d1, d2, s2⟩
  · rw [e] at he; exact ⟨b, q₀, Prod.ext he.1 he.2, hm'⟩
  · rw [e2] at he
    simp only [Arg.exp.injEq] at he
    refine ⟨b, q, Prod.ext he.1 e1, ?_⟩
    rw [inst_data d1, ← s2, ← inst_data (σ := σ) d2, he.2]; exact hm'

theorem param_step {S : Store} {p p' : Param} (h : Holds Fresh Bi (.stepParam S p (some p')))
    (hp : ∃ z t, p = .exp z t) : p'.name = p.name ∧ ∃ z t, p' = .exp z t := by
  obtain ⟨z, t, rfl⟩ := hp
  generalize hj : J.stepParam S (.exp z t) (some p') = j at h
  cases h <;> simp at hj
  case stepParam_EXP_ctx => obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hj; exact ⟨rfl, _, _, rfl⟩

/-- An argument of a guessed clause: data stays data; a variable becomes its guessed value or
stays. -/
theorem arg_guess {s : Subst} {a a' : Arg} (ha : ArgV a) (h : SubstR Fresh (.arg s a a')) :
    ∃ q q', a = .exp q ∧ a' = .exp q' ∧ ((isData q = true ∧ isData q' = true ∧ strip q' = strip q) ∨
      ∃ z, q = .var z ∧ ((z, q') ∈ s.exp ∨ ((∀ e, (z, e) ∉ s.exp) ∧ q' = .var z))) := by
  obtain ⟨q, rfl, hq | ⟨z, rfl⟩⟩ := ha
  · obtain ⟨q', rfl, h1, h2⟩ := data_substS h q rfl hq
    exact ⟨q, q', rfl, rfl, .inl ⟨hq, h1, h2⟩⟩
  · generalize hj : SJ.arg s (.exp (.var z)) a' = j at h
    cases h <;> simp at hj
    case arg_EXP =>
      rename_i h'
      obtain ⟨rfl, rfl, rfl⟩ := hj
      generalize hj : SJ.exp s (.var z) _ = j at h'
      cases h' <;> simp at hj
      case exp_VAR_subst e₁ h'' _ =>
        obtain ⟨rfl, rfl, rfl⟩ := hj
        exact ⟨_, _, rfl, rfl, .inr ⟨z, rfl, .inl h''⟩⟩
      case exp_VAR h'' =>
        obtain ⟨rfl, rfl, rfl⟩ := hj
        exact ⟨_, _, rfl, rfl, .inr ⟨z, rfl, .inr ⟨h'', rfl⟩⟩⟩


section
variable {S : Store} {RX : Exp → Prop} {x : Id} {vs : List Exp}
  (hR : ∀ {e}, RX e → isData e = true)
  (hR' : ∀ {e e'}, RX e → isData e' = true → strip e' = strip e → RX e')
include hR hR'

theorem uncond_match {bs ps : List Arg} {r : Exp} {s : Subst} {qs' : List Param}
    {ams : List ArgMatch} {epr' : ExpPrems} (hb : ∀ a ∈ bs, ArgP a) (hp : ∀ a ∈ ps, ArgD a)
    (hg : GX S RX x vs r) (h₁ : Holds Fresh Bi (.stepArgmatch S [] (bs.zip ps) s qs' (some ams)))
    (h₂ : SubstR Fresh (.expprems s (.mk r []) epr')) (hl : ps.length = bs.length) :
    (∀ p ∈ ams, PV p) ∧ CX S RX x vs (ams.map Prod.fst) (.mk qs' (ams.map Prod.snd) epr') := by
  have hmj := mj_stepJ h₁
  simp only [MJ] at hmj
  obtain ⟨hpv', hc⟩ := hmj (pv_zip hb fun a ha => let ⟨q, hq, hd⟩ := hp a ha; ⟨q, hq, .inl hd⟩) (.inr trivial)
  rcases hc with ⟨rfl, hnm, -, hpe, -⟩ | ⟨z, b, t, qs₁, qs₂, qs₂', -, -, hq, -⟩
  · obtain rfl := pnames_nil hnm
    obtain ⟨r', rfl, hr⟩ := gx_expprems hR hR' h₂ hg
    have h0 : pvars ams = [] := by rw [hpe, pvars_zip hl, pva_nil_of_data hp]
    refine ⟨hpv', .uncond (by simp) (fun a ha => ?_) hr⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, q, rfl, -, ⟨hq, -⟩ | ⟨z, rfl, hz⟩⟩ := pv_cases (hpv' m hm)
    · exact ⟨q, rfl, hq⟩
    · have : z ∈ pvars ams := List.mem_flatMap.mpr ⟨_, hm, by rw [hz]; simp⟩
      simp [h0] at this
  · simp at hq

theorem open_match {bs ps : List Arg} {qs qs' : List Param} {r : Exp} {s : Subst}
    {ams : List ArgMatch} {epr' : ExpPrems} (hb : ∀ a ∈ bs, ArgP a)
    (ho : OpenCl S RX bs (.mk qs ps (.mk r [])))
    (h₁ : Holds Fresh Bi (.stepArgmatch S qs (bs.zip ps) s qs' (some ams)))
    (h₂ : SubstR Fresh (.expprems s (.mk r []) epr')) :
    (∀ p ∈ ams, PV p) ∧ OpenCl S RX (ams.map Prod.fst) (.mk qs' (ams.map Prod.snd) epr') := by
  obtain ⟨qs₀, ps₀, r₀, he, hlen, ha, hn, hv, hlive, hσ⟩ := ho
  simp only [Clause.mk.injEq, ExpPrems.mk.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hpz : pvars (bs.zip ps) = ps.flatMap pva := pvars_zip hlen
  have hmj := mj_stepJ h₁
  simp only [MJ] at hmj
  obtain ⟨hpv', hc⟩ := hmj (pv_zip hb hv) (by
    rcases hlive with ⟨hnd, -⟩ | rfl
    · exact .inl (hpz ▸ hnd)
    · exact .inr rfl)
  obtain ⟨r', rfl, h₂'⟩ := expprems_inv h₂
  have hpa := pvars_map ams
  have hzip := zip_fst_snd ams
  have hargv : ∀ a ∈ ams.map Prod.snd, ArgV a := by
    intro a ha'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, q, rfl, -, hq⟩ := hpv' m hm
    exact ⟨q, rfl, hq⟩
  refine ⟨hpv', ?_⟩
  rcases hc with ⟨rfl, hnm, hae, hpe, hrefl⟩ |
    ⟨z, b, t, qs₁, qs₂, qs₂', rfl, hbd, rfl, rfl, hn₂, ha₂, hz, hpe, hrefl⟩
  · refine ⟨qs', ams.map Prod.snd, r', rfl, by simp, hae ha, hnm ▸ hn, hargv, ?_, fun σ hm => ?_⟩
    · rcases hlive with ⟨hnd, hsub⟩ | rfl
      · rw [← hpa, hpe, hpz, hnm]; exact .inl ⟨hnd, hsub⟩
      · exact .inr (pnames_nil hnm)
    · rw [hzip] at hm
      exact bok_subst hR hR' h₂' rfl (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ => rfl) (hσ σ (hrefl σ hm))
  · have e1 : pnames (Param.exp z t :: qs₂) = z :: pnames qs₂ := rfl
    rw [pnames_append, e1] at hn
    obtain ⟨ha₁, ha₀⟩ := allExp_append.mp ha
    refine ⟨qs₁ ++ qs₂', ams.map Prod.snd, r', rfl, by simp,
      allExp_append.mpr ⟨ha₁, ha₂ fun q hq => ha₀ q (List.mem_cons_of_mem _ hq)⟩,
      by rw [pnames_append, hn₂]; exact hn.sublist ((List.sublist_cons_self _ _).append_left _),
      hargv, ?_, fun σ hm => ?_⟩
    · rcases hlive with ⟨hnd, hsub⟩ | hq
      · rw [← hpa, hpe, hpz]
        refine .inl ⟨hnd.erase z, fun w hw => ?_⟩
        obtain ⟨hwz, hw'⟩ := (hnd.mem_erase_iff).mp hw
        have := hsub w hw'
        rw [pnames_append, e1] at this
        rw [pnames_append, hn₂]
        rcases List.mem_append.mp this with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h hwz
          · exact List.mem_append_right _ h
      · simp at hq
    · rw [hzip] at hm
      refine bok_subst hR hR' h₂' rfl (fun y e₁ e₂ h₁ h₂ => ?_) (fun y e₁ h₁ => ?_) (fun y hy => ?_)
        (hσ _ (hrefl σ hm))
      · simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
        rw [h₁.2, h₂.2]
      · simp only [List.mem_singleton, Prod.mk.injEq] at h₁
        obtain ⟨rfl, rfl⟩ := h₁
        exact .inl ⟨hbd, by simp [upd]⟩
      · have : y ≠ z := fun h' => hy b (by simp [h'])
        simp [upd, this]

theorem open_guess {bs ps ps' : List Arg} {qs : List Param} {e : Exp} {prs : List Prem} {s : Subst}
    {epr' : ExpPrems} (ho : OpenCl S RX bs (.mk qs ps (.mk e prs)))
    (hv : ∀ x e, (x, e) ∈ s.exp → IsVal e ∧ ∃ t, Param.exp x t ∈ qs)
    (hn : (s.exp.map Prod.fst).Nodup)
    (hd : ∀ x y, (x, y) ∈ s.fun_ → ∃ ps t, Param.fun_ x ps t ∈ qs)
    (hl : ps.length = ps'.length) (h₂ : All2 (fun a b => SubstR Fresh (.arg s a b)) ps ps')
    (h₃ : SubstR Fresh (.expprems s (.mk e prs) epr')) :
    OpenCl S RX bs (.mk [] ps' epr') := by
  classical
  obtain ⟨qs₀, ps₀, r₀, he, hlen, ha, -, hv', -, hσ⟩ := ho
  simp only [Clause.mk.injEq, ExpPrems.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨r', rfl, h₃'⟩ := expprems_inv h₃
  have hf : s.fun_ = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨a, b⟩ hm => by
    obtain ⟨_, _, hm'⟩ := hd _ _ hm
    obtain ⟨_, _, he⟩ := ha _ hm'
    cases he
  have hu : ∀ y e₁ e₂, (y, e₁) ∈ s.exp → (y, e₂) ∈ s.exp → e₁ = e₂ :=
    fun _ _ _ h₁ h₂ => nodup_keys hn h₁ h₂
  have key : ∀ i (h₁ : i < ps.length) (h₂ : i < ps'.length), ∃ q q', ps[i] = .exp q ∧ ps'[i] = .exp q' ∧
      ((isData q = true ∧ isData q' = true ∧ strip q' = strip q) ∨
        ∃ z, q = .var z ∧ ((z, q') ∈ s.exp ∨ ((∀ e, (z, e) ∉ s.exp) ∧ q' = .var z))) :=
    fun i i₁ i₂ => arg_guess (hv' _ (List.getElem_mem _)) (h₂ i i₁ i₂)
  refine ⟨[], ps', r', rfl, by omega, by simp [AllExp], by simp [pnames], fun a ha' => ?_,
    .inr rfl, fun σ' hm => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
    obtain ⟨q, q', -, e2, ⟨-, d2, -⟩ | ⟨z, -, h | ⟨-, rfl⟩⟩⟩ := key i (by omega) hi
    · exact ⟨q', e2, .inl d2⟩
    · exact ⟨q', e2, .inl (isVal_data (hv _ _ h).1)⟩
    · exact ⟨_, e2, .inr ⟨z, rfl⟩⟩
  · let σ : Id → Exp := fun y => if h : ∃ e, (y, e) ∈ s.exp then h.choose else σ' y
    have hσb : ∀ y e, (y, e) ∈ s.exp → σ y = e := fun y e h => by
      have h' : ∃ e, (y, e) ∈ s.exp := ⟨e, h⟩
      simp only [σ, dif_pos h']
      exact hu _ _ _ h'.choose_spec h
    have hσn : ∀ y, (∀ e, (y, e) ∉ s.exp) → σ y = σ' y := fun y h => by
      have h' : ¬ ∃ e, (y, e) ∈ s.exp := fun ⟨e, he⟩ => h e he
      simp only [σ, dif_neg h']
    have hmσ : ∀ p ∈ bs.zip ps, MS σ p := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi₂ : i < ps.length := by simp at hi; omega
      have hi' : i < (bs.zip ps').length := by simp; omega
      obtain ⟨b, q₀, he, hm'⟩ := hm _ (List.getElem_mem (h := hi'))
      simp only [List.getElem_zip, Prod.mk.injEq] at he ⊢
      obtain ⟨q, q', e1, e2, ⟨d1, d2, s2⟩ | ⟨z, rfl, h | ⟨h, rfl⟩⟩⟩ := key i hi₂ (by omega)
      · rw [e2] at he
        simp only [Arg.exp.injEq] at he
        refine ⟨b, q, Prod.ext he.1 e1, ?_⟩
        rw [inst_data d1, ← s2, ← inst_data (σ := σ') d2, he.2]; exact hm'
      · rw [e2] at he
        simp only [Arg.exp.injEq] at he
        refine ⟨b, .var z, Prod.ext he.1 e1, ?_⟩
        rw [← he.2, inst_data (isVal_data (hv _ _ h).1)] at hm'
        simp only [inst, hσb z q' h]; exact hm'
      · rw [e2] at he
        simp only [Arg.exp.injEq] at he
        refine ⟨b, .var z, Prod.ext he.1 e1, ?_⟩
        rw [← he.2] at hm'
        simp only [inst, hσn z h]; exact hm'
    exact bok_subst hR hR' h₃' hf hu
      (fun y e₁ h => .inl ⟨isVal_data (hv _ _ h).1, by rw [hσb y e₁ h]⟩) hσn (hσ σ hmσ)

end


/-! ### One step -/

theorem flatMap_set_eq {α β : Type} (f : α → List β) : ∀ {l : List α} {n : Nat} {a a' : α},
    l[n]? = some a → f a' = f a → (l.set n a').flatMap f = l.flatMap f
  | [], _, _, _, hn, _ => by simp at hn
  | b :: l, 0, a, a', hn, hs => by simp at hn; subst hn; simp [hs]
  | b :: l, n + 1, a, a', hn, hs => by simp at hn; simp [flatMap_set_eq f hn hs]

section
variable {S : Store} {RX : Exp → Prop} {x : Id} {vs : List Exp} {qsx : List Param} {tx : Typ}
  {clsx : List Clause}
  (hR : ∀ {e}, RX e → isData e = true)
  (hR' : ∀ {e e'}, RX e → isData e' = true → strip e' = strip e → RX e')
  (hx : lookupFun S x = some ⟨qsx, tx, clsx⟩) (hne : clsx ≠ [])
  (hvs : ∀ v ∈ vs, PatE v) (hinit : ∀ c ∈ clsx, OpenCl S RX (vs.map .exp) c)
include hR hR' hx hne hvs hinit

def GXJ (S : Store) (RX : Exp → Prop) (x : Id) (vs : List Exp) : J → Prop
  | .stepExp S' e (some e') => S = S' →
      (∀ bs cls, e = .match_ bs cls → (∀ a ∈ bs, ArgP a) → (∀ c ∈ cls, CX S RX x vs bs c) →
        GX S RX x vs e') ∧
      (∀ as, e = .call x as → (∀ a ∈ as, ArgP a) → as.map stripA = (vs.map .exp).map stripA →
        GX S RX x vs e')
  | .stepClause S' c (some c') => S = S' → ∀ bs, (∀ a ∈ bs, ArgP a) → CX S RX x vs bs c →
      CX S RX x vs bs c'
  | _ => True

omit hx hne hvs hinit in
theorem gx_step_of {e e' : Exp} (h : Holds Fresh Bi (.stepExp S e (some e')))
    (ih : GXJ S RX x vs (.stepExp S e (some e'))) (hg : GX S RX x vs e) : GX S RX x vs e' := by
  cases hg with
  | good h' => exact .good (good_step hR hR' h h')
  | cinv hl hne hc hw hci hi => exact .cinv hl hne hc hw (callInv_step hl hne (by simpa using hc) h hci) hi
  | og hl hc ho => exact .og hl hc ((og_stepJ hc _ h : OGJ _ _ _ _) ⟨_, _, hl⟩ ho).1
  | vr z => exact absurd h var_noStep
  | callx ha hs => exact (ih rfl).2 _ rfl ha hs
  | mtch hb hc => exact (ih rfl).1 _ _ rfl hb hc

omit hR hR' hx hne hinit in
theorem vs_argD : ∀ a ∈ vs.map Arg.exp, ArgD a := by
  intro a ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  exact ⟨v, rfl, (hvs v hv).1⟩

theorem gx_stepJ {j : J} (h : Holds Fresh Bi j) : GXJ S RX x vs j := by
  induction h
  case stepExp_CALL_apply =>
    rename_i h
    simp only [GXJ]
    rintro rfl
    refine ⟨fun _ _ he => (by cases he), ?_⟩
    rintro as ⟨rfl, rfl⟩ ha hs
    rw [hx] at h; cases h
    exact .mtch ha fun c hc => .opn (open_args (vs_argD hvs) (fun a ha' => argP_d (ha a ha')) hs
      (hinit c hc))
  case stepExp_CALL_builtin =>
    rename_i h _ _ _
    simp only [GXJ]
    rintro rfl
    refine ⟨fun _ _ he => (by cases he), ?_⟩
    rintro as ⟨rfl, rfl⟩ ha hs
    rw [hx] at h; cases h; exact absurd rfl hne
  case stepExp_CALL_ctx =>
    rename_i hn h _
    simp only [GXJ]
    rintro rfl
    refine ⟨fun _ _ he => (by cases he), ?_⟩
    rintro as ⟨rfl, rfl⟩ ha hs
    obtain ⟨ha', hs'⟩ := argP_step h (ha _ (List.mem_of_getElem? hn))
    exact .callx (all_set' ha ha') ((map_set_eq stripA hn hs').trans hs)
  case stepExp_MATCH_match =>
    rename_i hl h₁ h₂ _
    simp only [GXJ]
    rintro rfl
    refine ⟨?_, fun _ he => (by cases he)⟩
    rintro bs cls ⟨rfl, rfl⟩ hb hc
    have hrest : GX S RX x vs (.match_ _ _) := .mtch hb fun c hc' => hc c (List.mem_cons_of_mem _ hc')
    have hcl : ∀ (ams : List ArgMatch), (∀ p ∈ ams, PV p) →
        CX S RX x vs (ams.map Prod.fst) (.mk [] (ams.map Prod.fst) (.mk (.match_ _ _) [])) :=
      fun ams hpv => .uncond rfl (fun a ha => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b, q, rfl, hb', -⟩ := hpv m hm
        exact ⟨b, rfl, hb'.1⟩) hrest
    have hargs : ∀ (ams : List ArgMatch), (∀ p ∈ ams, PV p) → ∀ a ∈ ams.map Prod.fst, ArgP a :=
      fun ams hpv a ha => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b, q, rfl, hb', -⟩ := hpv m hm
        exact ⟨b, rfl, hb'⟩
    cases hc _ (List.mem_cons_self ..) with
    | uncond hl₀ hp hg =>
      obtain ⟨hpv, hc₁⟩ := uncond_match hR hR' hb hp hg h₁ h₂ hl₀
      refine .mtch (hargs _ hpv) fun c hc' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact hc₁
      · exact hcl _ hpv
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, -⟩ := id ho
      simp only [Clause.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hpv, hc₁⟩ := open_match hR hR' hb ho h₁ h₂
      refine .mtch (hargs _ hpv) fun c hc' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact .opn hc₁
      · exact hcl _ hpv
  case stepExp_MATCH_match_fail =>
    simp only [GXJ]
    rintro rfl
    refine ⟨?_, fun _ he => (by cases he)⟩
    rintro bs cls ⟨rfl, rfl⟩ hb hc
    exact .mtch hb fun c hc' => hc c (List.mem_cons_of_mem _ hc')
  case stepExp_MATCH_guess =>
    rename_i h₁ hv hn _ hd hl h₂ h₃ _ _ _ _ _ _ _ _ _
    simp only [GXJ]
    rintro rfl
    refine ⟨?_, fun _ he => (by cases he)⟩
    rintro bs cls ⟨rfl, rfl⟩ hb hc
    refine .mtch hb fun c hc' => ?_
    rcases List.mem_cons.mp hc' with rfl | hc'
    · cases hc _ (List.mem_cons_self ..) with
      | uncond hl₀ hp hgr =>
        obtain rfl := subst_empty hv hd
        obtain ⟨hp', -⟩ := args_subst hl h₂ hp argD_subst
        obtain ⟨r', he, hr⟩ := gx_expprems hR hR' h₃ hgr; cases he
        exact .uncond (by omega) hp' hr
      | opn ho => exact .opn (open_guess hR hR' ho hv hn hd.2.1 hl h₂ h₃)
    · exact hc c (List.mem_cons_of_mem _ hc')
  case stepExp_MATCH_true =>
    simp only [GXJ]
    rintro rfl
    refine ⟨?_, fun _ he => (by cases he)⟩
    rintro bs cls ⟨rfl, rfl⟩ hb hc
    cases hc _ (List.mem_cons_self ..) with
    | uncond _ _ hgr => exact hgr
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, -, -, -, -, -, hσ⟩ := ho
      simp only [Clause.mk.injEq, ExpPrems.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, -⟩ := he
      exact bok_gx (hσ Exp.var (by simp))
  case stepExp_MATCH_false =>
    simp only [GXJ]
    rintro rfl
    refine ⟨?_, fun _ he => (by cases he)⟩
    rintro bs cls ⟨rfl, rfl⟩ hb hc
    cases hc _ (List.mem_cons_self ..) with
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, -⟩ := ho
      simp at he
  case stepExp_MATCH_ctx1 =>
    rename_i hn h _
    simp only [GXJ]
    rintro rfl
    refine ⟨?_, fun _ he => (by cases he)⟩
    rintro bs cls ⟨rfl, rfl⟩ hb hc
    obtain ⟨ha', hs⟩ := argP_step h (hb _ (List.mem_of_getElem? hn))
    have hb' := all_set' (n := ‹Nat›) hb ha'
    exact .mtch hb' fun c hc' => cx_args hb hb' (map_set_eq stripA hn hs) (hc c hc')
  case stepExp_MATCH_ctx2 =>
    rename_i hn _ ih
    simp only [GXJ] at ih ⊢
    rintro rfl
    refine ⟨?_, fun _ he => (by cases he)⟩
    rintro bs cls ⟨rfl, rfl⟩ hb hc
    refine .mtch hb fun c hc' => ?_
    rcases List.mem_or_eq_of_mem_set hc' with hc' | rfl
    · exact hc c hc'
    · exact ih rfl _ hb (hc _ (List.mem_of_getElem? hn))
  case stepClause_CLAUSE_ctx1 =>
    rename_i hn h _
    simp only [GXJ]
    rintro rfl bs hb hc
    cases hc with
    | uncond => simp at hn
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, hlen, ha, hnd, hv, hlive, hσ⟩ := ho
      simp only [Clause.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hnm, hq'⟩ := param_step h (ha _ (List.mem_of_getElem? hn))
      have hpn := map_set_eq Param.name hn hnm
      refine .opn ⟨_, _, _, rfl, hlen, all_set' ha hq', ?_, hv, ?_, hσ⟩
      · show (List.map Param.name _).Nodup
        rw [hpn]; exact hnd
      · rcases hlive with ⟨h1, h2⟩ | rfl
        · exact .inl ⟨h1, fun z hz => by show z ∈ List.map Param.name _; rw [hpn]; exact h2 z hz⟩
        · simp at hn
  case stepClause_CLAUSE_ctx2 =>
    rename_i hn h _
    simp only [GXJ]
    rintro rfl bs hb hc
    cases hc with
    | uncond hl₀ hp hgr =>
      obtain ⟨ha', -⟩ := argD_step h (hp _ (List.mem_of_getElem? hn))
      exact .uncond (by simpa using hl₀) (all_set' hp ha') hgr
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, hlen, ha, hnd, hv, hlive, hσ⟩ := ho
      simp only [Clause.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨q, hq, hqd⟩ : ArgD _ := by
        obtain ⟨q, hq, hq' | ⟨z, rfl⟩⟩ := hv _ (List.mem_of_getElem? hn)
        · exact ⟨q, hq, hq'⟩
        · subst hq
          obtain ⟨e', -, h'⟩ := stepArg_exp h
          exact absurd h' var_noStep
      subst hq
      obtain ⟨⟨q', rfl, hqd'⟩, hs⟩ := argD_step h ⟨q, rfl, hqd⟩
      simp only [stripA, Arg.exp.injEq] at hs
      have hpva := flatMap_set_eq pva hn (a' := .exp q') (by rw [pva_data hqd, pva_data hqd'])
      refine .opn ⟨_, _, _, rfl, by simpa using hlen, ha, hnd, all_set' hv ⟨q', rfl, .inl hqd'⟩, ?_,
        fun σ hm => hσ σ (ms_rel (by simp) (fun i i₁ i₂ => ?_) hm)⟩
      · rw [hpva]; exact hlive
      · rw [List.getElem_set]
        split
        · rename_i hni; subst hni
          exact .inr ⟨q, q', (List.getElem?_eq_some_iff.mp hn).2, rfl, hqd, hqd', hs⟩
        · exact .inl rfl
  case stepClause_CLAUSE_ctx3 =>
    rename_i h ih
    simp only [GXJ] at ih ⊢
    rintro rfl bs hb hc
    cases hc with
    | uncond hl₀ hp hgr => exact .uncond hl₀ hp (gx_step_of hR hR' h ih hgr)
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, hlen, ha, hnd, hv, hlive, hσ⟩ := ho
      simp only [Clause.mk.injEq, ExpPrems.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact .opn ⟨_, _, _, rfl, hlen, ha, hnd, hv, hlive, fun σ hm => bok_step hR hR' h (hσ σ hm)⟩
  case stepClause_CLAUSE_ctx4 =>
    rename_i h _ _
    simp only [GXJ]
    rintro rfl bs hb hc
    cases hc with
    | uncond => exact (no_stepPrems_nil h rfl).elim
    | opn ho =>
      obtain ⟨qs₀, ps₀, r₀, he, -⟩ := ho
      simp only [Clause.mk.injEq, ExpPrems.mk.injEq] at he
      obtain ⟨-, -, -, rfl⟩ := he
      exact (no_stepPrems_nil h rfl).elim
  all_goals first
    | trivial
    | (simp only [GXJ]; done)
    | (simp only [GXJ]; rintro _; exact ⟨fun _ _ he => (by cases he), fun _ he => (by cases he)⟩)

end


/-! ## Soundness -/

section
variable {S : Store} {RX : Exp → Prop} {x : Id} {vs : List Exp} {qsx : List Param} {tx : Typ}
  {clsx : List Clause}
  (hR : ∀ {e}, RX e → isData e = true)
  (hR' : ∀ {e e'}, RX e → isData e' = true → strip e' = strip e → RX e')
  (hx : lookupFun S x = some ⟨qsx, tx, clsx⟩) (hne : clsx ≠ [])
  (hvs : ∀ v ∈ vs, PatE v) (hinit : ∀ c ∈ clsx, OpenCl S RX (vs.map .exp) c)
include hR hR' hx hne hvs hinit

theorem gx_step {e e' : Exp} (h : Holds Fresh Bi (.stepExp S e (some e'))) (hg : GX S RX x vs e) :
    GX S RX x vs e' :=
  gx_step_of hR hR' h (gx_stepJ hR hR' hx hne hvs hinit h) hg

theorem gx_reduce {j : J} (h : Holds Fresh Bi j) :
    ∀ {e w}, j = .reduceExp S e (some w) → GX S RX x vs e → GX S RX x vs w := by
  induction h with
  | reduceExp_refl => intro e w hj hg; cases hj; exact hg
  | reduceExp_step h₁ _ _ ih₂ =>
    intro e w hj hg; cases hj; exact ih₂ rfl (gx_step hR hR' hx hne hvs hinit h₁ hg)
  | _ => intro e w hj; cases hj

omit hR' hx hne hvs hinit in
theorem gx_val {w : Exp} (hg : GX S RX x vs w) (hw : IsVal w) : RX w := by
  cases hg with
  | good h =>
    cases h with
    | res h => exact h
    | mtch => cases hw
  | cinv _ _ _ _ hci hi =>
    rcases hci with ⟨_, rfl, _⟩ | hg
    · cases hw
    · cases hg with
      | res h => exact hi _ h
      | mtch => cases hw
  | og _ _ ho => cases ho <;> cases hw
  | vr => cases hw
  | callx => cases hw
  | mtch => cases hw

theorem gx_sound {w : Exp} (h : CallEval Fresh Bi S x (vs.map .exp) w) : RX w := by
  obtain ⟨hr, hw⟩ := h
  have hpv : ∀ a ∈ vs.map Arg.exp, ArgP a := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, rfl, hvs v hv⟩
  exact gx_val hR (gx_reduce hR hR' hx hne hvs hinit hr rfl (.callx hpv rfl)) hw

end

/-! ### The definitions handled here, and what their values are -/

/-- A result `r` of a clause: a variable, data, or a call `$g(z)` of a definition made of closed
clauses. -/
def VarRes (S : Store) (r : Exp) : Prop :=
  (∃ z, r = .var z) ∨ isData r = true ∨
  ∃ g z qs t clsg, r = .call g [.exp (.var z)] ∧ lookupFun S g = some ⟨qs, t, clsg⟩ ∧ clsg ≠ [] ∧
    ∀ c ∈ clsg, ClosedCl 1 c

/-- A clause handled here: `n` patterns that are variables (each once, all quantified) or
data, quantified expression variables with different names, no premises, and a `VarRes`
result. -/
def VarCl (S : Store) (n : Nat) (c : Clause) : Prop :=
  ∃ qs ps r, c = .mk qs ps (.mk r []) ∧ ps.length = n ∧ AllExp qs ∧ (pnames qs).Nodup ∧
    (∀ a ∈ ps, ArgV a) ∧ (ps.flatMap pva).Nodup ∧ (∀ z ∈ ps.flatMap pva, z ∈ pnames qs) ∧ VarRes S r

/-- The possible values of `$x(vs)`: up to shape, the result of a clause whose patterns match
`vs` with some values `σ` of its variables: `σ z` for a result `z`, the result itself for data,
and a possible value of `$g(σ z)` for a result `$g(z)`. -/
def ResX (S : Store) (clsx : List Clause) (vs : List Exp) (w : Exp) : Prop :=
  isData w = true ∧ ∃ qs ps r, Clause.mk qs ps (.mk r []) ∈ clsx ∧ ∃ σ : Id → Exp,
    (∀ p ∈ (vs.map Arg.exp).zip ps, MS σ p) ∧
    ((∃ z, r = .var z ∧ strip w = strip (σ z)) ∨ (isData r = true ∧ strip w = strip r) ∨
      ∃ g z qs t clsg, r = .call g [.exp (.var z)] ∧ lookupFun S g = some ⟨qs, t, clsg⟩ ∧
        ResOf clsg [σ z] w)

theorem resX_data {S clsx vs w} (h : ResX S clsx vs w) : isData w = true := h.1

theorem resX_strip {S clsx vs w w'} (h : ResX S clsx vs w) (hd : isData w' = true)
    (hs : strip w' = strip w) : ResX S clsx vs w' := by
  obtain ⟨-, qs, ps, r, hc, σ, hm, h⟩ := h
  refine ⟨hd, qs, ps, r, hc, σ, hm, ?_⟩
  rcases h with ⟨z, rfl, h⟩ | ⟨hr, h⟩ | ⟨g, z, qs', t, clsg, rfl, hl, h⟩
  · exact .inl ⟨z, rfl, hs.trans h⟩
  · exact .inr (.inl ⟨hr, hs.trans h⟩)
  · exact .inr (.inr ⟨g, z, qs', t, clsg, rfl, hl, resOf_strip h hd hs⟩)

theorem varCl_open {S : Store} {clsx : List Clause} {vs : List Exp} {c : Clause} (hc : c ∈ clsx)
    (hv : VarCl S vs.length c) : OpenCl S (ResX S clsx vs) (vs.map .exp) c := by
  obtain ⟨qs, ps, r, rfl, hl, ha, hn, hav, hnd, hsub, hr⟩ := hv
  refine ⟨qs, ps, r, rfl, by simp [hl], ha, hn, hav, .inl ⟨hnd, hsub⟩, fun σ hm => ?_⟩
  rcases hr with ⟨z, rfl⟩ | hr | ⟨g, z, qs', t, clsg, rfl, hl', hne', hcg⟩
  · exact .inl ⟨z, rfl, fun w hd hs => ⟨hd, qs, ps, _, hc, σ, hm, .inl ⟨z, rfl, hs⟩⟩⟩
  · exact .inr (.inr (.inr (.res ⟨hr, qs, ps, r, hc, σ, hm, .inr (.inl ⟨hr, rfl⟩)⟩)))
  · exact .inr (.inl ⟨g, qs', t, clsg, z, hl', hne', hcg, .call,
      fun w hw => ⟨hw.1, qs, ps, _, hc, σ, hm, .inr (.inr ⟨g, z, qs', t, clsg, rfl, hl', hw⟩)⟩⟩)

/-- **Soundness (step 9c).** A value of `$x(vs)`, for a definition whose clauses are `VarCl`
and pattern-shaped values `vs`, is a possible value `ResX`. -/
theorem varEval_sound {S : Store} {x : Id} {qs : List Param} {t : Typ} {cls : List Clause}
    {vs : List Exp} {w : Exp} (hl : lookupFun S x = some ⟨qs, t, cls⟩) (hne : cls ≠ [])
    (hcls : ∀ c ∈ cls, VarCl S vs.length c) (hv : ∀ v ∈ vs, PatE v)
    (h : CallEval Fresh Bi S x (vs.map .exp) w) : ResX S cls vs w :=
  gx_sound resX_data resX_strip hl hne hv (fun c hc => varCl_open hc (hcls c hc)) h


/-! ## Completeness

The first clause whose data patterns match (all earlier ones differ in a data pattern) gives
its result: data patterns are checked into values, then the pairs are matched from the last one
on, binding each pattern variable with `Step_argmatch/EXP`, and `MATCH-true` gives the body with
the variable replaced by its value. -/

section
variable {S : Store}

/-- A quantifier type that substitution leaves alone (`$subst_typ` of a type name or an operator
type). -/
def SimpleT (τ : Typ) : Prop := (∃ y, τ = .var y []) ∨ τ = .op (.num .nat) ∨ τ = .op .bool

def pvE (e : Exp) : List Id :=
  match e with
  | .var z => [z]
  | _ => []

def pv (pe : List Exp) : List Id := pe.flatMap pvE

theorem mem_pv {pe : List Exp} {z : Id} (h : Exp.var z ∈ pe) : z ∈ pv pe :=
  List.mem_flatMap.mpr ⟨_, h, by simp [pvE]⟩

theorem pv_append (l₁ l₂ : List Exp) : pv (l₁ ++ l₂) = pv l₁ ++ pv l₂ := by simp [pv]

/-- Checked data, or a call of a definition on checked data: no variables. -/
def Cl (S : Store) (e : Exp) : Prop := Ck S e ∨ ∃ g v, e = .call g [.exp v] ∧ Ck S v

/-- A body `e` that becomes `fin` once the variables of the patterns `pe` get the values `vs`:
closed already, or the variable `z` (or `$g(z)`) of a pattern. -/
def Bd (S : Store) (pe vs : List Exp) (e fin : Exp) : Prop :=
  (Cl S e ∧ fin = e) ∨ ∃ z v, (Exp.var z, v) ∈ pe.zip vs ∧
    ((e = .var z ∧ fin = v) ∨ ∃ g, e = .call g [.exp (.var z)] ∧ fin = .call g [.exp v])

theorem simple_subst {s : Subst} (hs : s.typ = []) {τ : Typ} (h : SimpleT τ) :
    SubstR Fresh (.typ s τ τ) := by
  rcases h with ⟨y, rfl⟩ | rfl | rfl
  · exact .typ_VAR (by simp [hs]) rfl (fun _ h => by simp at h)
  · exact .typ_optyp
  · exact .typ_optyp

theorem params_id {s : Subst} (hs : s.typ = []) {qs : List Param}
    (h : ∀ q ∈ qs, ∃ z τ, q = .exp z τ ∧ SimpleT τ) :
    All2 (fun a b => SubstR Fresh (.param s a b)) qs qs :=
  all2_refl fun q hq => by
    obtain ⟨z, τ, rfl, hτ⟩ := h q hq
    exact .param_EXP (simple_subst hs hτ)

theorem ck_subst_any {s : Subst} (hs : s.typ = []) {e : Exp} (h : Ck S e) :
    SubstR Fresh (.exp s e e) := by
  induction h with
  | num => exact .exp_num
  | bool => exact .exp_BOOL
  | text => exact .exp_TEXT
  | tup _ ih => exact .exp_TUP rfl (all2_refl ih)
  | inj _ ih =>
    exact .exp_INJ (simple_subst hs (.inl ⟨_, rfl⟩)) ih rfl
      (fun a b ha hb => by cases ha; cases hb; exact subst_trueqpr _)
  | injU _ _ _ ih => exact .exp_INJ (simple_subst hs (.inl ⟨_, rfl⟩)) ih rfl (fun a b ha => by cases ha)
  | none => exact .exp_OPT rfl (fun a b ha => by cases ha)
  | some _ ih => exact .exp_OPT rfl (fun a b ha hb => by cases ha; cases hb; exact ih)
  | list _ ih => exact .exp_LIST rfl (all2_refl ih)

theorem substFun_id {s : Subst} (hf : s.fun_ = []) (g : Id) : SubstFun s g g :=
  .inr ⟨fun y h => by simp [hf] at h, rfl⟩

theorem subst_call1 {s : Subst} (hf : s.fun_ = []) {g : Id} {e e' : Exp}
    (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.exp s (.call g [.exp e]) (.call g [.exp e'])) :=
  .exp_CALL (substFun_id hf g) rfl fun i h₁ h₂ => by
    simp only [List.length_singleton, Nat.lt_one_iff] at h₁
    subst h₁; exact .arg_EXP h

theorem cl_subst {s : Subst} (hs : s.typ = []) (hf : s.fun_ = []) {e : Exp} (h : Cl S e) :
    SubstR Fresh (.exp s e e) := by
  rcases h with h | ⟨g, v, rfl, hv⟩
  · exact ck_subst_any hs h
  · exact subst_call1 hf (ck_subst_any hs hv)

theorem expprems_of {s : Subst} {e e' : Exp} (h : SubstR Fresh (.exp s e e')) :
    SubstR Fresh (.expprems s (.mk e []) (.mk e' [])) :=
  .expprems .refreshPrems_nil (by rw [subst_append_empty]; exact h) rfl (fun _ h => by simp at h)

theorem bd_step {pe vs : List Exp} {p v e fin : Exp} {s : Subst} (hs : s.typ = []) (hf : s.fun_ = [])
    (hl : pe.length = vs.length)
    (hcase : (IsVal p ∧ s = {}) ∨ ∃ z, p = .var z ∧ s = { exp := [(z, v)] } ∧ z ∉ pv pe)
    (hv : Ck S v) (hb : Bd S (pe ++ [p]) (vs ++ [v]) e fin) :
    ∃ e', SubstR Fresh (.exp s e e') ∧ Bd S pe vs e' fin := by
  rcases hb with ⟨hc, rfl⟩ | ⟨z, w, hm, he⟩
  · exact ⟨_, cl_subst hs hf hc, .inl ⟨hc, rfl⟩⟩
  · rw [zip_concat hl] at hm
    rcases List.mem_append.mp hm with hm | hm
    · have hz : z ∈ pv pe := mem_pv (List.of_mem_zip hm).1
      have hnot : ∀ e₁, (z, e₁) ∉ s.exp := by
        rcases hcase with ⟨_, rfl⟩ | ⟨z₀, -, rfl, hz₀⟩
        · simp
        · intro e₁ h
          simp only [List.mem_singleton, Prod.mk.injEq] at h
          exact hz₀ (h.1 ▸ hz)
      rcases he with ⟨rfl, rfl⟩ | ⟨g, rfl, rfl⟩
      · exact ⟨_, .exp_VAR hnot, .inr ⟨z, _, hm, .inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨_, subst_call1 hf (.exp_VAR hnot), .inr ⟨z, w, hm, .inr ⟨g, rfl, rfl⟩⟩⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨hp, hw⟩ := hm
      subst hp
      have hv' : Ck S w := hw ▸ hv
      rcases hcase with ⟨hp, -⟩ | ⟨z₀, hz₀, rfl, -⟩
      · cases hp
      · cases hz₀
        have hmem : (z, w) ∈ ({ exp := [(z, v)] } : Subst).exp := by simp [hw]
        have hlast : Last ({ exp := [(z, v)] } : Subst).exp z w := hw ▸ .single
        rcases he with ⟨rfl, rfl⟩ | ⟨g, rfl, rfl⟩
        · exact ⟨_, .exp_VAR_subst hmem hlast, .inl ⟨.inl hv', rfl⟩⟩
        · exact ⟨_, subst_call1 hf (.exp_VAR_subst hmem hlast), .inl ⟨.inr ⟨g, w, rfl, hv'⟩, rfl⟩⟩

theorem bd_nil {e fin : Exp} (h : Bd S [] [] e fin) : fin = e := by
  rcases h with ⟨-, rfl⟩ | ⟨z, v, hm, -⟩
  · rfl
  · simp at hm

theorem pnames_simple {qs : List Param} (h : ∀ q ∈ qs, ∃ z τ, q = .exp z τ ∧ SimpleT τ) {z : Id}
    (hz : z ∈ pnames qs) : ∃ τ, Param.exp z τ ∈ qs := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  obtain ⟨z', τ, rfl, -⟩ := h q hq
  exact ⟨τ, hq⟩

/-- Matching all pairs of the first clause, from the last one on. -/
theorem match_bind : ∀ (n : Nat) (vs pe : List Exp) (qs : List Param) (e fin : Exp)
    (cls : List Clause), vs.length = n → pe.length = n →
    (∀ v ∈ vs, Ck S v ∧ IsVal v) →
    (∀ q ∈ pe.zip vs, (∃ z, q.1 = .var z) ∨ (IsVal q.1 ∧ SameVal q.2 q.1)) →
    (∀ q ∈ qs, ∃ z τ, q = .exp z τ ∧ SimpleT τ) → (pnames qs).Nodup → (pv pe).Nodup →
    (∀ z, z ∈ pnames qs ↔ z ∈ pv pe) → Bd S pe vs e fin →
    Holds Fresh Bi (.reduceExp S (.match_ (vs.map .exp) (.mk qs (pe.map .exp) (.mk e []) :: cls))
      (some fin))
  | 0, vs, pe, qs, e, fin, cls, hn, hpn, _, _, _, _, _, hq, hb => by
    obtain rfl := List.length_eq_zero_iff.mp hn
    obtain rfl := List.length_eq_zero_iff.mp hpn
    have : qs = [] := pnames_nil (List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
      simpa [pv] using (hq z).mp hz)
    subst this
    rw [bd_nil hb]
    exact reduce_one .stepExp_MATCH_true
  | n + 1, vs, pe, qs, e, fin, cls, hn, hpn, hvs, hpair, hqs, hqn, hnd, hq, hb => by
    obtain ⟨vs', v, rfl⟩ := concat_of_ne_nil (List.ne_nil_of_length_eq_add_one hn)
    obtain ⟨pe', p, rfl⟩ := concat_of_ne_nil (List.ne_nil_of_length_eq_add_one hpn)
    have hl' : pe'.length = vs'.length := by simp at hn hpn; omega
    have hzip : ((vs' ++ [v]).map Arg.exp).zip ((pe' ++ [p]).map Arg.exp) =
        (vs'.map Arg.exp).zip (pe'.map Arg.exp) ++ [(.exp v, .exp p)] := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact zip_concat (by simpa using hl'.symm)
    have hfst : ((vs'.map Arg.exp).zip (pe'.map Arg.exp)).map (·.1) = vs'.map Arg.exp :=
      List.map_fst_zip (by simp [hl'])
    have hsnd : ((vs'.map Arg.exp).zip (pe'.map Arg.exp)).map (·.2) = pe'.map Arg.exp :=
      List.map_snd_zip (by simp [hl'])
    have hv := hvs v (by simp)
    have hvs' : ∀ w ∈ vs', Ck S w ∧ IsVal w := fun w hw => hvs w (by simp [hw])
    rw [zip_concat hl'] at hpair
    have hpair' : ∀ q ∈ pe'.zip vs', (∃ z, q.1 = .var z) ∨ (IsVal q.1 ∧ SameVal q.2 q.1) :=
      fun q hq' => hpair q (List.mem_append_left _ hq')
    rw [pv_append] at hnd hq
    have hnd' := (List.nodup_append.mp hnd).1
    rcases hpair (p, v) (by simp) with ⟨z, rfl⟩ | ⟨hp, hsv⟩
    · -- bind `z`
      have hz : z ∉ pv pe' := by
        intro h
        have := (List.nodup_append.mp hnd).2.2 z h z (by simp [pv, pvE])
        exact this rfl
      obtain ⟨τ, hτ⟩ := pnames_simple hqs ((hq z).mpr (by simp [pv, pvE]))
      obtain ⟨qa, qb, rfl⟩ := List.append_of_mem hτ
      have hqs' : ∀ q ∈ qa ++ qb, ∃ z τ, q = .exp z τ ∧ SimpleT τ :=
        fun q h => hqs q (by rcases List.mem_append.mp h with h | h <;> simp [h])
      have hqb : ∀ q ∈ qb, ∃ z τ, q = .exp z τ ∧ SimpleT τ := fun q h => hqs' q (by simp [h])
      have hin : Holds Fresh Bi (.stepArgmatch S [.exp z τ] [(.exp v, .exp (.var z))]
          { exp := [(z, v)] } [] (some [])) := .stepArgmatch_EXP
      have h₁ : Holds Fresh Bi (.stepArgmatch S (qa ++ .exp z τ :: qb)
          (((vs' ++ [v]).map Arg.exp).zip ((pe' ++ [Exp.var z]).map Arg.exp)) { exp := [(z, v)] }
          (qa ++ qb) (some ((vs'.map Arg.exp).zip (pe'.map Arg.exp)))) := by
        rw [hzip]
        have := Holds.stepArgmatch_ctx (qs₁ := qa) (qs₂ := qb) (qs₂' := qb) (ams₂ := []) (ams₂' := [])
          (ams₁ := (vs'.map Arg.exp).zip (pe'.map Arg.exp)) hin rfl (params_id rfl hqb) rfl
          (fun _ h => by simp at h) (fun _ h => by simp at h)
        simpa using this
      obtain ⟨e', he', hb'⟩ := bd_step (S := S) (Fresh := Fresh) rfl rfl hl'
        (.inr ⟨z, rfl, rfl, hz⟩) hv.1 hb
      have hstep := Holds.stepExp_MATCH_match (cls := cls) (epr := .mk e []) (by simpa using hl'.symm)
        h₁ (expprems_of he')
      rw [hfst, hsnd] at hstep
      have e1 : pnames (qa ++ Param.exp z τ :: qb) = pnames qa ++ z :: pnames qb := by
        rw [pnames_append]; rfl
      rw [e1, List.nodup_middle, List.nodup_cons] at hqn
      refine .reduceExp_step hstep (match_bind n vs' pe' (qa ++ qb) e' fin _ (by simp at hn; omega)
        (by simp at hpn; omega) hvs' hpair' hqs' (by rw [pnames_append]; exact hqn.2) hnd'
        (fun w => ?_) hb')
      have hw := hq w
      rw [e1] at hw
      have hpz : pv [Exp.var z] = [z] := rfl
      rw [hpz, pnames_append] at *
      constructor
      · intro h
        have h' : w ∈ pnames qa ++ z :: pnames qb := by
          rcases List.mem_append.mp h with h | h <;> simp [h]
        rcases List.mem_append.mp (hw.mp h') with h'' | h''
        · exact h''
        · have : w = z := by simpa [pv, pvE] using h''
          subst this
          exact absurd h hqn.1
      · intro h
        have h' := hw.mpr (List.mem_append_left _ h)
        rcases List.mem_append.mp h' with h'' | h''
        · exact List.mem_append_left _ h''
        · rcases List.mem_cons.mp h'' with h'' | h''
          · subst h''; exact absurd h hz
          · exact List.mem_append_right _ h''
    · -- a data pair
      have hin : Holds Fresh Bi (.stepArgmatch S [] [(.exp v, .exp p)] {} [] (some [])) := by
        have := Holds.stepArgmatch_EXP_exp (Fresh := Fresh) (Bi := Bi) (S := S) (qs := []) (ems := [])
          (Holds.stepExpmatch_plain (.stepExpmatchPlain_eq hv.2 hp hsv))
        simpa using this
      have h₁ : Holds Fresh Bi (.stepArgmatch S qs
          (((vs' ++ [v]).map Arg.exp).zip ((pe' ++ [p]).map Arg.exp)) {} qs
          (some ((vs'.map Arg.exp).zip (pe'.map Arg.exp)))) := by
        rw [hzip]
        have := Holds.stepArgmatch_ctx (qs₁ := []) (qs₂ := qs) (qs₂' := qs) (ams₂ := []) (ams₂' := [])
          (ams₁ := (vs'.map Arg.exp).zip (pe'.map Arg.exp)) hin rfl (params_id rfl hqs) rfl
          (fun _ h => by simp at h) (fun _ h => by simp at h)
        simpa using this
      obtain ⟨e', he', hb'⟩ := bd_step (S := S) (Fresh := Fresh) rfl rfl hl' (.inl ⟨hp, rfl⟩) hv.1 hb
      have hstep := Holds.stepExp_MATCH_match (cls := cls) (epr := .mk e []) (by simpa using hl'.symm)
        h₁ (expprems_of he')
      rw [hfst, hsnd] at hstep
      have hpvp : pv [p] = [] := by cases hp <;> rfl
      refine .reduceExp_step hstep (match_bind n vs' pe' qs e' fin _ (by simp at hn; omega)
        (by simp at hpn; omega) hvs' hpair' hqs hqn hnd' (fun w => by rw [hq w, hpvp, List.append_nil]) hb')

end


section
variable {S : Store}

theorem pvE_chk (e : Exp) : pvE (chk e) = pvE e := by
  cases e with
  | opt eo => cases eo <;> rfl
  | _ => rfl

theorem pv_chk (pe : List Exp) : pv (pe.map chk) = pv pe := by
  simp [pv, List.flatMap_map, pvE_chk]

/-- Checking the data patterns of the first clause (variables stay). -/
theorem clause_ck' {as : List Arg} {qs : List Param} {pe : List Exp} {epr : ExpPrems}
    {cls : List Clause} (hps : ∀ p ∈ pe, (∃ z, p = .var z) ∨ Ck S p) :
    Holds Fresh Bi (.reduceExp S (.match_ as (.mk qs (pe.map .exp) epr :: cls))
      (some (.match_ as (.mk qs ((pe.map chk).map .exp) epr :: cls)))) := by
  refine reduce_list chk pe (fun l => .match_ as (.mk qs (l.map .exp) epr :: cls)) ?_ fun p hp => ?_
  · intro l n e e' hn he
    have hc := Holds.stepClause_CLAUSE_ctx2 (Fresh := Fresh) (Bi := Bi) (S := S) (qs := qs) (epr := epr)
      (as := l.map .exp) (n := n) (by simp [hn]) (.stepArg_EXP_ctx he)
    have := Holds.stepExp_MATCH_ctx2 (as := as) (cls := _ :: cls) (n := 0) rfl hc
    simpa [List.map_set] using this
  · rcases hps p hp with ⟨z, rfl⟩ | h
    · exact .reduceExp_refl
    · exact ck_reduce h

/-- A value pair that differs: `MATCH-match-fail` skips the clause. -/
theorem match_fail_any {vs pe : List Exp} {qs : List Param} {e : Exp} {prs : List Prem}
    {cls : List Clause} (hl : vs.length = pe.length) {i : Nat} (h₁ : i < vs.length)
    (h₂ : i < pe.length) (hv : IsVal vs[i]) (hq : IsVal pe[i]) (hne : ¬ SameVal vs[i] pe[i]) :
    Holds Fresh Bi (.stepExp S (.match_ (vs.map .exp) (.mk qs (pe.map .exp) (.mk e prs) :: cls))
      (some (.match_ (vs.map .exp) cls))) := by
  have hin : Holds Fresh Bi (.stepArgmatch S [] [(.exp vs[i], .exp pe[i])] {} [] none) :=
    .stepArgmatch_EXP_fail (.stepExpmatch_plain_fail (.stepExpmatchPlain_neq hv hq hne))
  set l := (vs.map Arg.exp).zip (pe.map Arg.exp)
  have hil : i < l.length := by simp [l, h₁, h₂]
  have hli : l[i] = (.exp vs[i], .exp pe[i]) := by simp [l]
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [List.getElem_cons_drop]; exact (List.take_append_drop i l).symm
  have h : Holds Fresh Bi (.stepArgmatch S qs l {} [] none) := by
    rw [hsplit, hli]
    have := Holds.stepArgmatch_ctx_fail (qs₁ := []) (qs₂ := qs) (ams₁ := l.take i)
      (ams₂ := l.drop (i + 1)) hin
    simpa using this
  exact .stepExp_MATCH_match_fail (by simpa using hl) h

/-- A clause handled by completeness: quantifiers of simple types, one for each pattern
variable; patterns that are variables or checked data; a result that is checked data, a
pattern variable, or `$g(z)` of a pattern variable `z`. -/
def VarCk (S : Store) (n : Nat) (c : Clause) : Prop :=
  ∃ (qs : List Param) (pe : List Exp) (r : Exp), c = .mk qs (pe.map .exp) (.mk r []) ∧ pe.length = n ∧
    (∀ q ∈ qs, ∃ z τ, q = .exp z τ ∧ SimpleT τ) ∧ (pnames qs).Nodup ∧
    (∀ p ∈ pe, (∃ z, p = .var z) ∨ Ck S p) ∧ (pv pe).Nodup ∧ (∀ z, z ∈ pnames qs ↔ z ∈ pv pe) ∧
    (Ck S r ∨ ∃ z, z ∈ pv pe ∧ (r = .var z ∨ ∃ g, r = .call g [.exp (.var z)]))

/-- A data pattern of the clause differs from its argument. -/
def Mis (S : Store) (vs : List Exp) (c : Clause) : Prop :=
  ∀ (qs : List Param) (pe : List Exp) (r : Exp), c = .mk qs (pe.map .exp) (.mk r []) →
    ∃ q ∈ pe.zip vs, Ck S q.1 ∧ strip q.2 ≠ strip q.1

/-- The data patterns of the clause match the arguments up to annotations. -/
def PM (vs : List Exp) (c : Clause) : Prop :=
  ∀ (qs : List Param) (pe : List Exp) (r : Exp), c = .mk qs (pe.map .exp) (.mk r []) →
    ∀ q ∈ pe.zip vs, (∃ z, q.1 = .var z) ∨ strip q.2 = strip q.1

/-- A result of the clause for the arguments: the checked data, the value of the variable, or a
result of `$g` on it. -/
def VarOut (S : Store) (vs : List Exp) (c : Clause) (w : Exp) : Prop :=
  ∃ (qs : List Param) (pe : List Exp) (r : Exp), c = .mk qs (pe.map .exp) (.mk r []) ∧
    ((Ck S r ∧ w = chk r) ∨ (∃ z, r = .var z ∧ (Exp.var z, w) ∈ pe.zip vs) ∨
      ∃ g z v, r = .call g [.exp (.var z)] ∧ (Exp.var z, v) ∈ pe.zip vs ∧
        Holds Fresh Bi (.reduceExp S (.call g [.exp v]) (some w)))

theorem mem_zip_chk {pe vs : List Exp} {q : Exp × Exp} (h : q ∈ (pe.map chk).zip vs) :
    ∃ p, (p, q.2) ∈ pe.zip vs ∧ q.1 = chk p := by
  rw [List.zip_map_left] at h
  obtain ⟨⟨p, v⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hm, rfl⟩

theorem mem_zip_var_chk {pe vs : List Exp} {z : Id} {v : Exp} (h : (Exp.var z, v) ∈ pe.zip vs) :
    (Exp.var z, v) ∈ (pe.map chk).zip vs := by
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem match_first {vs : List Exp} {w : Exp} (hv : ∀ v ∈ vs, Ck S v ∧ IsVal v) :
    ∀ (cls₁ : List Clause) {c : Clause} {cls₂ : List Clause},
    (∀ c' ∈ cls₁, VarCk S vs.length c' ∧ Mis S vs c') → VarCk S vs.length c → PM vs c →
    VarOut (Fresh := Fresh) (Bi := Bi) S vs c w →
    ∃ fin, Holds Fresh Bi (.reduceExp S (.match_ (vs.map .exp) (cls₁ ++ c :: cls₂)) (some fin)) ∧
      Holds Fresh Bi (.reduceExp S fin (some w))
  | [], c, cls₂, _, hc, hm, ho => by
    obtain ⟨qs, pe, r, rfl, hlen, hqs, hqn, hps, hnd, hq, hr⟩ := hc
    obtain ⟨qs', pe', r', he, ho⟩ := ho
    simp only [Clause.mk.injEq, ExpPrems.mk.injEq, and_true] at he
    obtain ⟨rfl, hpe, rfl⟩ := he
    obtain rfl := map_exp_inj hpe
    have hpair : ∀ q ∈ (pe.map chk).zip vs, (∃ z, q.1 = .var z) ∨ (IsVal q.1 ∧ SameVal q.2 q.1) := by
      intro q hq'
      obtain ⟨p, hpq, h1⟩ := mem_zip_chk hq'
      rcases hps p (List.of_mem_zip hpq).1 with ⟨z, rfl⟩ | hck
      · exact .inl ⟨z, h1⟩
      · rcases hm qs pe r rfl (p, q.2) hpq with ⟨z, rfl⟩ | hs
        · cases hck
        · rw [h1]
          refine .inr ⟨ck_val hck, strip_sameVal (hv _ (List.of_mem_zip hpq).2).2 (ck_val hck) ?_⟩
          rw [ck_strip hck]; exact hs
    have hrun := fun fin (hb : Bd S (pe.map chk) vs r fin) => reduce_trans (clause_ck' (cls := cls₂) hps)
      (match_bind (Fresh := Fresh) (Bi := Bi) vs.length vs (pe.map chk) qs r fin _ rfl (by simp [hlen])
        hv hpair hqs hqn (by rw [pv_chk]; exact hnd) (fun z => by rw [pv_chk]; exact hq z) hb)
    rcases ho with ⟨hck, rfl⟩ | ⟨z, rfl, hz⟩ | ⟨g, z, v, rfl, hz, hg⟩
    · exact ⟨r, by simpa using hrun r (.inl ⟨.inl hck, rfl⟩), ck_reduce hck⟩
    · exact ⟨w, by simpa using hrun w (.inr ⟨z, w, mem_zip_var_chk hz, .inl ⟨rfl, rfl⟩⟩), .reduceExp_refl⟩
    · exact ⟨_, by simpa using hrun _ (.inr ⟨z, v, mem_zip_var_chk hz, .inr ⟨g, rfl, rfl⟩⟩), hg⟩
  | c' :: cls₁, c, cls₂, h₁, hc, hm, ho => by
    obtain ⟨⟨qs, pe, r, rfl, hlen, -, -, hps, -⟩, hmis⟩ := h₁ c' (List.mem_cons_self ..)
    obtain ⟨⟨p, v⟩, hpq, hck, hne⟩ := hmis qs pe r rfl
    obtain ⟨fin, h, h'⟩ := match_first hv cls₁ (cls₂ := cls₂) (fun c'' hc'' => h₁ c'' (List.mem_cons_of_mem _ hc''))
      hc hm ho
    refine ⟨fin, reduce_trans (clause_ck' hps) (.reduceExp_step ?_ h), h'⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpq
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    have hi₁ : i < pe.length := by simp at hi; omega
    have hi₂ : i < vs.length := by simp at hi; omega
    obtain ⟨rfl, rfl⟩ := he
    refine match_fail_any (by simp [hlen]) hi₂ (by simpa using hi₁) (hv _ (List.getElem_mem _)).2
      (by simpa using ck_val hck) (fun hs => hne ?_)
    have := sameVal_strip hs
    simpa [ck_strip hck] using this

/-- **Completeness (step 9c).** If every earlier clause differs from the arguments in a data
pattern and the clause `c` matches them, the call evaluates to each result of `c`. -/
theorem varEval_complete {x : Id} {qs : List Param} {t : Typ} {cls₁ cls₂ : List Clause} {c : Clause}
    {vs : List Exp} {w : Exp} (hl : lookupFun S x = some ⟨qs, t, cls₁ ++ c :: cls₂⟩)
    (hv : ∀ v ∈ vs, Ck S v ∧ IsVal v) (h₁ : ∀ c' ∈ cls₁, VarCk S vs.length c' ∧ Mis S vs c')
    (hc : VarCk S vs.length c) (hm : PM vs c) (ho : VarOut (Fresh := Fresh) (Bi := Bi) S vs c w)
    (hw : IsVal w) : CallEval Fresh Bi S x (vs.map .exp) w := by
  obtain ⟨fin, h, h'⟩ := match_first hv cls₁ h₁ hc hm ho
  exact ⟨reduce_trans (reduce_one (.stepExp_CALL_apply hl)) (reduce_trans h h'), hw⟩

end

end

end DefVar
