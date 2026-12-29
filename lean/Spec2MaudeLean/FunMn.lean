import Spec2MaudeLean.FunSu

/-!
# The minimum (step H7 of `PLAN.md`)

    f(i, j) = i   -- if i <= j        ceq g(I, J) = I if I <= J = true .
    f(i, j) = j   -- otherwise        eq  g(I, J) = J [owise] .

`bind2`: a clause with two variables as patterns is entered by matching (`EXP`), whether or not its premises hold.
`mn_correct`: the definition has the same results in Maude. `mnC`: the test; `checked_mn`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

def leE (a b : Exp) : Exp := .cmp (.num .le) a b
def mnA (i j : Id) : Clause := .mk [.exp i natT, .exp j natT] ([Exp.var i, .var j].map .exp) (.mk (.var i) [.if_ (leE (.var i) (.var j))])
def mnB (i j : Id) : Clause := .mk [.exp i natT, .exp j natT] ([Exp.var i, .var j].map .exp) (.mk (.var j) [.else_])

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-- One variable gets the value `v`. -/
def bnd (x : Id) (v : Exp) : Formal.Subst := { exp := [(x, v)] }

theorem bnd_hit {x : Id} {v : Exp} : SubstR Fresh (.exp (bnd x v) (.var x) v) := .exp_VAR_subst (by simp [bnd]) .single
theorem bnd_miss {x y : Id} {v : Exp} (h : y ≠ x) : SubstR Fresh (.exp (bnd x v) (.var y) (.var y)) := .exp_VAR (by simp [bnd, h])

theorem epr_if {s : Formal.Subst} {e e' c c' : Exp} (h : SubstR Fresh (.exp s e e')) (h' : SubstR Fresh (.exp s c c')) : SubstR Fresh (.expprems s (.mk e [.if_ c]) (.mk e' [.if_ c'])) :=
  .expprems (prs' := [.if_ c]) (s' := {} ++ {}) (.refreshPrems_cons .refreshPrem_IF rfl (fun _ h => by simp at h) .refreshPrems_nil)
    (by rw [show (({} : Formal.Subst) ++ ({} : Formal.Subst)) = {} from rfl, subst_app_nil']; exact h) rfl (all2_one (.prem_IF h'))
theorem epr_else {s : Formal.Subst} {e e' : Exp} (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.expprems s (.mk e [.else_]) (.mk e' [.else_])) :=
  .expprems (prs' := [.else_]) (s' := {} ++ {}) (.refreshPrems_cons .refreshPrem_ELSE rfl (fun _ h => by simp at h) .refreshPrems_nil)
    (by rw [show (({} : Formal.Subst) ++ ({} : Formal.Subst)) = {} from rfl, subst_app_nil']; exact h) rfl (all2_one .prem_ELSE)

/-- What is left when the clause does not apply. -/
def back2 (v₁ v₂ : Exp) (rest : List Clause) : Exp := .match_ [.exp v₂] [.mk [] [.exp v₂] (.mk (.match_ [.exp v₁, .exp v₂] rest) [])]

/-- **Entering a clause with two variables.** -/
theorem bind2 {x₁ x₂ : Id} {t₁ t₂ : Typ} {v₁ v₂ w : Exp} {epr epr₁ epr₂ : ExpPrems} {rest : List Clause} (hne : x₁ ≠ x₂) (ht : TyOk S t₂) (hc : Cl Fresh v₂) (hv : SubstR Fresh (.exp (bnd x₁ v₁) v₂ v₂))
    (h₁ : SubstR Fresh (.expprems (bnd x₁ v₁) epr epr₁)) (h₂ : SubstR Fresh (.expprems (bnd x₂ v₂) epr₁ epr₂))
    (h : HasR Fresh Bi S w (.match_ [] [.mk [] [] epr₂, .mk [] [] (.mk (back2 v₁ v₂ rest) [])])) :
    HasR Fresh Bi S w (.match_ [.exp v₁, .exp v₂] (.mk [.exp x₁ t₁, .exp x₂ t₂] [.exp (.var x₁), .exp (.var x₂)] epr :: rest)) := by
  have s1 : Holds Fresh Bi (.stepArgmatch S [.exp x₁ t₁, .exp x₂ t₂] [(.exp v₁, .exp (.var x₁)), (.exp v₂, .exp (.var x₂))] (bnd x₁ v₁) [.exp x₂ t₂] (some [(.exp v₂, .exp (.var x₂))])) := by
    have := Holds.stepArgmatch_ctx (S := S) (Fresh := Fresh) (Bi := Bi) (qs₁ := []) (qs₂ := [.exp x₂ t₂]) (qs₂' := [.exp x₂ t₂]) (ams₁ := []) (ams₂ := [(.exp v₂, .exp (.var x₂))]) (ams₂' := [(.exp v₂, .exp (.var x₂))])
      (.stepArgmatch_EXP (x := x₁) (t := t₁) (e := v₁)) (fun _ h => by simp at h) rfl (all2_one (.param_EXP (tyOk_subst ht rfl))) rfl (all2_one (.arg_EXP hv)) (all2_one (.arg_EXP (bnd_miss hne.symm)))
    simpa [bnd] using this
  refine .step (Holds.stepExp_MATCH_match (as := [.exp v₁, .exp v₂]) (as' := [.exp (.var x₁), .exp (.var x₂)]) rfl s1 h₁) ?_
  exact .step (Holds.stepExp_MATCH_match (as := [.exp v₂]) (as' := [.exp (.var x₂)]) rfl (.stepArgmatch_EXP (x := x₂) (t := t₂) (e := v₂)) h₂) h

/-- The premise `otherwise` holds. -/
theorem run_else {e e' e'' w : Exp} {cls : List Clause} (h₁ : SubstR Fresh (.exp {} e e')) (h₂ : SubstR Fresh (.exp {} e' e'')) (h : HasR Fresh Bi S w e'') :
    HasR Fresh Bi S w (.match_ [] (.mk [] [] (.mk e [.else_]) :: cls)) := by
  refine .step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) .stepPrems_ELSE .refreshPrems_nil rfl (fun _ h => by simp at h) h₁)) ?_
  refine .step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) .stepPrems_IF_true .refreshPrems_nil rfl (fun _ h => by simp at h) h₂)) ?_
  exact .step .stepExp_MATCH_true h

/-- A condition that becomes a truth value in one step. -/
theorem run_if {c e e' e'' w : Exp} {b : Bool} {cls : List Clause} (hc : Holds Fresh Bi (.stepExp S c (some (.bool b)))) (h₁ : SubstR Fresh (.exp {} e e')) (h₂ : SubstR Fresh (.exp {} e' e''))
    (h : if b then HasR Fresh Bi S w e'' else HasR Fresh Bi S w (.match_ [] cls)) : HasR Fresh Bi S w (.match_ [] (.mk [] [] (.mk e [.if_ c]) :: cls)) := by
  refine .step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) (.stepPrems_IF_ctx hc) .refreshPrems_nil rfl (fun _ h => by simp at h) h₁)) ?_
  cases b with
  | true =>
    refine .step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) .stepPrems_IF_true .refreshPrems_nil rfl (fun _ h => by simp at h) h₂)) ?_
    exact .step .stepExp_MATCH_true h
  | false => exact .step .stepExp_MATCH_false h

theorem hasR_nE (k : ℕ) : HasR Fresh Bi S (nE k) (nE k) := ⟨_, .val (.num _), rfl⟩

/-- The second clause applies. -/
theorem mnB_run {i j : Id} (hne : i ≠ j) (a b : ℕ) (rest : List Clause) : HasR Fresh Bi S (nE b) (.match_ [.exp (nE a), .exp (nE b)] (mnB i j :: rest)) :=
  bind2 hne (.op _) .exp_num .exp_num (epr_else (bnd_miss hne.symm)) (epr_else bnd_hit) (run_else .exp_num .exp_num (hasR_nE b))

theorem mnB_sub (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {i j : Id} (hne : i ≠ j) : ∃ i' j', i' ≠ j' ∧ SubstR Fresh (.clause {} (mnB i j) (mnB i' j')) := by
  obtain ⟨i', hi, -⟩ := hF []
  obtain ⟨j', hj, hn⟩ := hF [i']
  simp at hn
  refine ⟨i', j', Ne.symm hn, ?_⟩
  let s : Formal.Subst := (bnd i (.var i')) ++ ((bnd j (.var j')) ++ {})
  have hsx : s.exp = [(i, .var i'), (j, .var j')] := rfl
  have hn2 : (s.exp.map Prod.fst).Nodup := by simpa [hsx] using hne
  have h1 : SubstR Fresh (.exp s (.var i) (.var i')) := .exp_VAR_subst (by simp [hsx]) (.nodup hn2 (by simp [hsx]))
  have h2 : SubstR Fresh (.exp s (.var j) (.var j')) := .exp_VAR_subst (by simp [hsx]) (.nodup hn2 (by simp [hsx]))
  have ht : ∀ {s : Formal.Subst} {x}, s.typ = [] → SubstR Fresh (.param s (.exp x natT) (.exp x natT)) := fun h => .param_EXP (tyOk_subst (S := {}) (.op _) h)
  have two : ∀ {α β : Type} {R : α → β → Prop} {a₁ a₂ : α} {b₁ b₂ : β}, R a₁ b₁ → R a₂ b₂ → All2 R [a₁, a₂] [b₁, b₂] := fun h h' i a b => by
    match i, a with
    | 0, _ => exact h
    | 1, _ => exact h'
  refine .clause (qs' := [.exp i' natT, .exp j' natT]) (s' := s) ?_ (fun q _ => ⟨by simp, by simp⟩) rfl (two (ht rfl) (ht rfl)) rfl (two (.arg_EXP h1) (.arg_EXP h2)) (epr_else h2)
  exact .refreshParams_cons (qs := [.exp j natT]) ⟨i', ⟨hi, rfl⟩, rfl⟩ (by simpa [Param.name] using Ne.symm hn) rfl (all2_one (ht rfl))
    (.refreshParams_cons (qs := []) ⟨j', ⟨hj, rfl⟩, rfl⟩ (by simp) rfl (fun _ h => by simp at h) .refreshParams_nil)

/-- **The call evaluates to the minimum.** -/
theorem mn_complete (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {f i j i' j' : Id} {ps : List Param} {t : Typ} (hx : lookupFun S f = some ⟨ps, t, [mnA i j, mnB i' j']⟩) (h1 : i ≠ j) (h2 : i' ≠ j') (a b : ℕ) :
    HasR Fresh Bi S (nE (min a b)) (.call f ([nE a, nE b].map .exp)) := by
  refine .step (.stepExp_CALL_apply hx fun e he => by simp at he; rcases he with rfl | rfl <;> exact .num _) ?_
  refine bind2 h1 (.op _) .exp_num .exp_num (epr_if bnd_hit (.exp_CMP bnd_hit (bnd_miss h1.symm))) (epr_if .exp_num (.exp_CMP .exp_num bnd_hit)) ?_
  refine run_if (b := decide (a ≤ b)) (.stepExp_CMP_NUM (by simp [numcmp])) .exp_num .exp_num ?_
  by_cases h : a ≤ b
  · simp only [h, decide_true, if_true, min_eq_left h]; exact hasR_nE a
  · simp only [h, decide_false, Bool.false_eq_true, if_false, min_eq_right (Nat.le_of_not_le h)]
    refine .step .stepExp_MATCH_true ?_
    have hB : RnB Fresh Bi S (nE b) (fun e => ∃ i j, i ≠ j ∧ e = .match_ [.exp (nE a), .exp (nE b)] [mnB i j]) := by
      refine ⟨?_, fun e ⟨i, j, hij, he⟩ => he ▸ mnB_run hij a b []⟩
      rintro _ ⟨i, j, hij, rfl⟩
      obtain ⟨i₁, j₁, h3, h4⟩ := mnB_sub hF hij
      exact ⟨.match_ [.exp (nE a), .exp (nE b)] [mnB i₁ j₁], .exp_MATCH rfl (fun i a b => by match i, a with
        | 0, _ => exact .arg_EXP .exp_num
        | 1, _ => exact .arg_EXP .exp_num) rfl (all2_one h4), i₁, j₁, h3, rfl⟩
    have hv : IsVal (nE b) := .num _
    exact match_elim hB 1 [nE b] [nE b] [] _ rfl rfl (fun i a b => by simp at a; subst a; exact strip_sameVal hv hv rfl) (by simpa using hv) (by simpa using hv) ⟨i', j', h2, rfl⟩

/-- **The only result is the minimum.** -/
theorem mn_sound {i j i' j' : Id} (h1 : i ≠ j) (h2 : i' ≠ j') (a b : ℕ) (hD : Den Fresh Bi S L ρ (.match_ ([nE a, nE b].map .exp) [mnA i j, mnB i' j']) w) : w = nE (min a b) := by
  letI F : Flag := ⟨True⟩
  have hp : ∀ {i j : Id} {η : Id → Exp}, MtW [nE a, nE b] η [.var i, .var j] → η i = nE a ∧ η j = nE b := fun h => by simpa [MtW, ish] using h
  refine cs_sound (F := F) (ws := [nE a, nE b]) (Q := fun w => w = nE (min a b)) trivial (by simp [nE, isData]) (as := [nE a, nE b])
    ⟨by simp [nE, core, wn, pvs], by simp [nE, ish]⟩ ?_ hD
  refine .cons ⟨by simp [isExpParam], by simpa [nm, Param.name] using h1, rfl, by simp [pt, wn], by simpa [pvs] using h1, by simp [pvs, nm, Param.name], by simp [nom], by simp [IfE, leE, nom], .inl (by simp)⟩
    (fun η _ hM L ρ hr hP w hD => ?_) fun hS => ?_
  · obtain ⟨e1, e2⟩ := hp hM
    have h3 := hP _ (.head _)
    rw [hr i (by simp [nm, Param.name]) _ (den_var hD), e1]
    cases h3 with
    | other h => simp [leE, known] at h
    | cmpNum g1 g2 g3 =>
      have k1 := (hr i (by simp [nm, Param.name]) _ (den_var g1)).trans e1
      have k2 := (hr j (by simp [nm, Param.name]) _ (den_var g2)).trans e2
      cases k1; cases k2
      simp [numcmp] at g3; rw [min_eq_left g3]
  refine .cons ⟨by simp [isExpParam], by simpa [nm, Param.name] using h2, rfl, by simp [pt, wn], by simpa [pvs] using h2, by simp [pvs, nm, Param.name], by simp [nom], by simp [IfE], .inl (by simp)⟩
    (fun η _ hM L ρ hr _ w hD => ?_) fun _ => .nil
  obtain ⟨e1, e2⟩ := hp hM
  rw [hr j' (by simp [nm, Param.name]) _ (den_var hD), e2]
  have hab : ¬ a ≤ b := by
    rcases hS with hS | ⟨η', _, hM', L, ρ, hr', c, hc, hD'⟩
    · exact (hS (fun x => if x = i then nE a else nE b) (fun x => by dsimp only; split <;> rfl) (by simp [MtW, ish, Ne.symm h1])).elim
    · obtain ⟨e1, e2⟩ := hp hM'
      simp only [List.mem_singleton, Prem.if_.injEq] at hc; subst hc
      cases hD' with
      | other h => simp [leE, known] at h
      | cmpNum g1 g2 g3 =>
        have k1 := (hr' i (by simp [nm, Param.name]) _ (den_var g1)).trans e1
        have k2 := (hr' j (by simp [nm, Param.name]) _ (den_var g2)).trans e2
        cases k1; cases k2
        simpa [numcmp] using g3
  rw [min_eq_right (Nat.le_of_not_le hab)]

end

/-! ## Maude -/

def leCond (X Y : Name) : Cond := .eq (.app "_<=_" [.var X "Nat", .var Y "Nat"]) trueT

structure MnM (M : Module) (g : Name) : Prop where
  fr : FreeOp M g fun _ => True
  e1 : ∃ q ∈ M.eqs, ∃ X Y, X ≠ Y ∧ ¬ IsOwise q ∧ q.lhs = .app g [.var X "Nat", .var Y "Nat"] ∧ q.rhs = .var X "Nat" ∧ q.cond = [leCond X Y]
  e2 : ∃ q ∈ M.eqs, ∃ X Y, X ≠ Y ∧ IsOwise q ∧ q.lhs = .app g [.var X "Nat", .var Y "Nat"] ∧ q.rhs = .var Y "Nat" ∧ q.cond = []
  un : ∀ q ∈ M.eqs, topOp q.lhs = some g → ¬ IsOwise q → ∃ X Y, q.lhs = .app g [.var X "Nat", .var Y "Nat"] ∧ q.cond = [leCond X Y]

section
variable {M : Module} {E : Engine} {R : Rep} {F : Name → Prop} {g : Name}

theorem cond_le (hN : Na M E R F) {X Y : Name} {σ σ' : Maude.Subst} {a b : ℕ} (hx : EqStar M E (Term.subst σ (.var X "Nat")) (natLit a)) (hy : EqStar M E (Term.subst σ (.var Y "Nat")) (natLit b)) :
    CondE M E σ [leCond X Y] σ' ↔ σ' = σ ∧ a ≤ b := by
  have h1 : EqStar M E (Term.subst σ (.app "_<=_" [.var X "Nat", .var Y "Nat"])) (boolC (decide (a ≤ b))) := by
    simp only [Term.subst, Term.substs]
    refine (star2 hx hy).trans' ?_
    have := star_bi (M := M) (hN.hk.nat_le a b)
    simpa [boolC] using this
  rw [leCond, hN.cond_iff h1 (hN.boolCan _) (r := trueT) (b := trueT) (.ax .refl) (hN.boolCan true), hN.boolI]
  simp

theorem mn_star (hN : Na M E R F) (h : MnM M g) (a b : ℕ) : EqStar M E (.app g [natLit a, natLit b]) (natLit (min a b)) := by
  have hkN := hN.nk (s := "Nat") (by simp)
  have hX : ∀ {X Y : Name} {t u : Term}, Term.subst [((X, "Nat"), t), ((Y, "Nat"), u)] (.var X "Nat") = t := by intros; simp [Term.subst, Subst.lookup]
  have hY : ∀ {X Y : Name} {t u : Term}, X ≠ Y → Term.subst [((X, "Nat"), t), ((Y, "Nat"), u)] (.var Y "Nat") = u := by intro X Y t u h; simp [Term.subst, Subst.lookup, Ne.symm h]
  have hok : ∀ {X Y : Name}, SubstOk M [((X, "Nat"), natLit a), ((Y, "Nat"), natLit b)] := fun {X Y} => substOk_cons (hN.natS a) hkN (by decide) (substOk_cons (hN.natS b) hkN (by decide) substOk_nil)
  by_cases hab : a ≤ b
  · obtain ⟨q, hq, X, Y, hne, ho, e1, e2, e3⟩ := h.e1
    have := EqTop.ordinary (E := E) (t := .app g [natLit a, natLit b]) (σ := [((X, "Nat"), natLit a), ((Y, "Nat"), natLit b)]) (σ' := [((X, "Nat"), natLit a), ((Y, "Nat"), natLit b)]) hq ho
      ⟨⟨hok, fun x => by rw [e1]; simp [Term.vars, Term.varsL]⟩, by
        rw [e1]; have h1 := hX (X := X) (Y := Y) (t := natLit a) (u := natLit b); have h2 := hY (t := natLit a) (u := natLit b) hne
        simp only [Term.subst, Term.substs] at h1 h2 ⊢; rw [h1, h2]; exact .refl⟩
      (by rw [e3]; exact (cond_le hN (by rw [hX]; exact .ax .refl) (by rw [hY hne]; exact .ax .refl)).mpr ⟨rfl, hab⟩)
    rw [e2, hX] at this
    rw [min_eq_left hab]; exact .step (.top this) (.ax .refl)
  · obtain ⟨q, hq, X, Y, hne, ho, e1, e2, e3⟩ := h.e2
    obtain ⟨u, hu, hau⟩ := hN.hE.red_complete (.ax .refl) (hN.natC a)
    obtain ⟨w, hw, hbw⟩ := hN.hE.red_complete (.ax .refl) (hN.natC b)
    have := EqTop.owise (E := E) (as := [natLit a, natLit b]) (as' := [u, w]) (σ := [((X, "Nat"), natLit a), ((Y, "Nat"), natLit b)]) (σ' := [((X, "Nat"), natLit a), ((Y, "Nat"), natLit b)]) hq ho (f := g) (by rw [e1]; rfl) rfl
      (fun i a a' h1 h2 => by
        match i, h1, h2 with
        | 0, h1, h2 => simp at h1 h2; subst h1 h2; exact hu
        | 1, h1, h2 => simp at h1 h2; subst h1 h2; exact hw
        | i + 2, h1, h2 => simp at h1) ?_
      ⟨⟨hok, fun x => by rw [e1]; simp [Term.vars, Term.varsL]⟩, by
        rw [e1]; have h1 := hX (X := X) (Y := Y) (t := natLit a) (u := natLit b); have h2 := hY (t := natLit a) (u := natLit b) hne
        simp only [Term.subst, Term.substs] at h1 h2 ⊢; rw [h1, h2]; exact axEq_two hau hbw⟩ (by rw [e3]; exact .nil)
    · rw [e2, hY hne] at this
      rw [min_eq_right (Nat.le_of_not_le hab)]; exact .step (.top this) (.ax .refl)
    · rintro ⟨q', hq', ho', ht', σ, σ', hmt, hcd⟩
      obtain ⟨X', Y', hl', hc'⟩ := h.un q' hq' ht' ho'
      have hx := hmt.2
      rw [hl'] at hx; simp only [Term.subst, Term.substs] at hx
      obtain ⟨bs, hb, hf⟩ := (h.fr.axEq hx).1 _ rfl trivial
      cases hb
      cases hf with | cons x1 hf => cases hf with | cons x2 _ =>
      rw [hc'] at hcd
      exact hab ((cond_le hN (a := a) (b := b) (.ax (x1.trans hau.symm)) (.ax (x2.trans hbw.symm))).mp hcd).2

end

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}

/-- A definition on two numbers with a number as result. -/
theorem nat2_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) {x p₀ p₁ : Id} {cls : List Clause} {f : Name × Name} {G : ℕ → ℕ → ℕ}
    (hx : lookupFun S x = some ⟨[.exp p₀ natT, .exp p₁ natT], natT, cls⟩) (hne : cls ≠ []) (hin : natT ∈ c.inputTypes)
    (hS : ∀ a b L ρ w, Den fr bi S L ρ (.match_ ([nE a, nE b].map .exp) cls) w → w = nE (G a b)) (hC : ∀ a b, HasR fr bi S (nE (G a b)) (.call x ([nE a, nE b].map .exp)))
    (hM : ∀ a b, EqStar M E (.app f.1 [natLit a, natLit b]) (natLit (G a b))) : DefSame S M E fr bi c x f := by
  refine ⟨_, hx, by simp [isExpParam], fun y' t ht => by simp at ht; rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hin, fun vs ts hl henc v => ?_⟩
  obtain ⟨-, hlt, hall⟩ := henc
  match vs, ts, hl, hlt with
  | [v₁, v₂], [t₁, t₂], _, _ =>
    have h1 : Enc R .own natT v₁ t₁ := hv.hc ▸ hall 0 (by simp [paramTypes]) (by simp) (by simp)
    have h2 : Enc R .own natT v₂ t₂ := hv.hc ▸ hall 1 (by simp [paramTypes]) (by simp) (by simp)
    cases h1 with | nat a => cases h2 with | nat b =>
    have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl (hM a b) (Enc.nat (R := R) (G a b))
    have hcall : callTerm f [natLit a, natLit b] = .app f.1 [natLit a, natLit b] := rfl
    rw [hcall]
    constructor
    · rintro - ⟨v', ⟨hr, hv'⟩, hs⟩
      have hD : Den fr bi S [] (fun _ _ => False) (.call x ([nE a, nE b].map .exp)) (strip v') := den_reduce hr _ _ rfl (.data (isVal_data hv'))
      obtain ⟨L', ρ', hD'⟩ := den_call hx hne (by simp [nE, isAt]) hD
      exact hres.mpr (strip_sameVal (.num _) (sameVal_isVal hs hv') (by rw [sameVal_strip hs, hS a b _ _ _ hD']; rfl))
    · intro _ hmr
      obtain ⟨r, hr, hsr⟩ := hC a b
      have hs := hres.mp hmr
      have hvl : IsVal v := by obtain ⟨_, _, _, _, _, he, _⟩ := hmr; rw [hv.hc] at he; exact enc_val he
      exact ⟨r, ⟨hr.2, hr.1⟩, strip_sameVal hvl hr.1 (by rw [← sameVal_strip hs, hsr]; rfl)⟩

end

/-! ## The test -/

structure MnD where
  p₀ : Id
  p₁ : Id
  i : Id
  j : Id
  i' : Id
  j' : Id

def mnIL (S : Store) (x : Id) : Option MnD :=
  match lookupFun S x with
  | some ⟨[.exp p₀ (.op (.num .nat)), .exp p₁ (.op (.num .nat))], .op (.num .nat), [
      .mk [.exp i (.op (.num .nat)), .exp j (.op (.num .nat))] [.exp (.var i₁), .exp (.var j₁)] (.mk (.var i₂) [.if_ (.cmp (.num .le) (.var i₃) (.var j₃))]),
      .mk [.exp k (.op (.num .nat)), .exp l (.op (.num .nat))] [.exp (.var k₁), .exp (.var l₁)] (.mk (.var l₂) [.else_])]⟩ =>
    if (i₁ == i && i₂ == i && i₃ == i && j₁ == j && j₃ == j && k₁ == k && l₁ == l && l₂ == l) && (i != j && k != l) then some ⟨p₀, p₁, i, j, k, l⟩ else none
  | _ => none

theorem mnIL_sound {S : Store} {x : Id} {d : MnD} (h : mnIL S x = some d) : lookupFun S x = some ⟨[.exp d.p₀ natT, .exp d.p₁ natT], natT, [mnA d.i d.j, mnB d.i' d.j']⟩ ∧ d.i ≠ d.j ∧ d.i' ≠ d.j' := by
  unfold mnIL at h; split at h
  · rename_i h1
    split_ifs at h with h2
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, a, b⟩ := h2
    exact ⟨h1, a, b⟩
  · cases h

/-- `g(X, Y)` with distinct variables of sort `Nat`. -/
def var2 (g : Name) : Term → Option (Name × Name)
  | .app g' [.var X s, .var Y s'] => if g' == g && s == "Nat" && s' == "Nat" && X != Y then some (X, Y) else none
  | _ => none
theorem var2_eq {g X Y : Name} {t : Term} (h : var2 g t = some (X, Y)) : t = .app g [.var X "Nat", .var Y "Nat"] ∧ X ≠ Y := by
  unfold var2 at h; split at h
  · split_ifs at h with h1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h2⟩ := h1
    cases h; exact ⟨rfl, h2⟩
  · cases h
def isLeCond (X Y : Name) : List Cond → Bool
  | [.eq l r] => tEq l (.app "_<=_" [.var X "Nat", .var Y "Nat"]) && tEq r trueT
  | _ => false
theorem isLeCond_eq {X Y : Name} {cs : List Cond} (h : isLeCond X Y cs = true) : cs = [leCond X Y] := by
  unfold isLeCond at h; split at h
  · rw [Bool.and_eq_true] at h; rw [(tEq_iff _ _).mp h.1, (tEq_iff _ _).mp h.2]; rfl
  · cases h

def mnE1 (g : Name) (q : Stmt) : Bool := match var2 g q.lhs with
  | some (X, Y) => tEq q.rhs (.var X "Nat") && isLeCond X Y q.cond && !q.attrs.any Check.isOwiseB
  | none => false
def mnE2 (g : Name) (q : Stmt) : Bool := match var2 g q.lhs with
  | some (_, Y) => tEq q.rhs (.var Y "Nat") && q.cond.isEmpty && q.attrs.any Check.isOwiseB
  | none => false

def mnTests (v : Ev) (inputs : List Typ) (g : Name) : List (String × Bool) :=
  [("params", inputs.any (tyB · natT)), ("op", freeOpB v.M g fun _ => false), ("eqs", v.M.eqs.any (mnE1 g) && v.M.eqs.any (mnE2 g)),
   ("no other", v.M.eqs.all fun q => decide (topOp q.lhs ≠ some g) || q.attrs.any Check.isOwiseB || mnE1 g q)]
def mnC (v : Ev) (inputs : List Typ) (x : Id) (g : Name) : Option MnD := (mnIL v.S x).bind fun d => if (mnTests v inputs g).all (·.2) then some d else none

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_mn {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : MnD} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : mnC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) : DefSame (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, -, -⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  simp only [mnTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h3
  obtain ⟨a, b, ⟨e1, e2⟩, u⟩ := h3
  obtain ⟨τ', h4, h5⟩ := List.any_eq_true.mp a
  obtain ⟨hx, n1, n2⟩ := mnIL_sound h1
  have k1 : ∀ {q : Stmt}, mnE1 f.1 q = true → ∃ X Y, X ≠ Y ∧ ¬ IsOwise q ∧ q.lhs = .app f.1 [.var X "Nat", .var Y "Nat"] ∧ q.rhs = .var X "Nat" ∧ q.cond = [leCond X Y] := by
    intro q h; unfold mnE1 at h; split at h
    · rename_i X Y hl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨X, Y, (var2_eq hl).2, not_owise h.2, (var2_eq hl).1, (tEq_iff _ _).mp h.1.1, isLeCond_eq h.1.2⟩
    · cases h
  have hM : MnM M f.1 := by
    refine ⟨freeOpB_sound b (fun _ _ _ _ => trivial) (fun _ _ h => by cases h), ?_, ?_, fun q hq ht ho => ?_⟩
    · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp e1; exact ⟨q, hq, k1 h⟩
    · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp e2
      unfold mnE2 at h; split at h
      · rename_i X Y hl
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        exact ⟨q, hq, X, Y, (var2_eq hl).2, is_owise h.2, (var2_eq hl).1, (tEq_iff _ _).mp h.1.1, h.1.2⟩
      · cases h
    · have := List.all_eq_true.mp u q hq
      simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.or_eq_true] at this
      rcases this with h | h
      · exact (ho (is_owise h)).elim
      · obtain ⟨X, Y, -, -, h1, -, h2⟩ := k1 h; exact ⟨X, Y, h1, h2⟩
  exact nat2_correct henv (G := min) hx (by simp) (by rw [← tyB_eq h5]; exact h4) (fun a b _ _ _ h => mn_sound n1 n2 a b h) (fun a b => mn_complete hF hx n1 n2 a b) fun a b => mn_star henv.bd.sk.hN hM a b

end RuleTr
