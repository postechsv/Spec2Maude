import Spec2MaudeLean.FunCo

/-!
# Two clauses with conditions on numbers (step H7 of `PLAN.md`)

    f(i, j) = e   -- if c        ceq g(X, Y) = P if C = true .
    f(i, j) = e'  -- if c'       ceq g(X, Y) = P' if C' = true .

The IL tries the clauses from top to bottom and is stuck when `c` has no value; Maude takes any equation whose condition
holds. Both give the same if `c` and `c'` are never true together (`dj`) and `c'` has no value when `c` has none (`hz`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## The IL side -/

/-- `i` has the value `a₀` and `j` the value `a₁`. -/
def V2 (i j : Id) (a₀ a₁ : Exp) (y : Id) (a : Exp) : Prop := (y = i ∧ a = a₀) ∨ (y = j ∧ a = a₁)

def cl2 (τ₀ τ₁ : Typ) (i j : Id) (b c : Exp) : Clause := .mk [.exp i τ₀, .exp j τ₁] ([Exp.var i, .var j].map .exp) (.mk b [.if_ c])

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-- Calculations: the expressions of these conditions and results. -/
def cal : Exp → Bool
  | .num _ | .var _ | .bool _ => true
  | .cvt e _ _ | .acc e (.proj .root _) => cal e
  | .bin _ a b | .cmp _ a b => cal a && cal b
  | .un (.num _) e => cal e
  | _ => false

theorem cal_flat : ∀ {e : Exp}, cal e = true → flat e = true := by
  intro e
  fun_induction cal e with
  | case1 | case2 | case3 => intro _; rfl
  | case4 _ _ _ ih => simpa [flat] using ih
  | case5 _ _ ih => intro h; simp [flat, flatP, ih h]
  | case6 _ _ _ ih₁ ih₂ | case7 _ _ _ ih₁ ih₂ => intro h; rw [Bool.and_eq_true] at h; simp [flat, ih₁ h.1, ih₂ h.2]
  | case8 _ _ ih => simpa [flat] using ih
  | case9 => intro h; cases h

theorem ins_cal (h : Ins L₀ L V e e') (hf : cal e = true) (L' : List Id) : Ins L₀ L' V e e' := by
  induction h with
  | var h => exact .var h
  | num => exact .num
  | bool => exact .bool
  | cvt _ ih => exact .cvt (ih (by simpa [cal] using hf))
  | un _ ih => exact .un (ih (by simpa [cal] using hf))
  | proj _ ih => exact .proj (ih (by simpa [cal] using hf))
  | cmp _ _ ih₁ ih₂ => simp only [cal, Bool.and_eq_true] at hf; exact .cmp (ih₁ hf.1) (ih₂ hf.2)
  | bin _ _ ih₁ ih₂ => simp only [cal, Bool.and_eq_true] at hf; exact .bin (ih₁ hf.1) (ih₂ hf.2)
  | _ => simp [cal] at hf

/-- Variables and numbers have the same size. -/
theorem ins_sz (h : Ins L₀ L V e e') (hf : cal e = true) (hV : ∀ y a, V y a → szE K a = 1) : szE K e' = szE K e := by
  induction h with
  | var h => rw [hV _ _ h]; simp [szE]
  | num => rfl
  | bool => rfl
  | cvt _ ih => simp only [szE]; rw [ih (by simpa [cal] using hf)]
  | un _ ih => simp only [szE]; rw [ih (by simpa [cal] using hf)]
  | proj _ ih => simp only [szE]; rw [ih (by simpa [cal] using hf)]
  | cmp _ _ ih₁ ih₂ => simp only [cal, Bool.and_eq_true] at hf; simp only [szE]; rw [ih₁ hf.1, ih₂ hf.2]
  | bin _ _ ih₁ ih₂ => simp only [cal, Bool.and_eq_true] at hf; simp only [szE]; rw [ih₁ hf.1, ih₂ hf.2]
  | _ => simp [cal] at hf

/-- One more substitution for the variables of a clause. -/
theorem ins_sub (h : Ins L [] V e e') (hf : cal e = true) {s : Formal.Subst} (hs : SubstR Fresh (.exp s e' e'')) (h1 : s.typ = []) (h2 : s.fun_ = [])
    (h3 : ∀ x a, (x, a) ∈ s.exp → core a = true) (hV : ∀ y a a', V y a → SubstR Fresh (.exp s a a') → V' y a') : Ins L [] V' e e'' :=
  ins_cal (ins_step (L' := []) (ins_cal h hf (s.exp.map Prod.fst)) hs ⟨h1, h2, h3, fun x a h => List.mem_map_of_mem (f := Prod.fst) h, by simp⟩ hV) hf []

theorem num_sub {s : Formal.Subst} {n : Num} (h : SubstR Fresh (.exp s (.num n) e)) : e = .num n := by cases h; rfl

theorem bnd_core {x : Id} {n : Num} : ∀ y a, (y, a) ∈ (bnd x (.num n)).exp → core a = true := by
  intro y a h; simp [bnd] at h; obtain ⟨-, rfl⟩ := h; rfl

/-- The condition of a clause is computed. -/
theorem if_red {B : Exp → Prop} (hB : ∀ e, B e → ∃ e', SubstR Fresh (.exp {} e e') ∧ B e') {c r : Exp} {cls : List Clause} (h : Holds Fresh Bi (.reduceExp S c (some r))) :
    ∀ e, B e → ∃ e', B e' ∧ Holds Fresh Bi (.reduceExp S (.match_ [] (.mk [] [] (.mk e [.if_ c]) :: cls)) (some (.match_ [] (.mk [] [] (.mk e' [.if_ r]) :: cls)))) := by
  generalize hj : J.reduceExp S c (some r) = j at h
  induction h generalizing c with
  | reduceExp_refl => cases hj; exact fun e he => ⟨e, he, .reduceExp_refl⟩
  | reduceExp_step h _ _ ih =>
    cases hj
    intro e he
    obtain ⟨e₁, h1, b1⟩ := hB e he
    obtain ⟨e₂, b2, h2⟩ := ih rfl e₁ b1
    exact ⟨e₂, b2, .reduceExp_step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) (.stepPrems_IF_ctx h) .refreshPrems_nil rfl (fun _ h => by simp at h) h1)) h2⟩
  | _ => cases hj

theorem run_ifT {B : Exp → Prop} (hB : RnB Fresh Bi S w B) {c e : Exp} {cls : List Clause} (h : Holds Fresh Bi (.reduceExp S c (some (.bool true)))) (he : B e) :
    HasR Fresh Bi S w (.match_ [] (.mk [] [] (.mk e [.if_ c]) :: cls)) := by
  obtain ⟨e₁, b1, h1⟩ := if_red hB.ex (cls := cls) h e he
  obtain ⟨e₂, h2, b2⟩ := hB.ex e₁ b1
  refine .red h1 (.step (Holds.stepExp_MATCH_ctx2 (n := 0) rfl (.stepClause_CLAUSE_ctx4 (prs₁ := []) .stepPrems_IF_true .refreshPrems_nil rfl (fun _ h => by simp at h) h2)) ?_)
  exact .step .stepExp_MATCH_true (hB.rd e₂ b2)

theorem run_ifF {B : Exp → Prop} (hB : ∀ e, B e → ∃ e', SubstR Fresh (.exp {} e e') ∧ B e') {c e : Exp} {cls : List Clause} (h : Holds Fresh Bi (.reduceExp S c (some (.bool false)))) (he : B e)
    (hr : HasR Fresh Bi S w (.match_ [] cls)) : HasR Fresh Bi S w (.match_ [] (.mk [] [] (.mk e [.if_ c]) :: cls)) := by
  obtain ⟨e₁, b1, h1⟩ := if_red hB (cls := cls) h e he
  exact .red h1 (.step .stepExp_MATCH_false hr)

/-- `b'` and `c'` are the body and the condition of a clause with renamed variables. -/
structure Rnm (L : List Id) (i j : Id) (b c : Exp) (i' j' : Id) (b' c' : Exp) : Prop where
  ne : i' ≠ j'
  hb : Ins L [] (V2 i j (.var i') (.var j')) b b'
  hc : Ins L [] (V2 i j (.var i') (.var j')) c c'

theorem v2_sz {a₀ a₁ : Exp} (h₀ : szE K a₀ = 1) (h₁ : szE K a₁ = 1) : ∀ y a, V2 i j a₀ a₁ y a → szE K a = 1 := by
  rintro y a (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> assumption

section
variable (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {K : ℕ} {L : List Id} {i j : Id} {b c : Exp} (hij : i ≠ j) (fb : cal b = true) (fc : cal c = true) (sb : szE K b < K) (sc : szE K c < K)
include hF hij fb fc sb sc

/-- The variables get new names. -/
theorem Rnm.sub {τ₀ τ₁ : Typ} (ht₀ : TyOk S τ₀) (ht₁ : TyOk S τ₁) (h : Rnm L i j b c i' j' b' c') :
    ∃ i'' j'' b'' c'', SubstR Fresh (.clause {} (cl2 τ₀ τ₁ i' j' b' c') (cl2 τ₀ τ₁ i'' j'' b'' c'')) ∧ Rnm L i j b c i'' j'' b'' c'' := by
  obtain ⟨i₂, hi, -⟩ := hF []
  obtain ⟨j₂, hj, hn⟩ := hF [i₂]
  simp at hn
  let s : Formal.Subst := (bnd i' (.var i₂)) ++ ((bnd j' (.var j₂)) ++ {})
  have hsx : s.exp = [(i', .var i₂), (j', .var j₂)] := rfl
  have hn2 : (s.exp.map Prod.fst).Nodup := by simpa [hsx] using h.ne
  have h1 : SubstR Fresh (.exp s (.var i') (.var i₂)) := .exp_VAR_subst (by simp [hsx]) (.nodup hn2 (by simp [hsx]))
  have h2 : SubstR Fresh (.exp s (.var j') (.var j₂)) := .exp_VAR_subst (by simp [hsx]) (.nodup hn2 (by simp [hsx]))
  obtain ⟨b₂, hb⟩ := subst_ex hF K _ (.E b') le_rfl (by simp only [Syn.sz]; rw [ins_sz h.hb fb (v2_sz (by simp [szE]) (by simp [szE]))]; exact sb) s
  obtain ⟨c₂, hc⟩ := subst_ex hF K _ (.E c') le_rfl (by simp only [Syn.sz]; rw [ins_sz h.hc fc (v2_sz (by simp [szE]) (by simp [szE]))]; exact sc) s
  have hvr : ∀ x a, (x, a) ∈ s.exp → ∃ y, a = .var y := by intro x a h; simp [hsx] at h; rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩
  have two : ∀ {α β : Type} {R : α → β → Prop} {a₁ a₂ : α} {b₁ b₂ : β}, R a₁ b₁ → R a₂ b₂ → All2 R [a₁, a₂] [b₁, b₂] := fun h h' i a b => by
    match i, a with
    | 0, _ => exact h
    | 1, _ => exact h'
  have key : ∀ {e e' e''}, Ins L [] (V2 i j (.var i') (.var j')) e e' → cal e = true → SubstR Fresh (.exp s e' e'') → Ins L [] (V2 i j (.var i₂) (.var j₂)) e e'' := fun hi hf hs => by
    refine ins_sub hi hf hs rfl rfl (fun x a h => by obtain ⟨_, rfl⟩ := hvr x a h; rfl) ?_
    rintro y a a' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h'
    · refine .inl ⟨rfl, ?_⟩
      cases h' with
      | exp_VAR_subst g _ => exact nodup_key hn2 g (by simp [hsx])
      | exp_VAR g => exact absurd (by simp [hsx]) (g (.var i₂))
    · refine .inr ⟨rfl, ?_⟩
      cases h' with
      | exp_VAR_subst g _ => exact nodup_key hn2 g (by simp [hsx])
      | exp_VAR g => exact absurd (by simp [hsx]) (g (.var j₂))
  refine ⟨i₂, j₂, b₂, c₂, ?_, Ne.symm hn, key h.hb fb hb, key h.hc fc hc⟩
  refine .clause (qs' := [.exp i₂ τ₀, .exp j₂ τ₁]) (s' := s) ?_ (fun q _ => ⟨by simp, by simp⟩) rfl (two (.param_EXP (tyOk_subst ht₀ rfl)) (.param_EXP (tyOk_subst ht₁ rfl))) rfl (two (.arg_EXP h1) (.arg_EXP h2)) (epr_if hb hc)
  exact .refreshParams_cons (qs := [.exp j' τ₁]) ⟨i₂, ⟨hi, rfl⟩, rfl⟩ (by simpa [Param.name] using Ne.symm hn) rfl (all2_one (.param_EXP (tyOk_subst ht₁ rfl)))
    (.refreshParams_cons (qs := []) ⟨j₂, ⟨hj, rfl⟩, rfl⟩ (by simp) rfl (fun _ h => by simp at h) .refreshParams_nil)

/-- **One clause is tried.** -/
theorem Rnm.run {τ₀ τ₁ : Typ} (ht₁ : TyOk S τ₁) {n₀ n₁ : Num} {rest : List Clause} (h : Rnm L i j b c i' j' b' c')
    (hw : ((∀ c', Ins L [] (V2 i j (.num n₀) (.num n₁)) c c' → Holds Fresh Bi (.reduceExp S c' (some (.bool true)))) ∧ ∀ b', Ins L [] (V2 i j (.num n₀) (.num n₁)) b b' → HasR Fresh Bi S w b') ∨
      ((∀ c', Ins L [] (V2 i j (.num n₀) (.num n₁)) c c' → Holds Fresh Bi (.reduceExp S c' (some (.bool false)))) ∧ ∃ B, RnB Fresh Bi S w B ∧ B (.match_ [.exp (.num n₀), .exp (.num n₁)] rest))) :
    HasR Fresh Bi S w (.match_ [.exp (.num n₀), .exp (.num n₁)] (cl2 τ₀ τ₁ i' j' b' c' :: rest)) := by
  -- the values are put in
  have put : ∀ {e e'}, cal e = true → szE K e < K → Ins L [] (V2 i j (.var i') (.var j')) e e' → ∃ e₁ e₂, SubstR Fresh (.exp (bnd i' (.num n₀)) e' e₁) ∧ SubstR Fresh (.exp (bnd j' (.num n₁)) e₁ e₂) ∧
      Ins L [] (V2 i j (.num n₀) (.num n₁)) e e₂ := by
    intro e e' hf hz hi
    obtain ⟨e₁, h1⟩ := subst_ex hF K _ (.E e') le_rfl (by simp only [Syn.sz]; rw [ins_sz hi hf (v2_sz (by simp [szE]) (by simp [szE]))]; exact hz) (bnd i' (.num n₀))
    have i1 : Ins L [] (V2 i j (.num n₀) (.var j')) e e₁ := by
      refine ins_sub hi hf h1 rfl rfl bnd_core ?_
      rintro y a a' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h'
      · refine .inl ⟨rfl, ?_⟩
        cases h' with
        | exp_VAR_subst g _ => simpa [bnd] using g
        | exp_VAR g => exact absurd (by simp [bnd]) (g (.num n₀))
      · refine .inr ⟨rfl, ?_⟩
        cases h' with
        | exp_VAR_subst g _ => simp [bnd, h.ne.symm] at g
        | exp_VAR g => rfl
    obtain ⟨e₂, h2⟩ := subst_ex hF K _ (.E e₁) le_rfl (by simp only [Syn.sz]; rw [ins_sz i1 hf (v2_sz (by simp [szE]) (by simp [szE]))]; exact hz) (bnd j' (.num n₁))
    refine ⟨e₁, e₂, h1, h2, ins_sub i1 hf h2 rfl rfl bnd_core ?_⟩
    rintro y a a' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h'
    · exact .inl ⟨rfl, num_sub h'⟩
    · refine .inr ⟨rfl, ?_⟩
      cases h' with
      | exp_VAR_subst g _ => simpa [bnd] using g
      | exp_VAR g => exact absurd (by simp [bnd]) (g (.num n₁))
  obtain ⟨b₁, b₂, p1, p2, ib⟩ := put fb sb h.hb
  obtain ⟨c₁, c₂, q1, q2, ic⟩ := put fc sc h.hc
  refine bind2 h.ne ht₁ .exp_num .exp_num (epr_if p1 q1) (epr_if p2 q2) ?_
  have hex : ∀ e, Ins L [] (V2 i j (.num n₀) (.num n₁)) b e → ∃ e', SubstR Fresh (.exp {} e e') ∧ Ins L [] (V2 i j (.num n₀) (.num n₁)) b e' := fun e he => by
    obtain ⟨e', h1⟩ := subst_ex hF K _ (.E e) le_rfl (by simp only [Syn.sz]; rw [ins_sz he fb (v2_sz (by simp [szE]) (by simp [szE]))]; exact sb) {}
    refine ⟨e', h1, ins_sub he fb h1 rfl rfl (fun x a h => by simp at h) ?_⟩
    rintro y a a' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h'
    exacts [.inl ⟨rfl, num_sub h'⟩, .inr ⟨rfl, num_sub h'⟩]
  rcases hw with ⟨h1, h2⟩ | ⟨h1, B, hB, hBr⟩
  · exact run_ifT (B := fun e => Ins L [] (V2 i j (.num n₀) (.num n₁)) b e) ⟨hex, h2⟩ (h1 _ ic) ib
  · refine run_ifF (B := fun e => Ins L [] (V2 i j (.num n₀) (.num n₁)) b e) hex (h1 _ ic) ib (.step .stepExp_MATCH_true ?_)
    have hv : IsVal (.num n₁) := .num _
    exact match_elim hB 1 [.num n₁] [.num n₁] [] _ rfl rfl (fun i a b => by simp at a; subst a; exact strip_sameVal hv hv rfl) (by simpa using hv) (by simpa using hv) hBr

end

end

/-! ## The two clauses -/

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {i j : Id} {η : Id → Exp} {n₀ n₁ : Num}

theorem cal_inst (hf : cal e = true) (hi : insB L e = true) : ∃ e', Ins L [] (VOf L η) e e' := by
  fun_induction cal e with
  | case1 n => exact ⟨_, .num⟩
  | case2 x => exact ⟨_, .var ⟨by simpa [insB] using hi, rfl⟩⟩
  | case3 b => exact ⟨_, .bool⟩
  | case4 _ _ _ ih => obtain ⟨_, h⟩ := ih hf (by simpa [insB] using hi); exact ⟨_, .cvt h⟩
  | case5 _ _ ih => obtain ⟨_, h⟩ := ih hf (by simpa [insB] using hi); exact ⟨_, .proj h⟩
  | case6 _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at hf; simp only [insB, Bool.and_eq_true] at hi
    obtain ⟨_, h⟩ := ih₁ hf.1 hi.1; obtain ⟨_, h'⟩ := ih₂ hf.2 hi.2; exact ⟨_, .bin h h'⟩
  | case7 _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at hf; simp only [insB, Bool.and_eq_true] at hi
    obtain ⟨_, h⟩ := ih₁ hf.1 hi.1; obtain ⟨_, h'⟩ := ih₂ hf.2 hi.2; exact ⟨_, .cmp h h'⟩
  | case8 _ _ ih => obtain ⟨_, h⟩ := ih hf (by simpa [insB] using hi); exact ⟨_, .un h⟩
  | case9 => cases hf

theorem ins_calV (h : Ins L₀ L V e e') (hf : cal e = true) (hV : ∀ y a, V y a → V' y a) : Ins L₀ L V' e e' := by
  induction h with
  | var h => exact .var (hV _ _ h)
  | num => exact .num
  | bool => exact .bool
  | cvt _ ih => exact .cvt (ih (by simpa [cal] using hf))
  | un _ ih => exact .un (ih (by simpa [cal] using hf))
  | proj _ ih => exact .proj (ih (by simpa [cal] using hf))
  | cmp _ _ ih₁ ih₂ => simp only [cal, Bool.and_eq_true] at hf; exact .cmp (ih₁ hf.1) (ih₂ hf.2)
  | bin _ _ ih₁ ih₂ => simp only [cal, Bool.and_eq_true] at hf; exact .bin (ih₁ hf.1) (ih₂ hf.2)
  | _ => simp [cal] at hf

/-- The values of the two variables. -/
def ρ2 (i j : Id) (η : Id → Exp) (y : Id) (w : Exp) : Prop := y ∈ [i, j] ∧ w = strip (η y)

/-- A value and no value exclude each other. -/
theorem ev_den {e w : Exp} (hη : ∀ y ∈ [i, j], IsVal (η y)) (hf : cal e = true) (hi : insB [i, j] e = true) (h : EV Fresh Bi S [i, j] η e w) : Den Fresh Bi S [i, j] (ρ2 i j η) e w := by
  obtain ⟨e', h1⟩ := cal_inst (η := η) hf hi
  obtain ⟨r, hr, rfl⟩ := h.2 _ h1
  exact red_den h1 hr (by rintro y a ⟨h, rfl⟩; exact hη y h) (by rintro y a ⟨h, rfl⟩; exact ⟨h, rfl⟩)

/-- What is asked of a clause. -/
structure ClI (i j : Id) (K : ℕ) (b c : Exp) : Prop where
  fb : cal b = true
  fc : cal c = true
  ib : insB [i, j] b = true
  ic : insB [i, j] c = true
  sb : szE K b < K
  sc : szE K c < K

/-- **The results of the call.** -/
theorem sg_sound (hij : i ≠ j) (h₀ : η i = .num n₀) (h₁ : η j = .num n₁) {b₁ c₁ b₂ c₂ : Exp} (h1 : ClI i j K b₁ c₁) (h2 : ClI i j K b₂ c₂) (hD : Den Fresh Bi S L ρ (.match_ [.exp (.num n₀), .exp (.num n₁)] [cl2 τ₀ τ₁ i j b₁ c₁, cl2 τ₀ τ₁ i j b₂ c₂]) w) :
    (Den Fresh Bi S [i, j] (ρ2 i j η) c₁ (.bool true) ∧ Den Fresh Bi S [i, j] (ρ2 i j η) b₁ w) ∨
      (Den Fresh Bi S [i, j] (ρ2 i j η) c₁ (.bool false) ∧ Den Fresh Bi S [i, j] (ρ2 i j η) c₂ (.bool true) ∧ Den Fresh Bi S [i, j] (ρ2 i j η) b₂ w) := by
  letI F : Flag := ⟨True⟩
  have back : ∀ {η' : Id → Exp} {L ρ e w}, MtW [.num n₀, .num n₁] η' [.var i, .var j] → Rk (nm [.exp i τ₀, .exp j τ₁]) η' ρ → cal e = true → insB [i, j] e = true → Den Fresh Bi S L ρ e w →
      Den Fresh Bi S [i, j] (ρ2 i j η) e w := by
    intro η' L ρ e w hM hr hf hi hD
    have hM' : η' i = .num n₀ ∧ η' j = .num n₁ := by simpa [MtW, ish] using hM
    refine (den_restr (cal_flat hf) hi (hD.anyL [])).mono ?_
    rintro y w ⟨hy, hw⟩
    refine ⟨hy, ?_⟩
    have := hr y (by simpa [nm, Param.name] using hy) w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rw [this, hM'.1, h₀]; rfl
    · rw [this, hM'.2, h₁]; rfl
  have ck : ∀ {b c}, ClI i j K b c → ClK Fresh Bi S 2 [.exp i τ₀, .exp j τ₁] [.var i, .var j] b [.if_ c] := fun h =>
    ⟨by simp [isExpParam], by simpa [nm, Param.name] using hij, rfl, by simp [pt, wn], by simpa [pvs] using hij, by simp [pvs, nm, Param.name], flat_nom (cal_flat h.fb), by simpa [IfE] using flat_nom (cal_flat h.fc), .inl (by simp)⟩
  refine cs_sound (F := F) (ws := [.num n₀, .num n₁]) (as := [.num n₀, .num n₁]) (Q := fun w => (Den Fresh Bi S [i, j] (ρ2 i j η) c₁ (.bool true) ∧ Den Fresh Bi S [i, j] (ρ2 i j η) b₁ w) ∨
      (Den Fresh Bi S [i, j] (ρ2 i j η) c₁ (.bool false) ∧ Den Fresh Bi S [i, j] (ρ2 i j η) c₂ (.bool true) ∧ Den Fresh Bi S [i, j] (ρ2 i j η) b₂ w)) trivial (by simp [isData])
    ⟨by simp [core, wn, pvs], by simp [ish]⟩ ?_ hD
  refine .cons (ck h1) (fun η' _ hM L ρ hr hP w hD => .inl ⟨back hM hr h1.fc h1.ic (hP _ (.head _)), back hM hr h1.fb h1.ib hD⟩) fun hS => ?_
  refine .cons (ck h2) (fun η' _ hM L ρ hr hP w hD => .inr ⟨?_, back hM hr h2.fc h2.ic (hP _ (.head _)), back hM hr h2.fb h2.ib hD⟩) fun _ => .nil
  rcases hS with hS | ⟨η'', _, hM', L, ρ, hr', c, hc, hD'⟩
  · exact (hS (fun x => if x = i then .num n₀ else .num n₁) (fun x => by dsimp only; split <;> rfl) (by simp [MtW, ish, Ne.symm hij])).elim
  · simp only [List.mem_singleton, Prem.if_.injEq] at hc; subst hc
    exact back hM' hr' h1.fc h1.ic hD'

/-- **The call has the result.** -/
theorem sg_complete (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (hij : i ≠ j) (h₀ : η i = .num n₀) (h₁ : η j = .num n₁) (ht₀ : TyOk S τ₀) (ht₁ : TyOk S τ₁) {b₁ c₁ b₂ c₂ : Exp} (h1 : ClI i j K b₁ c₁) (h2 : ClI i j K b₂ c₂)
    (hx : lookupFun S x = some ⟨ps, t, [cl2 τ₀ τ₁ i j b₁ c₁, cl2 τ₀ τ₁ i j b₂ c₂]⟩)
    (hw : (EV Fresh Bi S [i, j] η c₁ (.bool true) ∧ EV Fresh Bi S [i, j] η b₁ w) ∨ (EV Fresh Bi S [i, j] η c₁ (.bool false) ∧ EV Fresh Bi S [i, j] η c₂ (.bool true) ∧ EV Fresh Bi S [i, j] η b₂ w)) :
    HasR Fresh Bi S w (.call x [.exp (.num n₀), .exp (.num n₁)]) := by
  have hV : ∀ y a, V2 i j (.num n₀) (.num n₁) y a → VOf [i, j] η y a := by
    rintro y a (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨by simp, h₀.symm⟩, ⟨by simp, h₁.symm⟩]
  have bo : ∀ {c b}, cal c = true → EV Fresh Bi S [i, j] η c (.bool b) → ∀ c', Ins [i, j] [] (V2 i j (.num n₀) (.num n₁)) c c' → Holds Fresh Bi (.reduceExp S c' (some (.bool b))) := fun hf h c' hi => by
    obtain ⟨r, hr, hs⟩ := h.2 _ (ins_calV hi hf hV)
    rw [strip_bool_inv hs] at hr; exact hr.2
  have va : ∀ {b}, cal b = true → EV Fresh Bi S [i, j] η b w → ∀ b', Ins [i, j] [] (V2 i j (.num n₀) (.num n₁)) b b' → HasR Fresh Bi S w b' := fun hf h b' hi => h.2 _ (ins_calV hi hf hV)
  have r0 : ∀ {b c}, ClI i j K b c → Rnm [i, j] i j b c i j b c := fun h => by
    have : ∀ {e}, cal e = true → insB [i, j] e = true → Ins [i, j] [] (V2 i j (.var i) (.var j)) e e := fun hf hi => by
      refine ins_calV (ins_cal (ins_refl hi) hf []) hf ?_
      rintro y a ⟨hy, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
    exact ⟨hij, this h.fb h.ib, this h.fc h.ic⟩
  refine .step (.stepExp_CALL_apply hx fun e he => by simp at he; rcases he with rfl | rfl <;> exact .num _) ?_
  refine (r0 h1).run hF hij h1.fb h1.fc h1.sb h1.sc ht₁ ?_
  rcases hw with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
  · exact .inl ⟨bo h1.fc e1, va h1.fb e2⟩
  · refine .inr ⟨bo h1.fc e1, fun e => ∃ i' j' b' c', Rnm [i, j] i j b₂ c₂ i' j' b' c' ∧ e = .match_ [.exp (.num n₀), .exp (.num n₁)] [cl2 τ₀ τ₁ i' j' b' c'], ⟨?_, ?_⟩, i, j, b₂, c₂, r0 h2, rfl⟩
    · rintro _ ⟨i', j', b', c', hr, rfl⟩
      obtain ⟨i₂, j₂, b₃, c₃, h3, h4⟩ := hr.sub hF hij h2.fb h2.fc h2.sb h2.sc ht₀ ht₁
      exact ⟨.match_ [.exp (.num n₀), .exp (.num n₁)] [cl2 τ₀ τ₁ i₂ j₂ b₃ c₃], .exp_MATCH rfl (fun i a b => by match i, a with
        | 0, _ => exact .arg_EXP .exp_num
        | 1, _ => exact .arg_EXP .exp_num) rfl (all2_one h3), i₂, j₂, b₃, c₃, h4, rfl⟩
    · rintro _ ⟨i', j', b', c', hr, rfl⟩
      exact hr.run hF hij h2.fb h2.fc h2.sb h2.sc ht₁ (.inl ⟨bo h2.fc e2, va h2.fb e3⟩)

end

end RuleTr
