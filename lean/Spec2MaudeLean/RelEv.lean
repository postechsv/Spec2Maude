import Spec2MaudeLean.RelIL
import Spec2MaudeLean.DefIL

/-!
# What IL expressions evaluate to (step 13 of `PLAN.md`)

`EvN n e w`: `e` reduces in at most `n` steps to a value of shape `w` (`DefIL.strip`, type
annotations erased). The lemmas `EvN.*` say what the parts of an expression evaluate to when
the whole expression does, whatever the order of the steps. They are used to read the
conclusion and the premises of a rule instance (`RuleInst`).
-/

namespace RelEv

open Formal DefIL

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-- `e` reaches the value `v` in `n` steps. -/
inductive RN (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : ℕ → Exp → Exp → Prop
  | refl (hv : IsVal v) : RN Fresh Bi S 0 v v
  | step (h : Holds Fresh Bi (.stepExp S e (some e'))) (h' : RN Fresh Bi S n e' v) :
      RN Fresh Bi S (n + 1) e v

def EvN (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (n : ℕ) (e w : Exp) : Prop :=
  ∃ m ≤ n, ∃ v, RN Fresh Bi S m e v ∧ strip v = w

def Ev (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (e w : Exp) : Prop := ∃ n, EvN Fresh Bi S n e w

theorem EvN.mono (h : EvN Fresh Bi S n e w) (hn : n ≤ n') : EvN Fresh Bi S n' e w := by
  obtain ⟨m, hm, h⟩ := h; exact ⟨m, by omega, h⟩

theorem EvN.val (hv : IsVal v) : EvN Fresh Bi S n v (strip v) := ⟨0, by omega, v, .refl hv, rfl⟩

theorem EvN.step (h : Holds Fresh Bi (.stepExp S e (some e'))) (h' : EvN Fresh Bi S n e' w) :
    EvN Fresh Bi S (n + 1) e w := by
  obtain ⟨m, hm, v, hr, hs⟩ := h'; exact ⟨m + 1, by omega, v, .step h hr, hs⟩

/-- Induction on an evaluation: it is a value, or takes a step. -/
theorem EvN.cases (h : EvN Fresh Bi S n e w) : (IsVal e ∧ strip e = w) ∨
    ∃ e' k, n = k + 1 ∧ Holds Fresh Bi (.stepExp S e (some e')) ∧ EvN Fresh Bi S k e' w := by
  obtain ⟨m, hm, v, hr, hs⟩ := h
  cases hr with
  | refl hv => exact .inl ⟨hv, hs⟩
  | @step _ e' k _ h hr => exact .inr ⟨e', n - 1, by omega, h, k, by omega, v, hr, hs⟩

theorem RN.reduce (h : RN Fresh Bi S n e v) : IsVal v ∧ Holds Fresh Bi (.reduceExp S e (some v)) := by
  induction h with
  | refl hv => exact ⟨hv, .reduceExp_refl⟩
  | step h _ ih => exact ⟨ih.1, .reduceExp_step h ih.2⟩

theorem rn_of_reduce {j : J} (h : Holds Fresh Bi j) : ∀ e v, j = .reduceExp S e (some v) → IsVal v →
    ∃ n, RN Fresh Bi S n e v := by
  induction h with
  | reduceExp_refl => intro e v hj hv; cases hj; exact ⟨0, .refl hv⟩
  | reduceExp_step h₁ _ _ ih =>
    intro e v hj hv; cases hj
    obtain ⟨n, hn⟩ := ih _ _ rfl hv
    exact ⟨n + 1, .step h₁ hn⟩
  | _ => intro e v hj; cases hj

theorem ev_iff : Ev Fresh Bi S e w ↔ ∃ v, ReduceExp Fresh Bi S e (some v) ∧ IsVal v ∧ strip v = w := by
  constructor
  · rintro ⟨_, _, _, v, hr, hs⟩; exact ⟨v, hr.reduce.2, hr.reduce.1, hs⟩
  · rintro ⟨v, hr, hv, hs⟩
    obtain ⟨n, hn⟩ := rn_of_reduce hr e v rfl hv
    exact ⟨n, n, le_refl _, v, hn, hs⟩

/-! ## Data evaluates to its own shape -/

theorem EvN.data (h : EvN Fresh Bi S n e w) (hd : isData e = true) : w = strip e := by
  induction n generalizing e with
  | zero =>
    rcases h.cases with ⟨-, h⟩ | ⟨_, _, h, -⟩
    · exact h.symm
    · omega
  | succ n ih =>
    rcases h.cases with ⟨-, h⟩ | ⟨e', k, hk, hs, h⟩
    · exact h.symm
    · obtain rfl : n = k := by omega
      obtain ⟨h1, h2⟩ := data_step hs hd
      exact (ih h h1).trans h2

/-! ## Lists and tuples -/

/-- The parts of a list evaluate to the parts of the shape. -/
def EvL (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (n : ℕ) (es ws : List Exp) : Prop :=
  List.Forall₂ (EvN Fresh Bi S n) es ws

theorem evL_vals {es : List Exp} (h : ∀ e ∈ es, IsVal e) : EvL Fresh Bi S n es (stripL es) := by
  rw [stripL_eq]
  induction es with
  | nil => exact .nil
  | cons e es ih => exact .cons (EvN.val (h e (by simp))) (ih fun x hx => h x (by simp [hx]))

theorem evL_set {es ws : List Exp} {i : ℕ} (hi : es[i]? = some e)
    (hs : Holds Fresh Bi (.stepExp S e (some e'))) (h : EvL Fresh Bi S n (es.set i e') ws) :
    EvL Fresh Bi S (n + 1) es ws := by
  induction es generalizing i ws with
  | nil => simp at hi
  | cons a es ih =>
    cases i with
    | zero =>
      simp at hi; subst hi
      cases h with
      | cons h1 h2 => exact .cons (h1.step hs) (h2.imp fun _ _ h => h.mono (by omega))
    | succ i =>
      simp at hi
      cases h with
      | cons h1 h2 => exact .cons (h1.mono (by omega)) (ih hi h2)

theorem EvN.list {es : List Exp} (h : EvN Fresh Bi S n (.list es) w) :
    ∃ ws, w = .list ws ∧ EvL Fresh Bi S n es ws := by
  induction n generalizing es with
  | zero =>
    rcases h.cases with ⟨hv, h⟩ | ⟨_, _, h, -⟩
    · cases hv with
      | list _ hv => exact ⟨_, h.symm, evL_vals hv⟩
    · omega
  | succ n ih =>
    rcases h.cases with ⟨hv, h⟩ | ⟨e', k, hk, hs, h⟩
    · cases hv with
      | list _ hv => exact ⟨_, h.symm, evL_vals hv⟩
    · obtain rfl : n = k := by omega
      cases hs with
      | stepExp_LIST_ctx hi hs =>
        obtain ⟨ws, hw, hl⟩ := ih h
        exact ⟨ws, hw, evL_set hi hs hl⟩

theorem EvN.tup {es : List Exp} (h : EvN Fresh Bi S n (.tup es) w) :
    ∃ ws, w = .tup ws ∧ EvL Fresh Bi S n es ws := by
  induction n generalizing es with
  | zero =>
    rcases h.cases with ⟨hv, h⟩ | ⟨_, _, h, -⟩
    · cases hv with
      | tup _ hv => exact ⟨_, h.symm, evL_vals hv⟩
    · omega
  | succ n ih =>
    rcases h.cases with ⟨hv, h⟩ | ⟨e', k, hk, hs, h⟩
    · cases hv with
      | tup _ hv => exact ⟨_, h.symm, evL_vals hv⟩
    · obtain rfl : n = k := by omega
      cases hs with
      | stepExp_TUP_ctx hi hs =>
        obtain ⟨ws, hw, hl⟩ := ih h
        exact ⟨ws, hw, evL_set hi hs hl⟩

theorem EvN.inj (h : EvN Fresh Bi S n (.inj t m e qp) w) :
    ∃ w', w = .inj dT m w' none ∧ EvN Fresh Bi S n e w' := by
  induction n generalizing t e qp with
  | zero =>
    rcases h.cases with ⟨hv, h⟩ | ⟨_, _, h, -⟩
    · cases hv with
      | inj _ _ _ hv => exact ⟨_, h.symm, .val hv⟩
    · omega
  | succ n ih =>
    rcases h.cases with ⟨hv, h⟩ | ⟨e', k, hk, hs, h⟩
    · cases hv with
      | inj _ _ _ hv => exact ⟨_, h.symm, .val hv⟩
    · obtain rfl : n = k := by omega
      cases hs with
      | stepExp_INJ | stepExp_INJ_ctx1 | stepExp_INJ_ctx3 =>
        obtain ⟨w', hw, h⟩ := ih h; exact ⟨w', hw, h.mono (by omega)⟩
      | stepExp_INJ_ctx2 hs =>
        obtain ⟨w', hw, h⟩ := ih h; exact ⟨w', hw, h.step hs⟩

theorem EvN.opt_none (h : EvN Fresh Bi S n (.opt none) w) : w = .opt none := h.data rfl

theorem EvN.opt_some (h : EvN Fresh Bi S n (.opt (some e)) w) :
    ∃ w', w = .opt (some w') ∧ EvN Fresh Bi S n e w' := by
  induction n generalizing e with
  | zero =>
    rcases h.cases with ⟨hv, h⟩ | ⟨_, _, h, -⟩
    · cases hv with
      | opt _ hv => exact ⟨_, h.symm, .val (hv _ rfl)⟩
    · omega
  | succ n ih =>
    rcases h.cases with ⟨hv, h⟩ | ⟨e', k, hk, hs, h⟩
    · cases hv with
      | opt _ hv => exact ⟨_, h.symm, .val (hv _ rfl)⟩
    · obtain rfl : n = k := by omega
      cases hs with
      | stepExp_OPT_ctx hs => obtain ⟨w', hw, h⟩ := ih h; exact ⟨w', hw, h.step hs⟩

/-- Induction on an evaluation to `w`. -/
theorem EvN.induct {P : Exp → ℕ → Prop} (h0 : ∀ e n, IsVal e → strip e = w → P e n)
    (hs : ∀ e e' n, Holds Fresh Bi (.stepExp S e (some e')) → EvN Fresh Bi S n e' w → P e' n → P e (n + 1))
    (h : EvN Fresh Bi S n e w) : P e n := by
  induction n generalizing e with
  | zero =>
    rcases h.cases with ⟨hv, h⟩ | ⟨_, _, h, -⟩
    · exact h0 _ _ hv h
    · omega
  | succ n ih =>
    rcases h.cases with ⟨hv, h⟩ | ⟨e', k, hk, h1, h⟩
    · exact h0 _ _ hv h
    · obtain rfl : n = k := by omega
      exact hs _ _ _ h1 h (ih h)

/-! ## Operators -/

theorem strip_eq_iff (hv : IsVal v) (hv' : IsVal v') : strip v = strip v' ↔ SameVal v v' :=
  ⟨strip_sameVal hv hv', sameVal_strip⟩

theorem EvN.un_bool (h : EvN Fresh Bi S n (.un (.bool op) e) w) :
    ∃ b, EvN Fresh Bi S n e (.bool b) ∧ w = .bool (boolun op b) := by
  generalize he : Exp.un (.bool op) e = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e, Exp.un (.bool op) e = e₀ →
    ∃ b, EvN Fresh Bi S n e (.bool b) ∧ w = .bool (boolun op b)) ?_ ?_ h e he
  · rintro _ n hv - e rfl; cases hv
  · rintro _ e' n hs h ih e rfl
    cases hs with
    | stepExp_UN_BOOL => exact ⟨_, .val (.bool _), h.data rfl⟩
    | stepExp_UN_ctx hs => obtain ⟨b, h1, h2⟩ := ih _ rfl; exact ⟨b, h1.step hs, h2⟩

theorem EvN.bin_bool (h : EvN Fresh Bi S n (.bin (.bool op) e₁ e₂) w) :
    ∃ b₁ b₂, EvN Fresh Bi S n e₁ (.bool b₁) ∧ EvN Fresh Bi S n e₂ (.bool b₂) ∧ w = .bool (boolbin op b₁ b₂) := by
  generalize he : Exp.bin (.bool op) e₁ e₂ = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e₁ e₂, Exp.bin (.bool op) e₁ e₂ = e₀ →
    ∃ b₁ b₂, EvN Fresh Bi S n e₁ (.bool b₁) ∧ EvN Fresh Bi S n e₂ (.bool b₂) ∧ w = .bool (boolbin op b₁ b₂))
    ?_ ?_ h e₁ e₂ he
  · rintro _ n hv - e₁ e₂ rfl; cases hv
  · rintro _ e' n hs h ih e₁ e₂ rfl
    cases hs with
    | stepExp_BIN_BOOL => exact ⟨_, _, .val (.bool _), .val (.bool _), h.data rfl⟩
    | stepExp_BIN_ctx1 hs =>
      obtain ⟨b₁, b₂, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨b₁, b₂, h1.step hs, h2.mono (by omega), h3⟩
    | stepExp_BIN_ctx2 hs =>
      obtain ⟨b₁, b₂, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨b₁, b₂, h1.mono (by omega), h2.step hs, h3⟩

theorem EvN.bin_num (h : EvN Fresh Bi S n (.bin (.num op) e₁ e₂) w) :
    ∃ n₁ n₂ n₃, EvN Fresh Bi S n e₁ (.num n₁) ∧ EvN Fresh Bi S n e₂ (.num n₂) ∧
      numbin op n₁ n₂ = some n₃ ∧ w = .num n₃ := by
  generalize he : Exp.bin (.num op) e₁ e₂ = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e₁ e₂, Exp.bin (.num op) e₁ e₂ = e₀ →
    ∃ n₁ n₂ n₃, EvN Fresh Bi S n e₁ (.num n₁) ∧ EvN Fresh Bi S n e₂ (.num n₂) ∧
      numbin op n₁ n₂ = some n₃ ∧ w = .num n₃) ?_ ?_ h e₁ e₂ he
  · rintro _ n hv - e₁ e₂ rfl; cases hv
  · rintro _ e' n hs h ih e₁ e₂ rfl
    cases hs with
    | stepExp_BIN_NUM hn => exact ⟨_, _, _, .val (.num _), .val (.num _), hn, h.data rfl⟩
    | stepExp_BIN_ctx1 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.step hs, h2.mono (by omega), h3⟩
    | stepExp_BIN_ctx2 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.mono (by omega), h2.step hs, h3⟩

theorem EvN.cmp_num (h : EvN Fresh Bi S n (.cmp (.num op) e₁ e₂) w) :
    ∃ n₁ n₂ b, EvN Fresh Bi S n e₁ (.num n₁) ∧ EvN Fresh Bi S n e₂ (.num n₂) ∧
      numcmp op n₁ n₂ = some b ∧ w = .bool b := by
  generalize he : Exp.cmp (.num op) e₁ e₂ = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e₁ e₂, Exp.cmp (.num op) e₁ e₂ = e₀ →
    ∃ n₁ n₂ b, EvN Fresh Bi S n e₁ (.num n₁) ∧ EvN Fresh Bi S n e₂ (.num n₂) ∧
      numcmp op n₁ n₂ = some b ∧ w = .bool b) ?_ ?_ h e₁ e₂ he
  · rintro _ n hv - e₁ e₂ rfl; cases hv
  · rintro _ e' n hs h ih e₁ e₂ rfl
    cases hs with
    | stepExp_CMP_NUM hn => exact ⟨_, _, _, .val (.num _), .val (.num _), hn, h.data rfl⟩
    | stepExp_CMP_ctx1 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.step hs, h2.mono (by omega), h3⟩
    | stepExp_CMP_ctx2 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.mono (by omega), h2.step hs, h3⟩

theorem EvN.cmp_eq (h : EvN Fresh Bi S n (.cmp (.poly .eq) e₁ e₂) w) :
    ∃ w₁ w₂ b, EvN Fresh Bi S n e₁ w₁ ∧ EvN Fresh Bi S n e₂ w₂ ∧ w = .bool b ∧ (b = true ↔ w₁ = w₂) := by
  generalize he : Exp.cmp (.poly .eq) e₁ e₂ = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e₁ e₂, Exp.cmp (.poly .eq) e₁ e₂ = e₀ →
    ∃ w₁ w₂ b, EvN Fresh Bi S n e₁ w₁ ∧ EvN Fresh Bi S n e₂ w₂ ∧ w = .bool b ∧ (b = true ↔ w₁ = w₂))
    ?_ ?_ h e₁ e₂ he
  · rintro _ n hv - e₁ e₂ rfl; cases hv
  · rintro _ e' n hs h ih e₁ e₂ rfl
    cases hs with
    | stepExp_CMP_EQ_true h1 h2 h3 => exact ⟨_, _, true, .val h1, .val h2, h.data rfl, by simp [sameVal_strip h3]⟩
    | stepExp_CMP_EQ_false h1 h2 h3 =>
      exact ⟨_, _, false, .val h1, .val h2, h.data rfl, by simp [strip_eq_iff h1 h2, h3]⟩
    | stepExp_CMP_ctx1 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.step hs, h2.mono (by omega), h3⟩
    | stepExp_CMP_ctx2 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.mono (by omega), h2.step hs, h3⟩

theorem EvN.cmp_ne (h : EvN Fresh Bi S n (.cmp (.poly .ne) e₁ e₂) w) :
    ∃ w₁ w₂ b, EvN Fresh Bi S n e₁ w₁ ∧ EvN Fresh Bi S n e₂ w₂ ∧ w = .bool b ∧ (b = true ↔ w₁ ≠ w₂) := by
  generalize he : Exp.cmp (.poly .ne) e₁ e₂ = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e₁ e₂, Exp.cmp (.poly .ne) e₁ e₂ = e₀ →
    ∃ w₁ w₂ b, EvN Fresh Bi S n e₁ w₁ ∧ EvN Fresh Bi S n e₂ w₂ ∧ w = .bool b ∧ (b = true ↔ w₁ ≠ w₂))
    ?_ ?_ h e₁ e₂ he
  · rintro _ n hv - e₁ e₂ rfl; cases hv
  · rintro _ e' n hs h ih e₁ e₂ rfl
    cases hs with
    | stepExp_CMP_NE_true h1 h2 h3 =>
      exact ⟨_, _, true, .val h1, .val h2, h.data rfl, by simp [strip_eq_iff h1 h2, h3]⟩
    | stepExp_CMP_NE_false h1 h2 h3 =>
      exact ⟨_, _, false, .val h1, .val h2, h.data rfl, by simp [sameVal_strip h3]⟩
    | stepExp_CMP_ctx1 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.step hs, h2.mono (by omega), h3⟩
    | stepExp_CMP_ctx2 hs =>
      obtain ⟨a, b, c, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, c, h1.mono (by omega), h2.step hs, h3⟩

theorem EvN.len (h : EvN Fresh Bi S n (.len e) w) :
    ∃ ws, EvN Fresh Bi S n e (.list ws) ∧ w = .num (.nat ws.length) := by
  generalize he : Exp.len e = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e, Exp.len e = e₀ →
    ∃ ws, EvN Fresh Bi S n e (.list ws) ∧ w = .num (.nat ws.length)) ?_ ?_ h e he
  · rintro _ n hv - e rfl; cases hv
  · rintro _ e' n hs h ih e rfl
    cases hs with
    | stepExp_LEN_list hv => exact ⟨_, .val (.list _ hv), by simpa [stripL_eq, strip] using h.data rfl⟩
    | stepExp_LEN_ctx hs => obtain ⟨b, h1, h2⟩ := ih _ rfl; exact ⟨b, h1.step hs, h2⟩

/-! ## Concatenation -/

/-- Concatenation of shapes (records are not covered). -/
def CatV : Exp → Exp → Exp → Prop
  | .list a, .list b, w => w = .list (a ++ b)
  | .opt a, .opt b, w => (b = none ∧ w = .opt a) ∨ (a = none ∧ w = .opt b)
  | _, _, _ => False

theorem forall₂_split {α β : Type} {R : α → β → Prop} : ∀ {xs ys : List α} {zs : List β},
    List.Forall₂ R (xs ++ ys) zs → ∃ zs₁ zs₂, List.Forall₂ R xs zs₁ ∧ List.Forall₂ R ys zs₂ ∧ zs = zs₁ ++ zs₂
  | [], _, zs, h => ⟨[], zs, .nil, h, rfl⟩
  | _ :: _, _, _, .cons h h' => by
    obtain ⟨a, b, h1, h2, rfl⟩ := forall₂_split h'
    exact ⟨_ :: a, b, .cons h h1, h2, rfl⟩

/-- The parts evaluate, so the list does. -/
theorem Ev.list {es ws : List Exp} (h : List.Forall₂ (Ev Fresh Bi S) es ws) : Ev Fresh Bi S (.list es) (.list ws) := by
  have key : ∀ (es ws : List Exp), List.Forall₂ (Ev Fresh Bi S) es ws → ∀ (vs : List Exp), (∀ v ∈ vs, IsVal v) →
      Ev Fresh Bi S (.list (vs ++ es)) (.list (vs.map strip ++ ws)) := by
    intro es ws h
    induction h with
    | nil =>
      intro vs hv
      have := EvN.val (Fresh := Fresh) (Bi := Bi) (S := S) (n := 0) (IsVal.list vs hv)
      exact ⟨0, by simpa [strip, stripL_eq] using this⟩
    | @cons e w es ws h1 _ ih =>
      intro vs hv
      obtain ⟨n, m, hm, v, hr, rfl⟩ := h1
      clear hm
      induction hr with
      | refl hv' =>
        have := ih (vs ++ [_]) (by intro x hx; simp at hx; rcases hx with hx | rfl; exacts [hv x hx, hv'])
        simpa using this
      | @step e e' k v' hs _ ih2 =>
        obtain ⟨n, h⟩ := ih2
        refine ⟨n + 1, h.step ?_⟩
        have := Holds.stepExp_LIST_ctx (es := vs ++ e :: es) (n := vs.length) (by simp) hs
        simpa using this
  simpa using key es ws h [] (by simp)

theorem EvN.ev (h : EvN Fresh Bi S n e w) : Ev Fresh Bi S e w := ⟨n, h⟩
theorem Ev.step (h : Holds Fresh Bi (.stepExp S e (some e'))) (h' : Ev Fresh Bi S e' w) : Ev Fresh Bi S e w := by
  obtain ⟨n, h'⟩ := h'; exact ⟨n + 1, h'.step h⟩

theorem EvN.cat (h : EvN Fresh Bi S n (.cat e₁ e₂) w) (hw : ∀ t fs, w ≠ .str t fs) :
    ∃ w₁ w₂, Ev Fresh Bi S e₁ w₁ ∧ Ev Fresh Bi S e₂ w₂ ∧ CatV w₁ w₂ w := by
  generalize he : Exp.cat e₁ e₂ = e₀ at h
  refine EvN.induct (P := fun e₀ n => ∀ e₁ e₂, Exp.cat e₁ e₂ = e₀ →
    ∃ w₁ w₂, Ev Fresh Bi S e₁ w₁ ∧ Ev Fresh Bi S e₂ w₂ ∧ CatV w₁ w₂ w) ?_ ?_ h e₁ e₂ he
  · rintro _ n hv - e₁ e₂ rfl; cases hv
  · rintro _ e' n hs h ih e₁ e₂ rfl
    cases hs with
    | @stepExp_CAT_opt1 _ eo =>
      cases eo with
      | none =>
        obtain rfl := h.opt_none
        exact ⟨.opt none, .opt none, h.ev, h.ev, .inl ⟨rfl, rfl⟩⟩
      | some e =>
        obtain ⟨w', rfl, -⟩ := h.opt_some
        exact ⟨_, .opt none, h.ev, (EvN.val (n := 0) (.opt none (by simp))).ev, .inl ⟨rfl, rfl⟩⟩
    | @stepExp_CAT_opt2 _ eo =>
      cases eo with
      | none =>
        obtain rfl := h.opt_none
        exact ⟨.opt none, .opt none, h.ev, h.ev, .inr ⟨rfl, rfl⟩⟩
      | some e =>
        obtain ⟨w', rfl, -⟩ := h.opt_some
        exact ⟨.opt none, _, (EvN.val (n := 0) (.opt none (by simp))).ev, h.ev, .inr ⟨rfl, rfl⟩⟩
    | @stepExp_CAT_list _ es₁ es₂ =>
      obtain ⟨ws, rfl, hl⟩ := h.list
      obtain ⟨ws₁, ws₂, h1, h2, rfl⟩ := forall₂_split hl
      exact ⟨.list ws₁, .list ws₂, .list (h1.imp fun _ _ h => h.ev), .list (h2.imp fun _ _ h => h.ev), rfl⟩
    | stepExp_CAT_str =>
      obtain ⟨m, _, v, hr, hsv⟩ := h
      exfalso
      have : ∀ e v m, RN Fresh Bi S m e v → (∃ t fs, e = .str t fs) → ∃ t fs, v = .str t fs := by
        intro e v m hr
        induction hr with
        | refl => exact id
        | step hs _ ih => rintro ⟨t, fs, rfl⟩; cases hs <;> exact ih ⟨_, _, rfl⟩
      obtain ⟨t, fs, rfl⟩ := this _ _ _ hr ⟨_, _, rfl⟩
      exact hw _ _ hsv.symm
    | stepExp_CAT_ctx1 hs =>
      obtain ⟨a, b, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, h1.step hs, h2, h3⟩
    | stepExp_CAT_ctx2 hs =>
      obtain ⟨a, b, h1, h2, h3⟩ := ih _ _ rfl; exact ⟨a, b, h1, h2.step hs, h3⟩

/-! ## Subtyping -/

mutual
/-- No record inside. -/
def noStr : Exp → Bool
  | .tup es | .list es => noStrL es
  | .inj _ _ e _ => noStr e
  | .opt none => true
  | .opt (some e) => noStr e
  | .str .. => false
  | _ => true
def noStrL : List Exp → Bool
  | [] => true
  | e :: es => noStr e && noStrL es
end

/-- A coercion keeps the shape (stated for values without records). -/
def SubV (w₀ w : Exp) : Prop := noStr w₀ = true → w = w₀

theorem forall₂_subV {n : ℕ} : ∀ {es : List Exp} {fs : List Exp} {ws : List Exp}, es.length = fs.length →
    (∀ i (h : i < es.length) (h' : i < fs.length), ∀ w, EvN Fresh Bi S n fs[i] w → SubV (strip es[i]) w) →
    EvL Fresh Bi S n fs ws → noStrL (stripL es) = true → ws = stripL es
  | [], [], _, _, _, .nil, _ => rfl
  | e :: es, f :: fs, _, hl, h, .cons h1 h2, hn => by
    simp only [stripL, noStrL, Bool.and_eq_true] at hn ⊢
    have h0 : _ = strip e := h 0 (by simp) (by simp) _ h1 hn.1
    rw [h0]
    rw [forall₂_subV (by simpa using hl) (fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi')) h2 hn.2]

theorem zipWith₃_spec {α β γ δ : Type} (f : α → β → γ → δ) : ∀ (as : List α) (bs : List β) (cs : List γ),
    as.length = bs.length → as.length = cs.length → (List.zipWith₃ f as bs cs).length = as.length ∧
      ∀ i (h : i < (List.zipWith₃ f as bs cs).length) (h' : i < as.length),
        ∃ b c, (List.zipWith₃ f as bs cs)[i] = f as[i] b c
  | [], [], [], _, _ => ⟨rfl, fun i h => by simp [List.zipWith₃] at h⟩
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    obtain ⟨h3, h4⟩ := zipWith₃_spec f as bs cs (by simpa using h1) (by simpa using h2)
    refine ⟨by simp [List.zipWith₃, h3], fun i h h' => ?_⟩
    cases i with
    | zero => exact ⟨b, c, rfl⟩
    | succ i => exact h4 i (by simpa [List.zipWith₃] using h) (by simpa using h')

theorem EvN.sub_data (h : EvN Fresh Bi S n (.sub e t₁ t₂) w) (hd : isData e = true) : SubV (strip e) w := by
  induction n using Nat.strong_induction_on generalizing e t₁ t₂ w with
  | _ n ih =>
    rcases h.cases with ⟨hv, -⟩ | ⟨e', k, rfl, hs, h⟩
    · cases hv
    · cases hs with
      | stepExp_SUB_refl => intro _; exact h.data hd
      | stepExp_SUB_SUB => simp [isData] at hd
      | stepExp_SUB_TUP hl₁ hl₂ hl₃ hl₄ _ _ =>
        intro hn
        obtain ⟨ws, rfl, hl⟩ := h.tup
        simp only [strip, noStr] at hn ⊢
        obtain ⟨hz, hz'⟩ := zipWith₃_spec (fun e a b => Exp.sub e a b) _ _ _ hl₃ hl₄
        rw [forall₂_subV hz.symm ?_ hl hn]
        intro i hi hi' w hw
        simp only [isData, isDataL_iff] at hd
        obtain ⟨a, b, he⟩ := hz' i hi' hi
        rw [he] at hw
        exact ih k (by omega) hw (hd _ (List.getElem_mem _))
      | @stepExp_SUB_OPT _ eo =>
        intro hn
        cases eo with
        | none => exact h.opt_none
        | some e =>
          obtain ⟨w', rfl, h'⟩ := EvN.opt_some h
          simp only [strip, noStr, isData] at hn hd ⊢
          rw [ih k (by omega) h' hd hn]
      | stepExp_SUB_LIST =>
        intro hn
        obtain ⟨ws, rfl, hl⟩ := h.list
        simp only [strip, noStr] at hn ⊢
        rw [forall₂_subV (by simp) ?_ hl hn]
        intro i hi hi' w hw
        simp only [isData, isDataL_iff] at hd
        rw [List.getElem_map] at hw
        exact ih k (by omega) hw (hd _ (List.getElem_mem _))
      | stepExp_SUB_STR => intro hn; simp [strip, noStr] at hn
      | stepExp_SUB_INJ =>
        intro hn
        obtain ⟨w', rfl, h'⟩ := h.inj
        simp only [strip, noStr, isData] at hn hd ⊢
        rw [ih k (by omega) h' hd hn]
      | stepExp_SUB_ctx1 hs =>
        obtain ⟨h1, h2⟩ := data_step hs hd
        rw [← h2]; exact ih k (by omega) h h1
      | stepExp_SUB_ctx2 | stepExp_SUB_ctx3 => exact ih k (by omega) h hd

/-! ## Iteration `x*`, `x?`, `x^n` over data -/

/-- An iterated body: the variable, possibly coerced. -/
def Body (x : Formal.Id) (e : Exp) : Prop := e = .var x ∨ ∃ t₁ t₂, e = .sub (.var x) t₁ t₂

theorem body_step (hb : Body x e) (h : Holds Fresh Bi (.stepExp S e (some e'))) : Body x e' := by
  rcases hb with rfl | ⟨t₁, t₂, rfl⟩
  · cases h
  · cases h with
    | stepExp_SUB_refl => exact .inl rfl
    | stepExp_SUB_ctx1 h => cases h
    | stepExp_SUB_ctx2 | stepExp_SUB_ctx3 => exact .inr ⟨_, _, rfl⟩

/-- What the instance of the body for the value `c` evaluates to. -/
theorem body_inst {s : Subst} (hb : Body x e) (hc : (x, c) ∈ s.exp) (hu : ∀ c', (x, c') ∈ s.exp → c' = c)
    (h : SubstR Fresh (.exp s e r)) (hd : isData c = true) (hr : EvN Fresh Bi S n r w) : SubV (strip c) w := by
  have hv : ∀ r, SubstR Fresh (.exp s (.var x) r) → r = c := by
    intro r h
    cases h with
    | exp_VAR_subst h _ => exact hu _ h
    | exp_VAR h => exact absurd hc (h _)
  rcases hb with rfl | ⟨t₁, t₂, rfl⟩
  · obtain rfl := hv _ h; intro _; exact hr.data hd
  · cases h with
    | exp_SUB h _ _ => obtain rfl := hv _ h; exact hr.sub_data hd

/-- The iterator, with the index of `^n` different from the iterated variable. -/
def IterOk (x : Formal.Id) : Iter → Prop
  | .sup y (.num (.nat _)) => y ≠ x
  | .sup _ _ => False
  | _ => True

theorem IterOk.sup {x y : Formal.Id} {e : Exp} (h : IterOk x (.sup y e)) : ∃ n, e = .num (.nat n) := by
  unfold IterOk at h
  split at h
  · rename_i hq; cases hq; exact ⟨_, rfl⟩
  · exact h.elim
  · rename_i hq; exact absurd rfl (hq _ _)

/-- Shape of an iteration over a value of shape `c`. -/
def IterV : Iter → Exp → Exp → Prop
  | .quest, c, w => (c = .opt none ∧ w = .opt none) ∨ ∃ a b, c = .opt (some a) ∧ w = .opt (some b) ∧ SubV a b
  | .sup _ (.num (.nat n)), c, w => ∃ cs ws, c = .list cs ∧ w = .list ws ∧ List.Forall₂ SubV cs ws ∧ cs.length = n
  | .plus, c, w => ∃ cs ws, c = .list cs ∧ w = .list ws ∧ List.Forall₂ SubV cs ws ∧ cs ≠ []
  | _, c, w => ∃ cs ws, c = .list cs ∧ w = .list ws ∧ List.Forall₂ SubV cs ws

theorem one_all2 {α β : Type} {R : α → β → Prop} {a : α} {b : List β} (hl : [a].length = b.length)
    (h : All2 R [a] b) : ∃ b', b = [b'] ∧ R a b' := by
  obtain ⟨b', rfl⟩ := List.length_eq_one_iff.mp hl.symm
  exact ⟨b', rfl, h 0 (by simp) (by simp)⟩

theorem transpose_one {α : Type} {n : ℕ} {l : List α} {cols : List (List α)} (h : transposeN n [l] = some cols) :
    l.length = n ∧ cols.length = n ∧ ∀ i (hi : i < cols.length) (hi' : i < l.length), cols[i] = [l[i]] := by
  unfold transposeN at h
  split at h
  · rename_i hl
    simp at hl h
    subst h
    refine ⟨hl, by simp, fun i hi hi' => ?_⟩
    simp [List.getElem?_eq_getElem hi']
  · cases h

theorem EvN.iter (h : EvN Fresh Bi S n (.iter e it [.mk x t e₀]) w) (hb : Body x e) (hit : IterOk x it)
    (hd : isData e₀ = true) : IterV it (strip e₀) w := by
  generalize he : Exp.iter e it [.mk x t e₀] = e₁ at h
  refine EvN.induct (P := fun e₁ _ => ∀ e it t e₀, Exp.iter e it [.mk x t e₀] = e₁ → Body x e → IterOk x it →
    isData e₀ = true → IterV it (strip e₀) w) ?_ ?_ h e it t e₀ he hb hit hd
  · rintro _ n hv - e it t e₀ rfl; cases hv
  · rintro _ e' n hs h ih e it t e₀ rfl hb hit hd
    cases hs with
    | stepExp_ITER_QUEST_none hl hp ht =>
      obtain ⟨o, rfl, ho⟩ := one_all2 hl hp
      simp only [ExpPull.e] at ho; subst ho
      cases o with
      | none => exact .inl ⟨rfl, h.opt_none⟩
      | some c => simp [transposeOpt] at ht
    | stepExp_ITER_QUEST_some hl hp ht hs =>
      obtain ⟨o, rfl, ho⟩ := one_all2 hl hp
      simp only [ExpPull.e] at ho; subst ho
      cases o with
      | none => simp [transposeOpt] at ht
      | some c =>
        simp [transposeOpt] at ht; subst ht
        obtain ⟨w', rfl, hw⟩ := h.opt_some
        refine .inr ⟨strip c, w', rfl, rfl, ?_⟩
        exact body_inst hb (c := c) (by simp [ExpPull.x]) (by simp [ExpPull.x]) hs (by simpa [isData] using hd) hw
    | stepExp_ITER_PLUS hl hp h₀ hn =>
      obtain ⟨l, rfl, ho⟩ := one_all2 hl hp
      simp only [ExpPull.e] at ho; subst ho
      simp at h₀; subst h₀
      obtain ⟨cs, ws, h1, h2, h3⟩ := ih _ _ _ _ rfl hb trivial hd
      refine ⟨cs, ws, h1, h2, h3, ?_⟩
      rintro rfl
      simp only [strip, stripL_eq, Exp.list.injEq, List.map_eq_nil_iff] at h1
      subst h1; simp at hn
    | stepExp_ITER_STAR hl hp h₀ hn hy hyp =>
      obtain ⟨cs, ws, h1, h2, h3, -⟩ := ih _ _ _ _ rfl hb (by simpa [IterOk, ExpPull.x] using hyp) hd
      exact ⟨cs, ws, h1, h2, h3⟩
    | @stepExp_ITER_SUP_good _ ls n' cols res _ y _ hl hp ht hr hs =>
      obtain ⟨l, rfl, ho⟩ := one_all2 hl hp
      simp only [ExpPull.e] at ho; subst ho
      obtain ⟨h1, h2, h3⟩ := transpose_one ht
      obtain ⟨ws, rfl, hw⟩ := h.list
      refine ⟨stripL l, ws, rfl, rfl, ?_, by simp [stripL_eq, h1]⟩
      rw [stripL_eq, List.forall₂_map_left_iff, List.forall₂_iff_get]
      have hlen := hw.length_eq
      refine ⟨by omega, fun i hi hi' => ?_⟩
      have hs' := hs i (by omega) (by omega)
      rw [h3 i (by omega) hi] at hs'
      have hev := (List.forall₂_iff_get.mp hw).2 i (by omega) hi'
      simp only [isData, isDataL_iff] at hd
      simp only [IterOk] at hit
      refine body_inst hb (c := l[i]) (by simp [ExpPull.x]) ?_ hs' (hd _ (List.getElem_mem _)) (by simpa using hev)
      intro c' hc'
      simp only [ExpPull.x, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
        List.nil_append, List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | ⟨h, -⟩
      · rfl
      · exact absurd h.symm hit
    | stepExp_ITER_ctx1 hs => exact ih _ _ _ _ rfl (body_step hb hs) hit hd
    | stepExp_ITER_ctx2 hs =>
      cases hs with
      | stepIter_SUP_ctx hs =>
        obtain ⟨n, rfl⟩ := hit.sup
        cases hs
    | stepExp_ITER_ctx3 hi hs =>
      have hi' := hi
      rw [List.getElem?_eq_some_iff] at hi'
      obtain ⟨hlt, -⟩ := hi'
      have := Nat.lt_one_iff.mp hlt
      subst this
      simp at hi; subst hi
      cases hs with
      | stepExppull_ctx1 => exact ih _ _ _ _ rfl hb hit hd
      | stepExppull_ctx2 hs =>
        obtain ⟨h1, h2⟩ := data_step hs hd
        rw [← h2]; exact ih _ _ _ _ rfl hb hit h1

/-- Without records, `x*` has the shape of the iterated list. -/
theorem subV_list : ∀ {cs ws : List Exp}, List.Forall₂ SubV cs ws → noStrL cs = true → ws = cs
  | [], _, .nil, _ => rfl
  | c :: cs, _, .cons h h', hn => by
    simp only [noStrL, Bool.and_eq_true] at hn
    rw [h hn.1, subV_list h' hn.2]

end

end RelEv
