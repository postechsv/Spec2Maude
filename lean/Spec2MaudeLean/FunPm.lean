import Spec2MaudeLean.FunIh

/-!
# Conditions of a constructor that cannot be met (step H7 of `PLAN.md`)

`$fzero(N)` is `POS(SUBNORM(0))`, and the case `SUBNORM` of its type asks for `0 < 2^$M(N)`, where `$M` is defined
for 32 and 64 only. `NCall`: a call at `n` that no clause of the definition covers; it never gives a value.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {n : ℕ}

abbrev aN (n : ℕ) : List Arg := [.exp (nE n)]

theorem num_ns (h : Holds Fresh Bi (.stepExp S (.num k) o)) : False := by cases h
theorem aN_ns {k : ℕ} {a : Arg} (hn : (aN n)[k]? = some a) (h : Holds Fresh Bi (.stepArg S a o)) : False := by
  match k with
  | 0 => simp at hn; subst hn; cases h <;> exact num_ns ‹_›
  | k + 1 => simp at hn

/-- The number `n` is not covered by the clauses that are tried. -/
inductive NCall (S : Store) (n : ℕ) : Exp → Prop
  | call (hx : lookupFun S f = some ⟨ps, t, cls⟩) (hne : cls ≠ []) (h : NCall S n (.match_ (aN n) cls)) : NCall S n (.call f (aN n))
  | nil : NCall S n (.match_ (aN n) [])
  | lit {l : ℕ} (hl : l ≠ n) (h : NCall S n (.match_ (aN n) cls)) : NCall S n (.match_ (aN n) (.mk [] (aN l) epr :: cls))
  | var (h : NCall S n (.call g (aN n))) : NCall S n (.match_ (aN n) (.mk [.exp N τ] [.exp (.var N)] (.mk (.call g [.exp (.var N)]) []) :: cls))
  | val (h : NCall S n b) : NCall S n (.match_ (aN n) (.mk [] (aN n) (.mk b []) :: cls))
  | dn (h : NCall S n b) : NCall S n (.match_ [] (.mk [] [] (.mk b []) :: cls))

theorem NCall.nv (h : NCall S n e) : ¬ IsVal e := by cases h <;> intro h <;> cases h

theorem last_uniq {l : List (Id × α)} (h : Last l x a) (h' : Last l x b) : a = b := by
  obtain ⟨p, q, rfl, h1⟩ := h
  obtain ⟨p', q', h2, h3⟩ := h'
  rcases List.append_eq_append_iff.mp h2 with ⟨c, rfl, h4⟩ | ⟨c, rfl, h4⟩ <;> cases c with
  | nil => simp at h4; first | exact h4.1 | exact h4.1.symm
  | cons d c =>
    simp only [List.cons_append, List.cons.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    first | exact (h1 b (by simp)).elim | exact (h3 a (by simp)).elim

theorem aN_sub {s : Subst} {as : List Arg} (hl : (aN n).length = as.length) (h : All2 (fun a b => SubstR Fresh (.arg s a b)) (aN n) as) : as = aN n := by
  match as, hl with
  | [a], _ =>
    have := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at this
    cases this with | arg_EXP h' => cases h'; rfl

theorem vN_sub {s : Subst} {as : List Arg} (hs : Last s.exp N e) (hl : [Arg.exp (.var N)].length = as.length) (h : All2 (fun a b => SubstR Fresh (.arg s a b)) [Arg.exp (.var N)] as) : as = [.exp e] := by
  match as, hl with
  | [a], _ =>
    have := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at this
    cases this with | arg_EXP h' =>
    cases h' with
    | exp_VAR_subst _ h => rw [last_uniq h hs]
    | exp_VAR h'' => obtain ⟨p, q, h1, -⟩ := hs; exact (h'' e (by rw [h1]; simp)).elim

theorem fn_app {s s' : Subst} (h : s.fun_ = []) (h' : s'.fun_ = []) : (s ++ s').fun_ = [] := by
  change s.fun_ ++ s'.fun_ = []; rw [h, h']; rfl

theorem call_sub {s : Subst} (hs : s.fun_ = []) (h : SubstR Fresh (.exp s (.call f as) e')) :
    ∃ as', e' = .call f as' ∧ as.length = as'.length ∧ All2 (fun a b => SubstR Fresh (.arg s a b)) as as' := by
  cases h with
  | exp_CALL h₁ hl h₂ =>
    rcases h₁ with ⟨h, -⟩ | ⟨-, rfl⟩
    · rw [hs] at h; simp at h
    · exact ⟨_, rfl, hl, h₂⟩

/-- Substitution keeps a stuck call. -/
theorem stk_sub (h : NCall S n e) : ∀ {s : Subst} {e'}, s.fun_ = [] → SubstR Fresh (.exp s e e') → NCall S n e' := by
  induction h with
  | call hx hne h ih =>
    intro s e' hs h'
    obtain ⟨as', rfl, hl, h2⟩ := call_sub hs h'
    rw [aN_sub hl h2]; exact .call hx hne h
  | nil =>
    intro s e' hs h'
    cases h' with | exp_MATCH hl h₁ hl' h₂ =>
    rw [aN_sub hl h₁, List.length_eq_zero_iff.mp hl'.symm]; exact .nil
  | @lit cls epr l hl' h ih =>
    intro s e' hs h'
    cases h' with | @exp_MATCH _ _ _ _ cls' hl h₁ hl' h₂ =>
    rw [aN_sub hl h₁]
    match cls', hl' with
    | c :: cls', hl' =>
      have h3 := h₂ 0 (by simp) (by simp)
      have h4 := ih (e' := .match_ (aN n) cls') hs (.exp_MATCH rfl (by rwa [aN_sub hl h₁] at h₁) (by simpa using hl') fun i a b => h₂ (i + 1) (by simpa using a) (by simpa using b))
      simp only [List.getElem_cons_zero] at h3
      cases h3 with | clause g₁ hc g₂ g₃ g₄ g₅ g₆ =>
      cases g₁
      obtain rfl := List.length_eq_zero_iff.mp g₂.symm
      rw [aN_sub g₄ g₅]; exact .lit ‹_› h4
  | @var g N τ cls h ih =>
    intro s e' hs h'
    cases h' with | @exp_MATCH _ _ _ _ cls' hl h₁ hl' h₂ =>
    rw [aN_sub hl h₁]
    match cls', hl' with
    | c :: cls', hl' =>
      have h3 := h₂ 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h3
      cases h3 with | clause g₁ hc g₂ g₃ g₄ g₅ g₆ =>
      cases g₁ with | refreshParams_cons k₁ _ kl _ k₃ =>
      obtain ⟨y, ⟨-, rfl⟩, rfl⟩ := k₁
      obtain rfl := List.length_eq_zero_iff.mp kl.symm
      cases k₃
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp g₂.symm
      have h5 := g₃ 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h5
      cases h5
      have hL : Last (s ++ (({ exp := [(N, .var y)] } : Subst) ++ {})).exp N (.var y) := ⟨s.exp, [], rfl, by simp⟩
      rw [vN_sub hL g₄ g₅]
      obtain ⟨b', rfl, g₇⟩ := prems_nil (e' := .bool true) g₆
      obtain ⟨as', rfl, a, b⟩ := call_sub (fn_app hs rfl) g₇
      rw [vN_sub hL a b]; exact .var h
  | @val b cls h ih =>
    intro s e' hs h'
    cases h' with | @exp_MATCH _ _ _ _ cls' hl h₁ hl' h₂ =>
    rw [aN_sub hl h₁]
    match cls', hl' with
    | c :: cls', hl' =>
      have h3 := h₂ 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h3
      cases h3 with | clause g₁ hc g₂ g₃ g₄ g₅ g₆ =>
      cases g₁
      obtain rfl := List.length_eq_zero_iff.mp g₂.symm
      obtain ⟨b', rfl, g₇⟩ := prems_nil (e' := .bool true) g₆
      rw [aN_sub g₄ g₅]; exact .val (ih (fn_app hs rfl) g₇)
  | @dn b cls h ih =>
    intro s e' hs h'
    cases h' with | @exp_MATCH _ _ as' _ cls' hl h₁ hl' h₂ =>
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    match cls', hl' with
    | c :: cls', hl' =>
      have h3 := h₂ 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h3
      cases h3 with | clause g₁ hc g₂ g₃ g₄ g₅ g₆ =>
      cases g₁
      obtain rfl := List.length_eq_zero_iff.mp g₂.symm
      obtain rfl := List.length_eq_zero_iff.mp g₄.symm
      obtain ⟨b', rfl, g₇⟩ := prems_nil (e' := .bool true) g₆
      exact .dn (ih (fn_app hs rfl) g₇)

theorem clause_ns {l : ℕ} {qs : List Param} (h : Holds Fresh Bi (.stepClause S (.mk qs (aN l) epr) (some c'))) :
    ∃ k q q', qs[k]? = some q ∧ Holds Fresh Bi (.stepParam S q (some q')) ∧ c' = .mk (qs.set k q') (aN l) epr := by
  generalize hA : aN l = as at h
  cases h with
  | stepClause_CLAUSE_ctx1 hn h => exact ⟨_, _, _, hn, h, rfl⟩
  | stepClause_CLAUSE_ctx2 hn h => subst hA; exact (aN_ns hn h).elim
  | _ => simp at hA

/-- What the comparison of `n` with a number gives. -/
def NuR (n l : ℕ) (r : Option (List α)) : Prop := (l = n ∧ r = some []) ∨ (l ≠ n ∧ r = none)

def NuJ (n : ℕ) : J → Prop
  | .stepArgmatch _ qs ams s qs' r => ∀ p, ams = [(.exp (nE n), .exp p)] →
      (qs = [] → (∀ l : ℕ, p = nE l → NuR n l r ∧ s = {} ∧ qs' = []) ∧ ∀ N, p ≠ .var N) ∧
      ∀ N τ, qs = [.exp N τ] → p = .var N → r = some [] ∧ s = { exp := [(N, nE n)] } ∧ qs' = []
  | .stepArgmatchPlain _ ams r => ∀ p, ams = [(.exp (nE n), .exp p)] → (∀ l : ℕ, p = nE l → NuR n l r) ∧ ∀ N, p ≠ .var N
  | .stepExpmatch _ qs ams s qs' r => ∀ p, ams = [(nE n, p)] →
      (qs = [] → (∀ l : ℕ, p = nE l → NuR n l r ∧ s = {} ∧ qs' = []) ∧ ∀ N, p ≠ .var N) ∧ ∀ N, p ≠ .var N
  | .stepExpmatchPlain _ ams r => ∀ p, ams = [(nE n, p)] → (∀ l : ℕ, p = nE l → NuR n l r) ∧ ∀ N, p ≠ .var N
  | _ => True

theorem sing_mid {l₁ l₂ : List α} {a b : α} (h : l₁ ++ a :: l₂ = [b]) : l₁ = [] ∧ a = b ∧ l₂ = [] := by
  match l₁, h with
  | [], h => simp at h; exact ⟨rfl, h⟩
  | _ :: _, h => simp at h

theorem sing_mid' {l₁ l l₂ : List α} {b : α} (h : l₁ ++ l ++ l₂ = [b]) : l = [] ∨ (l₁ = [] ∧ l = [b] ∧ l₂ = []) := by
  match l₁, l, h with
  | _, [], _ => exact .inl rfl
  | [], _ :: _, h => simp at h; exact .inr ⟨rfl, by simp [h], h.2.2⟩
  | _ :: _, _ :: _, h => simp at h

theorem nuJ {j : J} (h : Holds Fresh Bi j) : NuJ n j := by
  induction h
  case stepArgmatch_plain h ih =>
    intro p hp
    obtain ⟨a, b⟩ := ih p hp
    exact ⟨fun hq => ⟨fun l hl => ⟨a l hl, rfl, hq⟩, b⟩, fun N _ _ h => (b N h).elim⟩
  case stepArgmatch_plain_fail h ih =>
    intro p hp
    obtain ⟨a, b⟩ := ih p hp
    exact ⟨fun hq => ⟨fun l hl => ⟨a l hl, rfl, rfl⟩, b⟩, fun N _ _ h => (b N h).elim⟩
  case stepArgmatch_ctx h hfr hl h₁ hl' h₂ h₃ ih =>
    intro p hp
    obtain ⟨rfl, rfl, rfl⟩ := sing_mid hp
    obtain rfl := List.length_eq_zero_iff.mp hl'.symm
    obtain ⟨a, b⟩ := ih p rfl
    refine ⟨fun hq => ?_, fun N τ hq hp' => ?_⟩
    · simp only [List.append_eq_nil_iff] at hq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      refine ⟨fun l hl => ?_, (a rfl).2⟩
      obtain ⟨c, d, e⟩ := (a rfl).1 l hl
      exact ⟨by simpa using c, d, by simpa using e⟩
    · rcases sing_mid' hq with h | ⟨rfl, h, rfl⟩
      · exact ((a h).2 N hp').elim
      · obtain rfl := List.length_eq_zero_iff.mp hl.symm
        obtain ⟨c, d, e⟩ := b N τ h hp'
        exact ⟨by simpa using c, d, by simpa using e⟩
  case stepArgmatch_ctx_fail h ih =>
    intro p hp
    obtain ⟨rfl, rfl, rfl⟩ := sing_mid hp
    obtain ⟨a, b⟩ := ih p rfl
    refine ⟨fun hq => ?_, fun N τ hq hp' => ?_⟩
    · simp only [List.append_eq_nil_iff] at hq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
      exact a rfl
    · rcases sing_mid' hq with h | ⟨rfl, h, rfl⟩
      exacts [((a h).2 N hp').elim, b N τ h hp']
  case stepArgmatch_EXP x t e =>
    intro p hp; cases hp
    exact ⟨fun h => by simp at h, fun N τ h h' => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
  case stepArgmatch_EXP_exp h ih =>
    intro p hp; cases hp
    obtain ⟨a, b⟩ := ih _ rfl
    refine ⟨fun hq => ⟨fun l hl => ?_, b⟩, fun N _ _ h => (b N h).elim⟩
    obtain ⟨c, d⟩ := (a hq).1 l hl
    exact ⟨c.imp (fun h => ⟨h.1, by simpa using h.2⟩) fun h => by simp at h, d⟩
  case stepArgmatch_EXP_fail h ih =>
    intro p hp; cases hp
    obtain ⟨a, b⟩ := ih _ rfl
    refine ⟨fun hq => ⟨fun l hl => ?_, b⟩, fun N _ _ h => (b N h).elim⟩
    obtain ⟨c, d⟩ := (a hq).1 l hl
    exact ⟨c.imp (fun h => by simp at h) fun h => ⟨h.1, rfl⟩, d⟩
  case stepArgmatchPlain_ctx1 h _ => intro p hp; cases hp; cases h; exact (num_ns ‹_›).elim
  case stepArgmatchPlain_ctx_fail1 h _ => intro p hp; cases hp; cases h; exact (num_ns ‹_›).elim
  case stepArgmatchPlain_ctx2 h _ =>
    intro p hp; cases hp; cases h with | stepArg_EXP_ctx h =>
    exact ⟨fun l hl => by subst hl; exact (num_ns h).elim, fun N hN => by subst hN; cases h⟩
  case stepArgmatchPlain_ctx_fail2 h _ =>
    intro p hp; cases hp; cases h with | stepArg_EXP_ctx_fail h =>
    exact ⟨fun l hl => by subst hl; exact (num_ns h).elim, fun N hN => by subst hN; cases h⟩
  case stepExpmatch_plain h ih =>
    intro p hp
    obtain ⟨a, b⟩ := ih p hp
    exact ⟨fun hq => ⟨fun l hl => ⟨a l hl, rfl, hq⟩, b⟩, b⟩
  case stepExpmatch_plain_fail h ih =>
    intro p hp
    obtain ⟨a, b⟩ := ih p hp
    exact ⟨fun hq => ⟨fun l hl => ⟨a l hl, rfl, rfl⟩, b⟩, b⟩
  case stepExpmatch_ctx h hfr hl h₁ hl' h₂ h₃ ih =>
    intro p hp
    obtain ⟨rfl, rfl, rfl⟩ := sing_mid hp
    obtain rfl := List.length_eq_zero_iff.mp hl'.symm
    obtain ⟨a, b⟩ := ih p rfl
    refine ⟨fun hq => ?_, b⟩
    · simp only [List.append_eq_nil_iff] at hq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      refine ⟨fun l hl => ?_, (a rfl).2⟩
      obtain ⟨c, d, e⟩ := (a rfl).1 l hl
      exact ⟨by simpa using c, d, by simpa using e⟩
  case stepExpmatch_ctx_fail h ih =>
    intro p hp
    obtain ⟨rfl, rfl, rfl⟩ := sing_mid hp
    obtain ⟨a, b⟩ := ih p rfl
    refine ⟨fun hq => ?_, b⟩
    · simp only [List.append_eq_nil_iff] at hq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
      exact a rfl
  case stepExpmatchPlain_ctx1 h _ => intro p hp; cases hp; exact (num_ns h).elim
  case stepExpmatchPlain_ctx_fail1 h _ => intro p hp; cases hp; exact (num_ns h).elim
  case stepExpmatchPlain_ctx2 h _ =>
    intro p hp; cases hp
    exact ⟨fun l hl => by subst hl; exact (num_ns h).elim, fun N hN => by subst hN; cases h⟩
  case stepExpmatchPlain_ctx_fail2 h _ =>
    intro p hp; cases hp
    exact ⟨fun l hl => by subst hl; exact (num_ns h).elim, fun N hN => by subst hN; cases h⟩
  case stepExpmatchPlain_eq hv₁ hv₂ h =>
    intro p hp; cases hp
    exact ⟨fun l hl => by subst hl; cases h; exact .inl ⟨rfl, rfl⟩, fun N hN => by subst hN; cases hv₂⟩
  case stepExpmatchPlain_neq hv₁ hv₂ h =>
    intro p hp; cases hp
    exact ⟨fun l hl => by subst hl; exact .inr ⟨fun hl => h (hl ▸ .num _), rfl⟩, fun N hN => by subst hN; cases hv₂⟩
  all_goals first
    | exact trivial
    | (intro p hp; cases hp; done)
    | (intro p hp; cases hp; exact ⟨fun l hl => (by cases hl), fun N hN => (by cases hN)⟩)
    | (intro p hp; cases hp; exact ⟨fun _ => ⟨fun l hl => (by cases hl), fun N hN => (by cases hN)⟩, fun N hN => by cases hN⟩)

/-- Nothing but a comparison of two numbers. -/
theorem am_num {l : ℕ} (h : Holds Fresh Bi (.stepArgmatch S [] ((aN n).zip (aN l)) s qs' r)) : NuR n l r ∧ s = {} ∧ qs' = [] :=
  (((nuJ h) _ rfl).1 rfl).1 l rfl
theorem am_var (h : Holds Fresh Bi (.stepArgmatch S [.exp N τ] ((aN n).zip [.exp (.var N)]) s qs' r)) : r = some [] ∧ s = { exp := [(N, nE n)] } ∧ qs' = [] :=
  ((nuJ h) _ rfl).2 N τ rfl rfl

theorem val_num (h : IsVal v) (hr : Holds Fresh Bi (.reduceExp S v (some (.num k)))) : v = .num k := by
  have h1 : Den Fresh Bi S [] (fun _ _ => False) v (.num k) := den_reduce hr _ _ rfl .num
  have h2 := h1.data_eq (isVal_data h)
  cases h with
  | opt v hv => cases v <;> simp [strip] at h2
  | _ => simp [strip] at h2 <;> exact h2 ▸ rfl

theorem num_red {o : Exp} (h : Holds Fresh Bi (.reduceExp S (.num k) (some o))) : o = .num k := by
  cases h with
  | reduceExp_refl => rfl
  | reduceExp_step h _ => exact (num_ns h).elim

theorem redA (h : Holds Fresh Bi (.reduceArg S a (some b))) : ∀ e, a = .exp e → ∃ v, b = .exp v ∧ Holds Fresh Bi (.reduceExp S e (some v)) := by
  generalize hj : J.reduceArg S a (some b) = j at h
  induction h generalizing a with
  | reduceArg_refl => cases hj; exact fun e h => ⟨e, h, .reduceExp_refl⟩
  | reduceArg_step h _ _ ih =>
    cases hj; rintro e rfl
    cases h with | stepArg_EXP_ctx h => obtain ⟨v, h1, h2⟩ := ih rfl _ rfl; exact ⟨v, h1, .reduceExp_step h h2⟩
  | _ => cases hj

/-- A guess for the only parameter that agrees with `n` is `n`. -/
theorem guess_n {s : Subst} {as bs bs' : List Arg} (hv : ∀ x e, (x, e) ∈ s.exp → IsVal e) (hl : [Arg.exp (.var N)].length = as.length)
    (h₂ : All2 (fun a b => SubstR Fresh (.arg s a b)) [Arg.exp (.var N)] as) (hb : bs.length = (aN n).length ∧ bs'.length = as.length)
    (hra : All2 (fun a b => Holds Fresh Bi (.reduceArg S a (some b))) (aN n) bs) (hra' : All2 (fun a b => Holds Fresh Bi (.reduceArg S a (some b))) as bs')
    (hm : All2 SameArg bs bs') : as = aN n ∧ Last s.exp N (nE n) := by
  match as, bs, bs', hl, hb with
  | [a], [b], [b'], _, _ =>
    have g1 := h₂ 0 (by simp) (by simp); have g2 := hra 0 (by simp) (by simp); have g3 := hra' 0 (by simp) (by simp); have g4 := hm 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at g1 g2 g3 g4
    cases g1 with | arg_EXP g1 =>
    obtain ⟨v, rfl, h1⟩ := redA g2 _ rfl
    obtain ⟨v', rfl, h2⟩ := redA g3 _ rfl
    obtain rfl := num_red h1
    obtain ⟨-, k1, k2⟩ := g4
    cases k2
    cases g1 with
    | exp_VAR_subst h h' => obtain rfl := val_num (hv _ _ h) h2; exact ⟨rfl, h'⟩
    | exp_VAR h => cases h2 with | reduceExp_step h _ => cases h

/-- A step keeps a stuck call. -/
theorem ncall_step (h : NCall S n e) : ∀ {e'}, Holds Fresh Bi (.stepExp S e (some e')) → NCall S n e' := by
  induction h with
  | call hx hne h ih =>
    intro e' h'
    generalize hA : aN n = as at h'
    cases h' with
    | stepExp_CALL_apply hx' => subst hA; rw [hx] at hx'; cases hx'; exact h
    | stepExp_CALL_builtin hx' => rw [hx] at hx'; cases hx'; exact (hne rfl).elim
    | stepExp_CALL_ctx hn h => subst hA; exact (aN_ns hn h).elim
  | nil =>
    intro e' h'
    generalize hA : aN n = as at h'
    cases h' with
    | stepExp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | stepExp_MATCH_ctx2 hn => simp at hn
  | @lit cls epr l hl h ih =>
    intro e' h'
    generalize hA : aN n = as at h'
    generalize hB : aN l = ps at h'
    cases h' with
    | stepExp_MATCH_match _ h₁ => subst hA hB; exact ((am_num h₁).1.elim (fun h => hl h.1) fun h => by cases h.2).elim
    | stepExp_MATCH_match_fail => subst hA; exact h
    | stepExp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepExp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | @stepExp_MATCH_ctx2 _ _ _ _ _ k hn h' =>
      subst hA
      match k with
      | 0 =>
        simp at hn; subst hn hB
        obtain ⟨k, q, q', h1, -⟩ := clause_ns h'
        simp at h1
      | k + 1 => simp only [List.getElem?_cons_succ] at hn; subst hB; exact .lit hl (ih (.stepExp_MATCH_ctx2 hn h'))
    | _ => simp at hA
  | @var g N τ cls h ih =>
    intro e' h'
    generalize hA : aN n = as at h'
    cases h' with
    | stepExp_MATCH_match _ h₁ h₂ =>
      subst hA
      obtain ⟨h3, rfl, rfl⟩ := am_var h₁
      cases h3
      obtain ⟨b', rfl, h4⟩ := prems_nil (e' := .bool true) h₂
      obtain ⟨as', rfl, a, b⟩ := call_sub rfl h4
      rw [vN_sub (e := nE n) ⟨[], [], rfl, by simp⟩ a b]
      exact .dn h
    | stepExp_MATCH_match_fail _ h₁ => subst hA; cases (am_var h₁).1
    | stepExp_MATCH_guess h₁ hv hn' ht hd hl h₂ h₃ hb hra hra' hm hprs hne =>
      subst hA
      obtain ⟨rfl, hL⟩ := guess_n (fun x e h => (hv x e h).1) hl h₂ hb hra hra' hm
      obtain ⟨b', h3, h4⟩ := prems_nil (e' := .bool true) h₃
      cases h3
      obtain ⟨as', rfl, a, b⟩ := call_sub (List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, y⟩ h => by obtain ⟨_, _, h⟩ := hd.2.1 x y h; simp at h) h4
      rw [vN_sub hL a b]
      exact .val h
    | stepExp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | @stepExp_MATCH_ctx2 _ _ _ _ _ k hn h' =>
      subst hA
      match k with
      | 0 =>
        simp at hn; subst hn
        cases h' with
        | @stepClause_CLAUSE_ctx1 _ _ _ _ _ _ k hn h' =>
          match k with
          | 0 => simp at hn; subst hn; cases h' with | stepParam_EXP_ctx h' => exact .var h
          | k + 1 => simp at hn
        | @stepClause_CLAUSE_ctx2 _ _ _ _ _ _ k hn h' =>
          match k with
          | 0 => simp at hn; subst hn; cases h' with | stepArg_EXP_ctx h' => cases h'
          | k + 1 => simp at hn
      | k + 1 => exact .var h
  | @val b cls h ih =>
    intro e' h'
    generalize hA : aN n = as at h'
    generalize hB : aN n = ps at h'
    cases h' with
    | stepExp_MATCH_match _ h₁ h₂ =>
      subst hA hB
      obtain ⟨h3, rfl, rfl⟩ := am_num h₁
      obtain ⟨-, h3⟩ | ⟨h3, -⟩ := h3
      swap; · exact (h3 rfl).elim
      cases h3
      obtain ⟨b', rfl, h3⟩ := prems_nil (e' := .bool true) h₂
      exact .dn (stk_sub h rfl h3)
    | stepExp_MATCH_match_fail _ h₁ => subst hA hB; exact ((am_num h₁).1.elim (fun h => by cases h.2) fun h => h.1 rfl).elim
    | stepExp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepExp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | @stepExp_MATCH_ctx2 _ _ _ _ _ k hn h' =>
      subst hA
      match k with
      | 0 =>
        simp at hn; subst hn
        obtain ⟨k, q, q', h1, -⟩ := clause_ns h'
        simp at h1
      | k + 1 => exact .val h
    | _ => simp at hA
  | @dn b cls h ih =>
    intro e' h'
    cases h' with
    | stepExp_MATCH_match _ h₁ => exact (no_nil_match h₁ rfl).elim
    | stepExp_MATCH_match_fail _ h₁ => exact (no_nil_match h₁ rfl).elim
    | stepExp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepExp_MATCH_true => exact h
    | stepExp_MATCH_ctx1 hn h => simp at hn
    | @stepExp_MATCH_ctx2 _ _ _ _ _ k hn h' =>
      match k with
      | 0 =>
        simp at hn; subst hn
        cases h' with
        | stepClause_CLAUSE_ctx1 hn => simp at hn
        | stepClause_CLAUSE_ctx2 hn => simp at hn
      | k + 1 => exact .dn h

/-! ## Conditions that stay stuck -/

/-- A stuck call where the condition needs its value. -/
inductive StC (S : Store) (n : ℕ) : Exp → Prop
  | st (h : NCall S n e) : StC S n e
  | binl (h : StC S n a) : StC S n (.bin op a b)
  | binr (h : StC S n b) : StC S n (.bin op a b)
  | cmpl (h : StC S n a) : StC S n (.cmp op a b)
  | cmpr (h : StC S n b) : StC S n (.cmp op a b)
  | cvt (h : StC S n a) : StC S n (.cvt a t t')

theorem StC.nv (h : StC S n e) : ¬ IsVal e := by
  cases h with
  | st h => exact h.nv
  | _ => intro h; cases h

theorem stc_sub (h : StC S n e) : ∀ {s : Subst} {e'}, s.fun_ = [] → SubstR Fresh (.exp s e e') → StC S n e' := by
  induction h with
  | st h => exact fun hs h' => .st (stk_sub h hs h')
  | binl _ ih => intro s e' hs h'; cases h' with | exp_BIN h₁ h₂ => exact .binl (ih hs h₁)
  | binr _ ih => intro s e' hs h'; cases h' with | exp_BIN h₁ h₂ => exact .binr (ih hs h₂)
  | cmpl _ ih => intro s e' hs h'; cases h' with | exp_CMP h₁ h₂ => exact .cmpl (ih hs h₁)
  | cmpr _ ih => intro s e' hs h'; cases h' with | exp_CMP h₁ h₂ => exact .cmpr (ih hs h₂)
  | cvt _ ih => intro s e' hs h'; cases h' with | exp_CVT h => exact .cvt (ih hs h)

theorem stc_step (h : StC S n e) : ∀ {e'}, Holds Fresh Bi (.stepExp S e (some e')) → StC S n e' := by
  induction h with
  | st h => exact fun h' => .st (ncall_step h h')
  | binl h ih =>
    intro e' h'
    cases h' with
    | stepExp_BIN_BOOL => exact (h.nv (.bool _)).elim
    | stepExp_BIN_NUM => exact (h.nv (.num _)).elim
    | stepExp_BIN_ctx1 h' => exact .binl (ih h')
    | stepExp_BIN_ctx2 h' => exact .binl h
  | binr h ih =>
    intro e' h'
    cases h' with
    | stepExp_BIN_BOOL => exact (h.nv (.bool _)).elim
    | stepExp_BIN_NUM => exact (h.nv (.num _)).elim
    | stepExp_BIN_ctx1 h' => exact .binr h
    | stepExp_BIN_ctx2 h' => exact .binr (ih h')
  | cmpl h ih =>
    intro e' h'
    cases h' with
    | stepExp_CMP_ctx1 h' => exact .cmpl (ih h')
    | stepExp_CMP_ctx2 h' => exact .cmpl h
    | stepExp_CMP_NUM => exact (h.nv (.num _)).elim
    | _ => exact (h.nv ‹_›).elim
  | cmpr h ih =>
    intro e' h'
    cases h' with
    | stepExp_CMP_ctx1 h' => exact .cmpr h
    | stepExp_CMP_ctx2 h' => exact .cmpr (ih h')
    | stepExp_CMP_NUM => exact (h.nv (.num _)).elim
    | _ => exact (h.nv ‹_›).elim
  | cvt h ih =>
    intro e' h'
    cases h' with
    | stepExp_CVT_NUM_good => exact (h.nv (.num _)).elim
    | stepExp_CVT_ctx h' => exact .cvt (ih h')

/-- The condition of the case, where the call has the parameter `N` of the type. -/
inductive PreC (S : Store) (n : ℕ) (N : Id) : Exp → Prop
  | st (h : NCall S n (.call f (aN n))) : PreC S n N (.call f [.exp (.var N)])
  | binl (h : PreC S n N a) : PreC S n N (.bin op a b)
  | binr (h : PreC S n N b) : PreC S n N (.bin op a b)
  | cmpl (h : PreC S n N a) : PreC S n N (.cmp op a b)
  | cmpr (h : PreC S n N b) : PreC S n N (.cmp op a b)
  | cvt (h : PreC S n N a) : PreC S n N (.cvt a t t')

theorem pre_sub (h : PreC S n N e) : ∀ {s : Subst} {e'}, s.fun_ = [] → Last s.exp N (nE n) → SubstR Fresh (.exp s e e') → StC S n e' := by
  induction h with
  | st h =>
    intro s e' hs hL h'
    obtain ⟨as', rfl, a, b⟩ := call_sub hs h'
    rw [vN_sub hL a b]; exact .st h
  | binl _ ih => intro s e' hs hL h'; cases h' with | exp_BIN h₁ h₂ => exact .binl (ih hs hL h₁)
  | binr _ ih => intro s e' hs hL h'; cases h' with | exp_BIN h₁ h₂ => exact .binr (ih hs hL h₂)
  | cmpl _ ih => intro s e' hs hL h'; cases h' with | exp_CMP h₁ h₂ => exact .cmpl (ih hs hL h₁)
  | cmpr _ ih => intro s e' hs hL h'; cases h' with | exp_CMP h₁ h₂ => exact .cmpr (ih hs hL h₂)
  | cvt _ ih => intro s e' hs hL h'; cases h' with | exp_CVT h => exact .cvt (ih hs hL h)

/-- Premises whose condition is stuck. -/
def QSt (S : Store) (n : ℕ) (qp : QuantPrems) : Prop := ∃ qs c, qp = .mk qs [.if_ c] ∧ StC S n c

theorem if_sub1 {s s' : Subst} {c : Exp} {prs prs' : List Prem} (h : SubstR Fresh (.refreshPrems [.if_ c] prs s')) (hl : prs.length = prs'.length)
    (h' : All2 (fun a b => SubstR Fresh (.prem s a b)) prs prs') : s' = {} ∧ ∃ c', prs' = [.if_ c'] ∧ SubstR Fresh (.exp s c c') := by
  obtain ⟨rfl, rfl⟩ := refreshIf_inv (cs := [c]) (by simp) h
  obtain ⟨cs', rfl, h1, h2⟩ := ifs_inv (cs := [c]) hl h'
  match cs', h1 with
  | [c'], _ => exact ⟨rfl, c', rfl, by simpa using h2 0 (by simp) (by simp)⟩

def qsOf : QuantPrems → List Param | .mk qs _ => qs

/-- A step does not meet the condition. -/
theorem qst_step (h : QSt S n qp) (hq : ∀ q ∈ qsOf qp, isExpParam q = true) (h' : Holds Fresh Bi (.stepQuantprems S qp (some qp'))) : QSt S n qp' ∧ ∀ q ∈ qsOf qp', isExpParam q = true := by
  obtain ⟨qs, c, rfl, hc⟩ := h
  cases h' with
  | stepQuantprems_guess _ hv hn hd h₂ hl h₃ =>
    obtain ⟨rfl, c', rfl, h4⟩ := if_sub1 h₂ hl h₃
    refine ⟨⟨_, _, rfl, stc_sub hc (List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, y⟩ h => ?_) h4⟩, by simp [qsOf]⟩
    obtain ⟨_, _, h⟩ := hd.2.1 x y h
    simpa [isExpParam] using hq _ h
  | stepQuantprems_ctx h =>
    obtain ⟨-, h1 | h1 | ⟨e, e', h1, rfl, h2⟩⟩ := prem_step h rfl (.inr ⟨c, rfl⟩) _ rfl
    · cases h1.1; exact (hc.nv (.bool _)).elim
    · cases h1.1
    · cases h1; exact ⟨⟨_, _, rfl, stc_step hc h2⟩, hq⟩

/-! ## The type of the constructor -/

/-- The case `m` of the type `x(N)` has a condition that is stuck at `n`. -/
structure NoTy (S : Store) (n : ℕ) (x : Id) (m : Mixop) (N : Id) (tcs : List TypCase) : Prop where
  hx : ∃ τ τ', lookupTyp S x = some ⟨[.exp N τ], [.mk [.exp N τ'] [.exp (.var N)] (.variant tcs)]⟩
  hc : ∀ tp, .mk m tp ∈ tcs → ∃ bs qs c, tp = .mk (.tup bs) (.mk qs [.if_ c]) ∧ N ∉ bs.map (·.x) ∧ N ∉ nm qs ∧
    (∀ q ∈ qs, isExpParam q = true) ∧ PreC S n N c

/-- The case after the parameter is replaced. -/
def NoCs (S : Store) (n : ℕ) (m : Mixop) (tcs : List TypCase) : Prop :=
  ∀ tp, .mk m tp ∈ tcs → ∃ t qs c, tp = .mk t (.mk qs [.if_ c]) ∧ (∀ q ∈ qs, isExpParam q = true) ∧ StC S n c

inductive TSt (S : Store) (n : ℕ) (x : Id) (m : Mixop) (N : Id) (tcs : List TypCase) : Typ → Prop
  | var : TSt S n x m N tcs (.var x (aN n))
  | mt : TSt S n x m N tcs (.match_ x (aN n) [.mk [.exp N τ] [.exp (.var N)] (.variant tcs)])
  | gd (h : NoCs S n m tcs') : TSt S n x m N tcs (.match_ x (aN n) [.mk [] (aN n) (.variant tcs')])
  | dn (h : NoCs S n m tcs') : TSt S n x m N tcs (.match_ x [] (.mk [] [] (.variant tcs') :: rest))

theorem refB_names : ∀ {bs bs' : List TypBind} {s : Subst}, SubstR Fresh (.refreshTypbinds bs bs' s) → s.fun_ = [] ∧ ∀ y e, (y, e) ∈ s.exp → y ∈ bs.map (·.x)
  | [], _, _, h => by cases h; exact ⟨rfl, fun _ _ h => by simp at h⟩
  | b :: bs, _, _, h => by
    cases h with
    | refreshTypbinds_cons h₁ hl h₂ h₃ =>
      rename_i ubs _ _
      obtain ⟨a, c⟩ := refB_names h₃
      cases b with | mk z t =>
      obtain ⟨z', ⟨-, rfl⟩, rfl⟩ := h₁
      have hn : ubs.map (·.x) = bs.map (·.x) := by
        refine List.ext_getElem (by simp [hl]) fun i i₁ i₂ => ?_
        simp only [List.length_map] at i₁ i₂
        have := h₂ i i₂ i₁
        simp only [List.getElem_map]
        generalize bs[i] = u at *; generalize ubs[i] = w at *
        cases this; rfl
      refine ⟨fn_app rfl a, fun y e h => ?_⟩
      rcases List.mem_append.mp (show (y, e) ∈ [(z, Exp.var z')] ++ _ from h) with h | h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h; simp [h.1, TypBind.x]
      · rw [List.map_cons, ← hn]; exact .tail _ (hn ▸ c y e h)
termination_by bs => bs.length

theorem last_app {l l' : List (Id × α)} (h : Last l x a) (h' : ∀ b, (x, b) ∉ l') : Last (l ++ l') x a := by
  obtain ⟨p, q, rfl, h1⟩ := h
  exact ⟨p, q ++ l', by simp, fun b hb => (List.mem_append.mp hb).elim (h1 b) (h' b)⟩

theorem bdc_of {s : Subst} (h : NoTy S n x m N tcs) (hs : s.fun_ = []) (hL : Last s.exp N (nE n)) (h' : SubstR Fresh (.deftyp s (.variant tcs) dt)) :
    ∃ tcs', dt = .variant tcs' ∧ NoCs S n m tcs' := by
  cases h' with
  | deftyp_VARIANT hl h₁ =>
    refine ⟨_, rfl, fun tp hm => ?_⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have h2 := h₁ i (by omega) hi
    have hm' := List.getElem_mem (l := tcs) (n := i) (by omega)
    rw [he] at h2
    generalize tcs[i] = tc at h2 hm'
    cases h2 with | typcase h2 =>
    obtain ⟨bs, qs, c, rfl, n1, n2, hq, hp⟩ := h.hc _ hm'
    cases h2 with | typprems k₁ k₂ kc k₃ k₄ kl k₅ kl' k₆ =>
    cases k₁ with | refreshTyp_TUP k₁ =>
    obtain ⟨f1, f2⟩ := refB_names k₁
    obtain ⟨g1, g2, g3, rfl⟩ := refresh_nm hq k₂
    obtain ⟨g4, -⟩ := params_exp g1 kl k₅
    obtain ⟨rfl, c', rfl, k⟩ := if_sub1 k₃ kl' k₆
    refine ⟨_, _, _, rfl, g4, pre_sub hp (fn_app (fn_app hs f1) rfl) (last_app (last_app hL fun b hb => n1 (f2 _ _ hb)) fun b hb => n2 ?_) k⟩
    exact (List.of_mem_zip hb).1

theorem refT_fun {s : Subst} (h : SubstR Fresh (.refreshTyp t t' s)) : s.fun_ = [] := by
  cases h with
  | refreshTyp_TUP h => exact (refB_names h).1
  | _ => rfl

theorem nocs_sub {s : Subst} (h : NoCs S n m tcs) (hs : s.fun_ = []) (h' : SubstR Fresh (.deftyp s (.variant tcs) dt)) :
    ∃ tcs', dt = .variant tcs' ∧ NoCs S n m tcs' := by
  cases h' with
  | deftyp_VARIANT hl h₁ =>
    refine ⟨_, rfl, fun tp hm => ?_⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have h2 := h₁ i (by omega) hi
    have hm' := List.getElem_mem (l := tcs) (n := i) (by omega)
    rw [he] at h2
    generalize tcs[i] = tc at h2 hm'
    cases h2 with | typcase h2 =>
    obtain ⟨t, qs, c, rfl, hq, hp⟩ := h _ hm'
    cases h2 with | typprems k₁ k₂ kc k₃ k₄ kl k₅ kl' k₆ =>
    obtain ⟨g1, g2, g3, rfl⟩ := refresh_nm hq k₂
    obtain ⟨g4, -⟩ := params_exp g1 kl k₅
    obtain ⟨rfl, c', rfl, k⟩ := if_sub1 k₃ kl' k₆
    exact ⟨_, _, _, rfl, g4, stc_sub hp (fn_app (fn_app hs (refT_fun k₁)) rfl) k⟩

theorem tst_step (hB : NoTy S n x m N tcs) (h : TSt S n x m N tcs t) (h' : Holds Fresh Bi (.stepTyp S t (some t'))) : TSt S n x m N tcs t' := by
  cases h with
  | var =>
    generalize hA : aN n = as at h'
    cases h' with
    | stepTyp_VAR_apply h =>
      subst hA; obtain ⟨τ, τ', hx⟩ := hB.hx
      rw [hx] at h; cases h; exact .mt
    | stepTyp_VAR_ctx hn h => subst hA; exact (aN_ns hn h).elim
  | @mt τ =>
    generalize hA : aN n = as at h'
    cases h' with
    | stepTyp_MATCH_match _ h₁ h₂ =>
      subst hA
      obtain ⟨h3, rfl, rfl⟩ := am_var h₁
      cases h3
      obtain ⟨tcs', rfl, h4⟩ := bdc_of hB rfl ⟨[], [], rfl, by simp⟩ h₂
      exact .dn h4
    | stepTyp_MATCH_match_fail _ h₁ => subst hA; cases (am_var h₁).1
    | stepTyp_MATCH_guess h₁ hv hn' ht hd hl h₂ h₃ hb hra hra' hm hne =>
      subst hA
      obtain ⟨rfl, hL⟩ := guess_n (fun x e h => (hv x e h).1) hl h₂ hb hra hra' hm
      obtain ⟨tcs', rfl, h4⟩ := bdc_of hB (List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, y⟩ h => by obtain ⟨_, _, h⟩ := hd.2.1 x y h; simp at h) hL h₃
      exact .gd h4
    | stepTyp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | @stepTyp_MATCH_ctx2 _ _ _ _ _ _ k hn h' =>
      subst hA
      match k with
      | k + 1 => simp at hn
      | 0 =>
        simp at hn; subst hn
        cases h' with
        | @stepInst_INST_ctx1 _ _ _ _ _ _ k hn h' =>
          match k with
          | 0 => simp at hn; subst hn; cases h' with | stepParam_EXP_ctx h' => exact .mt
          | k + 1 => simp at hn
        | @stepInst_INST_ctx2 _ _ _ _ _ _ k hn h' =>
          match k with
          | 0 => simp at hn; subst hn; cases h' with | stepArg_EXP_ctx h' => cases h'
          | k + 1 => simp at hn
  | gd h =>
    generalize hA : aN n = as at h'
    generalize hB' : aN n = ps at h'
    cases h' with
    | stepTyp_MATCH_match _ h₁ h₂ =>
      subst hA hB'
      obtain ⟨h3, rfl, rfl⟩ := am_num h₁
      obtain ⟨-, h3⟩ | ⟨h3, -⟩ := h3
      swap; · exact (h3 rfl).elim
      cases h3
      obtain ⟨tcs'', rfl, h4⟩ := nocs_sub h rfl h₂
      exact .dn h4
    | stepTyp_MATCH_match_fail _ h₁ => subst hA hB'; exact ((am_num h₁).1.elim (fun h => by cases h.2) fun h => h.1 rfl).elim
    | stepTyp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepTyp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | @stepTyp_MATCH_ctx2 _ _ _ _ _ _ k hn h' =>
      match k with
      | k + 1 => simp at hn
      | 0 =>
        simp at hn; subst hn hB' hA
        cases h' with
        | stepInst_INST_ctx1 hn => simp at hn
        | stepInst_INST_ctx2 hn h' => exact (aN_ns hn h').elim
    | _ => simp at hA
  | dn h =>
    cases h' with
    | stepTyp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepTyp_MATCH_match _ h₁ => exact (no_nil_match h₁ rfl).elim
    | stepTyp_MATCH_match_fail _ h₁ => exact (no_nil_match h₁ rfl).elim
    | stepTyp_MATCH_ctx1 hn => simp at hn
    | @stepTyp_MATCH_ctx2 _ _ _ _ _ _ k hn h' =>
      match k with
      | 0 =>
        simp at hn; subst hn
        cases h' with
        | stepInst_INST_ctx1 hn => simp at hn
        | stepInst_INST_ctx2 hn => simp at hn
      | k + 1 => exact .dn h

theorem tst_red (hB : NoTy S n x m N tcs) (h' : Holds Fresh Bi (.reduceTyp S t (some t'))) : TSt S n x m N tcs t → TSt S n x m N tcs t' := by
  generalize hj : J.reduceTyp S t (some t') = j at h'
  induction h' generalizing t with
  | reduceTyp_refl => cases hj; exact id
  | reduceTyp_step h _ _ ih => cases hj; exact fun k => ih rfl (tst_step hB k h)
  | _ => cases hj

/-! ## Expressions without a value -/

/-- The constructor is applied, and its condition is stuck; also inside other constructors. -/
inductive NoE (S : Store) (n : ℕ) (x : Id) (m : Mixop) (N : Id) (tcs : List TypCase) : Exp → Prop
  | app (h : TSt S n x m N tcs t) : NoE S n x m N tcs (.inj t m e none)
  | cond (h : QSt S n qp) (hq : ∀ q ∈ qsOf qp, isExpParam q = true) : NoE S n x m N tcs (.inj t m e (some qp))
  | up (h : NoE S n x m N tcs e) : NoE S n x m N tcs (.inj t m' e qp)

theorem NoE.nv (h : NoE S n x m N tcs e) : ¬ IsVal e := by
  induction h with
  | app => intro h; cases h
  | cond h => intro h'; obtain ⟨qs, c, rfl, -⟩ := h; cases h'
  | up _ ih => intro h; cases h with | inj _ _ _ h => exact ih h

theorem noe_step (hB : NoTy S n x m N tcs) (h : NoE S n x m N tcs e) : ∀ {e'}, Holds Fresh Bi (.stepExp S e (some e')) → NoE S n x m N tcs e' := by
  induction h with
  | app h =>
    intro e' h'
    cases h' with
    | stepExp_INJ hx hm hs =>
      rename_i tcs₁ _ _ _
      have h2 : NoCs S n m tcs₁ := by
        cases hx with
        | expandTyp_def hx => cases tst_red hB hx h with | dn h => exact h
      obtain ⟨t, qs, c, h3, hq, hc⟩ := h2 _ hm
      cases h3
      cases hs with | quantprems k₁ kc kl k₂ kl' k₃ =>
      obtain ⟨g1, g2, g3, rfl⟩ := refresh_nm hq k₁
      obtain ⟨g4, -⟩ := params_exp g1 kl k₂
      obtain ⟨cs', rfl, h1, h2⟩ := ifs_inv (cs := [c]) kl' k₃
      match cs', h1 with
      | [c'], _ =>
        refine .cond ⟨_, c', rfl, stc_sub hc (fn_app ?_ rfl) (by simpa using h2 0 (by simp) (by simp))⟩ g4
        unfold tupsubst; split <;> rfl
    | stepExp_INJ_ctx1 h' => exact .app (tst_step hB h h')
    | stepExp_INJ_ctx2 h' => exact .app h
  | cond h hq =>
    intro e' h'
    cases h' with
    | stepExp_INJ_ctx1 h' => exact .cond h hq
    | stepExp_INJ_ctx2 h' => exact .cond h hq
    | stepExp_INJ_ctx3 h' => obtain ⟨a, b⟩ := qst_step h hq h'; exact .cond a b
  | up h ih =>
    intro e' h'
    cases h' with
    | stepExp_INJ => exact .up h
    | stepExp_INJ_ctx1 h' => exact .up h
    | stepExp_INJ_ctx2 h' => exact .up (ih h')
    | stepExp_INJ_ctx3 h' => exact .up h

theorem noe_red (hB : NoTy S n x m N tcs) (h' : Holds Fresh Bi (.reduceExp S e (some e'))) : NoE S n x m N tcs e → ¬ IsVal e' := by
  generalize hj : J.reduceExp S e (some e') = j at h'
  induction h' generalizing e with
  | reduceExp_refl => cases hj; exact NoE.nv
  | reduceExp_step h _ _ ih => cases hj; exact fun k => ih rfl (noe_step hB k h)
  | _ => cases hj

/-! ## A function with one clause -/

/-- The states of the call `$f(n)` before the body, where `Q` holds for the body at `n`. -/
inductive FSt (S : Store) (n : ℕ) (f : Id) (N : Id) (b : Exp) (Q : Exp → Prop) : Exp → Prop
  | call : FSt S n f N b Q (.call f (aN n))
  | mt : FSt S n f N b Q (.match_ (aN n) [.mk [.exp N τ] [.exp (.var N)] (.mk b [])])
  | val (h : Q b') : FSt S n f N b Q (.match_ (aN n) [.mk [] (aN n) (.mk b' [])])
  | dn (h : Q b') : FSt S n f N b Q (.match_ [] (.mk [] [] (.mk b' []) :: rest))

theorem fst_step {Q : Exp → Prop} (hx : lookupFun S f = some ⟨ps, t, [.mk [.exp N τ] [.exp (.var N)] (.mk b [])]⟩)
    (hQ : ∀ s b', s.fun_ = [] → s.typ = [] → Last s.exp N (nE n) → SubstR Fresh (.exp s b b') → Q b')
    (hQ0 : ∀ b b', Q b → SubstR Fresh (.exp {} b b') → Q b')
    (h : FSt S n f N b Q e) (h' : Holds Fresh Bi (.stepExp S e (some e'))) : FSt S n f N b Q e' ∨ Q e' := by
  cases h with
  | call =>
    generalize hA : aN n = as at h'
    cases h' with
    | stepExp_CALL_apply hx' => subst hA; rw [hx] at hx'; cases hx'; exact .inl .mt
    | stepExp_CALL_builtin hx' => rw [hx] at hx'; cases hx'
    | stepExp_CALL_ctx hn h => subst hA; exact (aN_ns hn h).elim
  | mt =>
    generalize hA : aN n = as at h'
    cases h' with
    | stepExp_MATCH_match _ h₁ h₂ =>
      subst hA
      obtain ⟨h3, rfl, rfl⟩ := am_var h₁
      cases h3
      obtain ⟨b', rfl, h4⟩ := prems_nil (e' := .bool true) h₂
      exact .inl (.dn (hQ _ _ rfl rfl ⟨[], [], rfl, by simp⟩ h4))
    | stepExp_MATCH_match_fail _ h₁ => subst hA; cases (am_var h₁).1
    | stepExp_MATCH_guess h₁ hv hn' ht hd hl h₂ h₃ hb hra hra' hm hprs hne =>
      subst hA
      obtain ⟨rfl, hL⟩ := guess_n (fun x e h => (hv x e h).1) hl h₂ hb hra hra' hm
      obtain ⟨b', h3, h4⟩ := prems_nil (e' := .bool true) h₃
      cases h3
      exact .inl (.val (hQ _ _ (List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, y⟩ h => by obtain ⟨_, _, h⟩ := hd.2.1 x y h; simp at h)
        (List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, y⟩ h => by have := hd.1 x y h; simp at this) hL h4))
    | stepExp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | @stepExp_MATCH_ctx2 _ _ _ _ _ k hn h' =>
      subst hA
      match k with
      | k + 1 => simp at hn
      | 0 =>
        simp at hn; subst hn
        cases h' with
        | @stepClause_CLAUSE_ctx1 _ _ _ _ _ _ k hn h' =>
          match k with
          | 0 => simp at hn; subst hn; cases h' with | stepParam_EXP_ctx h' => exact .inl .mt
          | k + 1 => simp at hn
        | @stepClause_CLAUSE_ctx2 _ _ _ _ _ _ k hn h' =>
          match k with
          | 0 => simp at hn; subst hn; cases h' with | stepArg_EXP_ctx h' => cases h'
          | k + 1 => simp at hn
  | val h =>
    generalize hA : aN n = as at h'
    generalize hB : aN n = ps at h'
    cases h' with
    | stepExp_MATCH_match _ h₁ h₂ =>
      subst hA hB
      obtain ⟨h3, rfl, rfl⟩ := am_num h₁
      obtain ⟨-, h3⟩ | ⟨h3, -⟩ := h3
      swap; · exact (h3 rfl).elim
      cases h3
      obtain ⟨b', rfl, h3⟩ := prems_nil (e' := .bool true) h₂
      exact .inl (.dn (hQ0 _ _ h h3))
    | stepExp_MATCH_match_fail _ h₁ => subst hA hB; exact ((am_num h₁).1.elim (fun h => by cases h.2) fun h => h.1 rfl).elim
    | stepExp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepExp_MATCH_ctx1 hn h => subst hA; exact (aN_ns hn h).elim
    | @stepExp_MATCH_ctx2 _ _ _ _ _ k hn h' =>
      match k with
      | 0 =>
        simp at hn; subst hn hB; try subst hA
        obtain ⟨k, q, q', h1, -⟩ := clause_ns h'
        simp at h1
      | k + 1 => simp at hn
    | _ => simp at hA
  | dn h =>
    cases h' with
    | stepExp_MATCH_match _ h₁ => exact (no_nil_match h₁ rfl).elim
    | stepExp_MATCH_match_fail _ h₁ => exact (no_nil_match h₁ rfl).elim
    | stepExp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepExp_MATCH_true => exact .inr h
    | stepExp_MATCH_ctx1 hn h => simp at hn
    | @stepExp_MATCH_ctx2 _ _ _ _ _ k hn h' =>
      match k with
      | 0 =>
        simp at hn; subst hn
        cases h' with
        | stepClause_CLAUSE_ctx1 hn => simp at hn
        | stepClause_CLAUSE_ctx2 hn => simp at hn
      | k + 1 => exact .inl (.dn h)

/-- A value of the call is a value of the body. -/
theorem fst_red {Q : Exp → Prop} (hx : lookupFun S f = some ⟨ps, t, [.mk [.exp N τ] [.exp (.var N)] (.mk b [])]⟩)
    (hQ : ∀ s b', s.fun_ = [] → s.typ = [] → Last s.exp N (nE n) → SubstR Fresh (.exp s b b') → Q b')
    (hQ0 : ∀ b b', Q b → SubstR Fresh (.exp {} b b') → Q b')
    (h' : Holds Fresh Bi (.reduceExp S e (some v))) (hv : IsVal v) : FSt S n f N b Q e → ∃ b', Q b' ∧ Holds Fresh Bi (.reduceExp S b' (some v)) := by
  generalize hj : J.reduceExp S e (some v) = j at h'
  induction h' generalizing e with
  | reduceExp_refl => cases hj; intro h; cases h <;> cases hv
  | reduceExp_step h h₂ _ ih =>
    cases hj
    exact fun k => (fst_step hx hQ hQ0 k h).elim (ih rfl) fun h => ⟨_, h, h₂⟩
  | _ => cases hj

/-- The body `m'(m(e))`, where the case `m` of the type `x(n)` is applied. -/
def InB (n : ℕ) (x : Id) (m m' : Mixop) (b : Exp) : Prop := ∃ t e, b = .inj t m' (.inj (.var x (aN n)) m e none) none

theorem qp_none {a b : Option QuantPrems} (h : a = none) (h' : a.isSome = b.isSome) : b = none := by
  subst h; cases b <;> simp at h' ⊢

theorem inB_sub {s : Subst} {t₁ : Typ} {e₁ : Exp} (hs : s.fun_ = []) (hL : Last s.exp N (nE n))
    (h : SubstR Fresh (.exp s (.inj t₁ m' (.inj (.var x [.exp (.var N)]) m e₁ none) none) b')) : InB n x m m' b' := by
  cases h with | exp_INJ _ h₂ ho _ =>
  obtain rfl := qp_none rfl ho
  cases h₂ with | exp_INJ h₁ h₂ ho _ =>
  obtain rfl := qp_none rfl ho
  cases h₁ with
  | typ_VAR _ a b => rw [vN_sub hL a b]; exact ⟨_, _, rfl⟩

theorem inB_ren (h : InB n x m m' b) (h' : SubstR Fresh (.exp {} b b')) : InB n x m m' b' := by
  obtain ⟨t, e, rfl⟩ := h
  cases h' with | exp_INJ _ h₂ ho _ =>
  obtain rfl := qp_none rfl ho
  cases h₂ with | exp_INJ h₁ h₂ ho _ =>
  obtain rfl := qp_none rfl ho
  cases h₁ with
  | typ_VAR _ a b => rw [aN_sub a b]; exact ⟨_, _, rfl⟩

/-- **`$f(n) = m'(m(e))` has no value when the condition of `m` is stuck at `n`.** -/
theorem call_none {t₁ : Typ} {e₁ : Exp} (hx : lookupFun S f = some ⟨ps, t, [.mk [.exp N τ] [.exp (.var N)] (.mk (.inj t₁ m' (.inj (.var x [.exp (.var N)]) m e₁ none) none) [])]⟩)
    (hB : NoTy S n x m N' tcs) (h : Holds Fresh Bi (.reduceExp S (.call f (aN n)) (some v))) : ¬ IsVal v := by
  intro hv
  have key : ∃ b', InB n x m m' b' ∧ Holds Fresh Bi (.reduceExp S b' (some v)) := by
    refine fst_red (Q := InB n x m m') hx (fun s b' hs hs' hL h => ?_) (fun b b' h h' => ?_) h hv .call
    all_goals clear hv
    · exact inB_sub hs hL h
    · exact inB_ren h h'
  obtain ⟨b', ⟨t', e', rfl⟩, h2⟩ := key
  exact noe_red hB h2 (.up (.app .var)) hv

end

end RuleTr
