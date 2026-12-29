import Spec2MaudeLean.Formal.Semantics

/-!
# Small derivations in the formal IL semantics

Sanity checks that the transcribed rules compose as intended (step 4 of `PLAN.md`):
1. an arithmetic expression reduces to its value;
2. a relation with one axiom-like rule holds (`Step_prems/REL`, `IF`, `CMP-EQ`);
3. a two-clause function falls through its first clause (`MATCH-match-fail`, which needs
   the added rules G1 and G2) and evaluates by its second (`MATCH-match`, `MATCH-true`).
-/

namespace Formal.Examples

open Formal

variable (Fresh : Id → Prop) (Bi : Builtins)

theorem All2.nil {R : α → β → Prop} : All2 R [] [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem All2.single {R : α → β → Prop} {a b} (h : R a b) : All2 R [a] [b] := by
  intro i h₁ _
  have : i = 0 := by simpa using h₁
  subst this
  exact h

theorem All3.nil {R : α → β → γ → Prop} : All3 R [] [] [] := fun _ h => absurd h (Nat.not_lt_zero _)

abbrev nat (n : ℕ) : Exp := .num (.nat n)

/-- 1. `1 + 2 ~>* 3`. -/
example (S : Store) : Holds Fresh Bi (.reduceExp S (.bin (.num .add) (nat 1) (nat 2)) (some (nat 3))) :=
  .reduceExp_step (.stepExp_BIN_NUM rfl) .reduceExp_refl

/-! 2. `relation R : nat`, `rule R: 0`; then `R: 0` holds. -/

def rRule : Rul := .mk [] (.mk (nat 0) [])
def storeR : Store := { rel := [("R", ⟨[], natT, [rRule]⟩)] }

theorem substRule : SubstR Fresh (.rule {} rRule rRule) :=
  .rule .refreshParams_nil (noCap_nil _) rfl All2.nil
    (.expprems .refreshPrems_nil .exp_num rfl All2.nil)

example : RelHolds Fresh Bi storeR "R" [] (nat 0) := by
  unfold RelHolds ReducePrems
  refine .reducePrems_step (s := {}) (prs' := [] ++ [.if_ (.cmp (.poly .eq) (nat 0) (nat 0))]) ?_ ?_
  · exact .stepPrems_REL (ps := []) (t := natT) (ruls := [rRule]) (ruls' := [rRule])
      (s₀ := {}) (s := {}) (s' := {}) (qs := []) (prs := []) (prs' := []) (prs'' := [])
      (e' := nat 0) (e'' := nat 0)
      rfl .argsForParams_nil rfl (All2.single (substRule Fresh)) (by simp [rRule])
      (.okSubst (as' := []) (ps' := []) (ss := []) rfl rfl rfl All2.nil All2.nil All3.nil)
      (by simp) (by simp) (by simp) .refreshPrems_nil rfl All2.nil .exp_num
  · refine .reducePrems_step (s := {}) (.stepPrems_IF_ctx
      (.stepExp_CMP_EQ_true (.num _) (.num _) (.num _))) ?_
    exact .reducePrems_step .stepPrems_IF_true .reducePrems_refl

/-! 3. `def $f(nat) : nat`, `$f(0) = 1`, `$f(n) = n`; then `$f(2) ~>* 2`. -/

def cl₁ : Clause := .mk [] [.exp (nat 0)] (.mk (nat 1) [])
def cl₂ : Clause := .mk [.exp "n" natT] [.exp (.var "n")] (.mk (.var "n") [])
def storeF : Store := { fun_ := [("f", ⟨[.exp "n" natT], natT, [cl₁, cl₂]⟩)] }

theorem two_ne_zero : ¬ SameVal (nat 2) (nat 0) := by
  intro h
  cases h

example : Holds Fresh Bi (.reduceExp storeF (.call "f" [.exp (nat 2)]) (some (nat 2))) := by
  -- `CALL-apply`
  refine .reduceExp_step (.stepExp_CALL_apply (ps := [.exp "n" natT]) (t := natT) rfl (by simpa [nat] using IsVal.num _)) ?_
  -- `MATCH-match-fail` on `$f(0)`: `2 / 0` fails (G2), lifted by G1
  refine .reduceExp_step (.stepExp_MATCH_match_fail (s := {}) rfl
    (.stepArgmatch_EXP_fail (.stepExpmatch_plain_fail
      (.stepExpmatchPlain_neq (.num _) (.num _) two_ne_zero)))) ?_
  -- `MATCH-match` on `$f(n)`: `n := 2`
  unfold cl₂
  refine .reduceExp_step (.stepExp_MATCH_match (s := { exp := [("n", nat 2)] }) (qs' := []) (ams := []) rfl .stepArgmatch_EXP
    (.expprems (prs' := []) (prs'' := []) .refreshPrems_nil (.exp_VAR_subst (e := nat 2) (List.mem_append_left _ (List.mem_singleton_self _)) (Last.append_left .single (by simp))) rfl All2.nil)) ?_
  -- `MATCH-true`
  exact .reduceExp_step .stepExp_MATCH_true .reduceExp_refl

end Formal.Examples
