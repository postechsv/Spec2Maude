import Spec2MaudeLean.FunSh

/-!
# A definition without parameters (step H7 of `PLAN.md`)

    f = b      eq g = B .

`kn_correct`: the definition has the same results in Maude. `knC`: the test; `checked_kn`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}
  {C : Id → Name → List Typ → Typ → Prop}

theorem kn_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) {x : Id} {f : Name × Name} {τ : Typ} {b : Exp} {B : Term} {q : Stmt} {k : ℕ}
    (hx : lookupFun S x = some ⟨[], τ, [.mk [] [] (.mk b [])]⟩) (hf : flat b = true) (hi : insB [] b = true) (hk : szE k b < k) (hb : BoN S M R K A [] C τ b B)
    (hq : q ∈ M.eqs) (ho : ¬ IsOwise q) (hl : q.lhs = .const f.1 f.2) (hr : q.rhs = B) (hc : q.cond = []) : DefSame S M E fr bi c x f := by
  have hN := hv.bd.sk.hN
  refine ⟨_, hx, by simp, fun y' t ht => by simp at ht, fun vs ts hlv henc v => ?_⟩
  obtain rfl := List.length_eq_zero_iff.mp hlv
  obtain ⟨-, hlt, -⟩ := henc
  obtain rfl := List.length_eq_zero_iff.mp hlt.symm
  let η : Id → Exp := fun _ => .bool true
  have hstep : EqStar M E (callTerm f []) (B.subst []) := by
    have := EqTop.ordinary (E := E) (t := .const f.1 f.2) (σ := []) (σ' := []) hq ho ⟨⟨substOk_nil, fun x => by rw [hl]; simp [Term.vars]⟩, by rw [hl]; exact .refl⟩ (by rw [hc]; exact .nil)
    rw [hr] at this
    exact .step (.top this) (.ax .refl)
  have hS : ∀ {v'}, CallEval fr bi S x ([].map .exp) v' → Den fr bi S [] (fun y w => y ∈ ([] : List Id) ∧ w = strip (η y)) b (strip v') := by
    rintro v' ⟨h1, h2⟩
    obtain ⟨η₁, -, h3⟩ := call_sound (ps := []) (vs := []) hx (by simp [ExpPs]) rfl (by simp) (by simp) (by simp) (fun i h₁ _ => by simp at h₁) hf h1 h2
    exact (den_restr hf hi h3).mono fun y w h => by simp at h
  suffices h : (∃ v', CallEval fr bi S x ([].map .exp) v' ∧ SameVal v v') ↔ MaudeResults M E c τ (callTerm f []) v from ⟨fun _ => h.1, fun _ => h.2⟩
  rcases bn_eval (L := []) (η := η) (σ := []) (fun hb => ⟨hN, hv.hMo, hv.hrl, hv.bd.canon, hb⟩) hv.wm (by simp) (by simp) (fun v hv => by simp at hv) hC (stkK_W hv) hb with ⟨w, t, h4, h5, h6⟩ | ⟨h4, h5⟩
  · have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl (hstep.trans' h5) h4
    constructor
    · rintro ⟨v', hce, hs⟩
      refine hres.mpr (strip_sameVal (enc_val h4) (sameVal_isVal hs hce.2) ?_)
      rw [sameVal_strip hs, h6.1 _ (fun _ _ h => h.2) _ (hS hce)]
    · intro hmr
      have h7 := hres.mp hmr
      have hvl : IsVal v := by obtain ⟨_, _, _, _, _, he, _⟩ := hmr; rw [hv.hc] at he; exact enc_val he
      obtain ⟨v', h8, h9⟩ := call_complete (Bi := bi) (qv := []) (ps := []) (vs := []) (η := η) (w := strip w) (K := k) hx hv.hF (by simpa using hk) (by simp) (by simp) (by simpa using hi) hf
        (by simp) (by simp) rfl (fun i h₁ => by simp at h₁) h6.2
      exact ⟨v', h8, strip_sameVal hvl h8.2 (by rw [h9, sameVal_strip h7])⟩
  · constructor
    · rintro ⟨v', hce, -⟩; exact (h4 _ (fun _ _ h => h.2) _ (hS hce)).elim
    · intro hmr; exact (stk_result hv hstep h5 hmr).elim

end

/-! ## The test -/

def knIL (S : Store) (x : Id) : Option (Typ × Exp) :=
  match lookupFun S x with
  | some ⟨[], τ, [.mk [] [] (.mk b [])]⟩ => some (τ, b)
  | _ => none

theorem knIL_sound {S : Store} {x : Id} {d : Typ × Exp} (h : knIL S x = some d) : lookupFun S x = some ⟨[], d.1, [.mk [] [] (.mk d.2 [])]⟩ := by
  unfold knIL at h; split at h
  · rename_i h1; cases h; exact h1
  · cases h

def knEq (v : Ev) (f : Name × Name) (d : Typ × Exp) (q : Stmt) : Bool := tEq q.lhs (.const f.1 f.2) && q.cond.isEmpty && !q.attrs.any Check.isOwiseB && bnC v [] d.1 d.2 q.rhs

def knTests (v : Ev) (f : Name × Name) (d : Typ × Exp) : List (String × Bool) :=
  [("body", flat d.2 && insB [] d.2 && decide (szE szK d.2 < szK)), ("equation", v.M.eqs.any (knEq v f d))]
def knC (v : Ev) (x : Id) (f : Name × Name) : Option (Typ × Exp) := (knIL v.S x).bind fun d => if (knTests v f d).all (·.2) then some d else none

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_kn {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : Typ × Exp} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : knC (mkEv (FromIL.storeOf F) M R) x f = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) : DefSame (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, hcal, hsem⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  simp only [knTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨⟨a, b⟩, c⟩, e⟩ := h3
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp e
  simp only [knEq, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  exact kn_correct henv hcal (knIL_sound h1) a b c (bnC_sound henv.bd.ma.el hsem h.2) hq (not_owise h.1.2) ((tEq_iff _ _).mp h.1.1.1) rfl h.1.1.2

end RuleTr
