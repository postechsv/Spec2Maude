import Spec2MaudeLean.RuleCb

/-!
# Rules that pass the test are translated correctly (step 13 of `PLAN.md`)

`ruleC`: the test for an IL rule and a Maude rule. `ruleC_correct`: if it succeeds, the Maude rule
is sound for the relation, and the IL rule is covered by the Maude rule. The second part may have a
condition, which the test returns (`Res`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## The parts of a rule -/

def expPs : List Param → Option (List (Id × Typ))
  | [] => some []
  | .exp x t :: ps => (expPs ps).map ((x, t) :: ·)
  | _ => none

theorem expPs_eq : ∀ {ps qv}, expPs ps = some qv → ps = qps qv
  | [], _, h => by cases h; rfl
  | .exp x t :: ps, _, h => by
    obtain ⟨qv, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [expPs_eq h1]; rfl
  | .typ _ :: _, _, h | .fun_ .. :: _, _, h | .gram .. :: _, _, h => by cases h

def ifPs : List Prem → Option (List Exp)
  | [] => some []
  | .if_ e :: ps => (ifPs ps).map (e :: ·)
  | _ => none

theorem ifPs_eq : ∀ {ps cs}, ifPs ps = some cs → ps = cs.map .if_
  | [], _, h => by cases h; rfl
  | .if_ e :: ps, _, h => by
    obtain ⟨cs, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ifPs_eq h1]; rfl
  | .rel .. :: _, _, h | .else_ :: _, _, h | .not _ :: _, _, h | .let_ .. :: _, _, h | .iter .. :: _, _, h => by cases h

/-! ## Coerced variables in the pattern -/

def dnVB (v : Ev) (lhs : Term) : Occ → Bool
  | .sub w x₁ x₂ =>
    let D := downC v.M (some "__") 6 [w.s]
    let D₁ := if isVarOf x₁ w.τ then downC v.M none 6 [w.s] else []
    !isKind w.s && w.s != "Universal" && D.contains w.s && (!isVarOf x₁ w.τ || D₁.contains w.s) && dnmB v.M v.R D D₁ x₁ x₂ && lhs.vars.contains (w.X, w.s)
  | _ => true

theorem lookup_mem' {σ : Maude.Subst} {X s : Name} {t : Term} (h : σ.lookup X s = some t) : ((X, s), t) ∈ σ := by
  induction σ with
  | nil => simp [Maude.Subst.lookup] at h
  | cons p σ ih =>
    obtain ⟨⟨Y, r⟩, u⟩ := p
    simp only [Maude.Subst.lookup] at h
    split at h
    · rename_i h1; cases h; obtain ⟨rfl, rfl⟩ := h1; exact .head _
    · exact .tail _ (ih h)

theorem dnVB_sound {v : Ev} {lhs : Term} {o : Occ} (h : dnVB v lhs o = true) :
    DnV v.M v.R o ∧ ∀ σ, SubstOk v.M σ → Binds σ lhs → FitsV v.M σ o := by
  cases o with
  | sub w x₁ x₂ =>
    simp only [dnVB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨⟨h1, h2, _, _, dnmB_sound h5, h3, fun ht => h4.resolve_left ?_⟩, fun σ hs hb => ?_⟩
    · rw [ht]; simp [isVarOf]
    · obtain ⟨t, h7⟩ := sig_mem.mp ((hb _).mpr h6)
      show Fits v.M (Term.subst σ (.var w.X w.s)) w.s
      rw [show Term.subst σ (.var w.X w.s) = t by simp [Term.subst, h7]]
      exact hs _ _ _ (lookup_mem' h7)
  | _ => exact ⟨trivial, fun _ _ _ => trivial⟩

/-! ## The test -/

/-- The result of the test: the types for which `typecheck` has to be evaluated, and whether the
IL → Maude direction is limited to well-typed results. -/
structure Res where
  tcs : List (Typ × Name)
  typed : Bool

/-- The right-hand side, with a computed element written as `f(K)`. -/
def rhsP (st : Stmt) : Term :=
  match st.rhs, st.cond with
  | .var X s, [_, .match_ (.var X' s') (.app f [.app _ [.app _ _]])] => if X == X' && s == s' then .app f [.var "K" "Nat"] else st.rhs
  | _, _ => st.rhs

def ruleC (v : Ev) (τ τ' : Typ) (g : Name) (r : Rul) (st : Stmt) : Option Res :=
  match r with
  | .mk ps (.mk (.tup [l, r]) prs) => match expPs ps, ifPs prs, st.lhs with
    | some qv, some cs, .app g' [P] =>
      let L := qv.map (·.1)
      let c : CkE := ⟨v.S, v.R, qv, L, v.q, v.A.contains, v.B.contains⟩
      let P' := rhsP st
      match ckT c 60 τ l P, ckT c 60 τ' r P' with
      | some O₁, some O₂ =>
        if g' == g && (qv.all fun q => tyOkB v.S 8 q.2) && decide L.Nodup && decide (cs.length ≤ 1) && insB L (.tup [l, r]) && cs.all (insB L) &&
          (O₁.all fun o => dnVB v st.lhs o && match o with | .sub _ x₁ x₂ => dnB v.S v.R v.F x₁ x₂ | _ => true) then
          match (if tEq st.rhs P' then pureB v qv cs O₁ O₂ st.lhs st.cond else none) with
          | some ts => some ⟨ts, false⟩
          | none => if idxB v τ' qv cs O₁ O₂ st.lhs st.rhs P' st.cond then some ⟨[], false⟩
            else if (O₂.all fun | .sub _ x₁ x₂ => dnB v.S v.R v.F x₁ x₂ | _ => true) && tEq st.rhs P' && succB v qv cs O₁ O₂ st.lhs st.cond then some ⟨[], true⟩ else none
        else none
      | _, _ => none
    | _, _, _ => none
  | _ => none

section
variable {E : Engine} {fr : Id → Prop} {bi : Builtins} {v : Ev} {c : Cert} {V : Scope}

theorem q_ok (hK : ∀ s ∈ v.K, SameKind v.M STs s) (h : v.q P = true) : QOk v.M v.R STs (freeB v.M v.K "__" · = true) P := by
  cases P with
  | var => cases h
  | const c s =>
    simp only [Ev.q, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true'] at h
    refine .inr ⟨c, s, rfl, hK _ h.1, fun he => ?_⟩
    rw [(tEq_iff _ _).mpr he] at h; cases h.2
  | app f as => exact .inl ⟨f, as, rfl, h⟩

/-- **A rule that passes the test is translated correctly.** Every step of the Maude rule is a step
of the IL relation. Every step of the IL rule is a step of the Maude module; for `res.tcs` this
needs that `typecheck` accepts the typed values (`TcOk`), and with `res.typed` it is stated for
well-typed results. -/
theorem ruleC_correct {x : Id} {t : Typ} {ruls : List Rul} {r : Rul} {st : Stmt} {Rq h : Name} {e : Term} {res : Res}
    (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {n : ℕ} (hE : E.Sound v.M) (hk : Hooks v.M E) (hf : Check.ModuleFacts v.M)
    (hen : EncOk v.S v.M E c) (hc : c.enc = Enc v.R .own) (hR : RepWF v.R)
    (hg : ReqOp v.M g Rq h e) (hd : lookupRel v.S x = some ⟨[], t, ruls⟩) (hsz : ∀ r ∈ ruls, szRul n r < n)
    (hV : ∀ w, V x [w] → ∃ w', SameVal w w' ∧ WT fr bi v.S τ w')
    (hK : ∀ s ∈ v.K, SameKind v.M STs s) (hv : evB v = true) (hr : r ∈ ruls) (hst : st ∈ v.M.rls)
    (hb : ruleC v τ τ' g r st = some res) :
    RuleSound v.S v.M E fr bi c V x τ τ' g st ∧
      ((∀ p ∈ res.tcs, TcOk fr bi v.S v.M E v.R p.1 p.2) →
        RuleCompleteW (fun w => res.typed = true → OutOk fr bi v.S v.R τ' w) v.S v.M E fr bi c V x τ τ' g r) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, -, -⟩ := ev_sound hv
  obtain ⟨hm, hT⟩ := maOkB_sound hR hK g2 g1
  have hN : Na v.M E v.R (freeB v.M v.K "__" · = true) := ⟨hE, hk, hf, hm.sm, g3, g4, g5⟩
  have hep : EncP v.M E v.R := ⟨fun h => hen.canon (by rw [hc]; exact h), fun h h' => hen.inj (by rw [hc]; exact h) (by rw [hc]; exact h')⟩
  unfold ruleC at hb
  split at hb
  · rename_i ps l r prs
    split at hb
    · rename_i qv cs g' P h1 h2 h3
      obtain rfl := expPs_eq h1
      obtain rfl := ifPs_eq h2
      dsimp only at hb
      split at hb
      · rename_i O₁ O₂ h4 h5
        split at hb
        · rename_i h6
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h6
          obtain ⟨⟨⟨⟨⟨⟨rfl, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := h6
          have tl := (ck_sound _ _).1 _ _ _ _ h4
          have tr := (ck_sound _ _).1 _ _ _ _ h5
          let c' : CkE := ⟨v.S, v.R, qv, qv.map (·.1), v.q, v.A.contains, v.B.contains⟩
          have hm' : MaOk v.M v.R STs (freeB v.M v.K "__" · = true) c'.Q.a c'.Q.b := by
            have : c'.Q.a = (· ∈ v.A) := by funext x; simp [c', CkE.Q]
            have h' : c'.Q.b = (· ∈ v.B) := by funext x; simp [c', CkE.Q]
            rw [this, h']; exact hm
          have hRT : RuleT v.S v.R c'.Q c'.Q τ τ' qv cs l r P (rhsP st) O₁ O₂ := ⟨fun q hq => tyOkB_sound (k1 q hq), k2, k3, k4, k5, tl, tr⟩
          have hd₁ : ∀ w x₁ x₂, .sub w x₁ x₂ ∈ O₁ → Dn v.S v.R v.F x₁ x₂ := fun w x₁ x₂ h => dnB_sound (k6 _ h).2
          have S₁ : CondS v.S v.M E fr bi v.R qv cs st.lhs st.rhs (rhsP st) O₁ O₂ st.cond → RuleSound v.S v.M E fr bi c V x τ τ' g' st := fun hC =>
            rule_sound hF hen hc hg hd hsz hR g6 hm' (fun P h => q_ok hK h) hV hRT hr hd₁ (fun o ho => (dnVB_sound (k6 o ho).1).1)
              (fun σ h1 h2 o ho => (dnVB_sound (k6 o ho).1).2 σ h1 h2) h3 hC
          have S₂ : ∀ {O₃} {W : Exp → Prop}, (O₃ = [] ∨ O₃ = O₂ ∧ (∀ v', W v' → OutOk fr bi v.S v.R τ' v') ∧ ∀ w x₁ x₂, .sub w x₁ x₂ ∈ O₂ → Dn v.S v.R v.F x₁ x₂) →
              CondC v.S v.M E fr bi v.R (qv.map (·.1)) cs st.lhs st.rhs (rhsP st) O₁ O₂ O₃ st.cond →
              RuleCompleteW W v.S v.M E fr bi c V x τ τ' g' (.mk (qps qv) (.mk (.tup [l, r]) (cs.map .if_))) := fun hW hC =>
            rule_completeW hW hen hc hR g6 hm' g7 hV hRT hst hd₁ h3 hC
          split at hb
          · rename_i ts h7
            cases hb
            split at h7
            · rename_i h8
              have h8 := (tEq_iff _ _).mp h8
              have := pureB_sound (fr := fr) (bi := bi) hF hv hR hN hT hep (P' := st.rhs) h7
              rw [← h8] at S₁ S₂
              exact ⟨S₁ this.1, fun htc => S₂ (.inl rfl) (this.2 htc)⟩
            · cases h7
          · split at hb
            · rename_i h7
              cases hb
              have := idxB_sound (fr := fr) (bi := bi) hF hv hR hN hT hep h7
              exact ⟨S₁ this.1, fun _ => S₂ (.inl rfl) this.2⟩
            · split at hb
              · rename_i h7
                cases hb
                simp only [Bool.and_eq_true, List.all_eq_true] at h7
                have hd₂ : ∀ w x₁ x₂, .sub w x₁ x₂ ∈ O₂ → Dn v.S v.R v.F x₁ x₂ := fun w x₁ x₂ h => dnB_sound (h7.1.1 _ h)
                have h8 := (tEq_iff _ _).mp h7.1.2
                have := succB_sound (fr := fr) (bi := bi) hv hN hT (P' := st.rhs) h7.2
                rw [← h8] at S₁ S₂
                exact ⟨S₁ this.1, fun _ => S₂ (.inr ⟨rfl, fun _ h => h rfl, hd₂⟩) this.2⟩
              · cases hb
        · cases hb
      · cases hb
    · cases hb
  · cases hb

end

/-- The environment for the module `M` and the table `R`. -/
def mkEv (S : Store) (M : Module) (R : Rep) : Ev :=
  let K := kindSet M STs 12
  let xs := R.shapes.map (·.1)
  let F := gfp (fun F => frEntry R F) xs 40
  { S, M, R, T := mkSrt M R 6, K, A := atoms M R K, F, N := gfp (fun N => coEntry S R F N) xs 40 }

theorem mkEv_kind {M : Module} : ∀ s ∈ (mkEv S M R).K, SameKind M STs s := fun s hs => kindSet_same 12 s hs

/-- `ruleC_correct` for the modules that `check` accepts: the premises on `S`, `M` and `R` are
the tests that `tv-check` runs. -/
theorem checked_rule {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    {V : Scope} {x : Id} {τ τ' t : Typ} {ruls : List Rul} {r : Rul} {st : Stmt} {g Rq h rs : Name} {e : Term} {res : Res} {n : ℕ}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hg : reqB M g Rq h e rs = true)
    (hd : lookupRel (FromIL.storeOf F) x = some ⟨[], t, ruls⟩) (hsz : sizeB n ruls = true)
    (hr : r ∈ ruls) (hst : st ∈ M.rls) (hb : ruleC (mkEv (FromIL.storeOf F) M R) τ τ' g r st = some res)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs)
    (hV : ∀ w, V x [w] → ∃ w', SameVal w w' ∧ WT fr bi (FromIL.storeOf F) τ w') :
    RuleSound (FromIL.storeOf F) M E fr bi c V x τ τ' g st ∧
      ((∀ p ∈ res.tcs, TcOk fr bi (FromIL.storeOf F) M E R p.1 p.2) →
        RuleCompleteW (fun w => res.typed = true → OutOk fr bi (FromIL.storeOf F) R τ' w) (FromIL.storeOf F) M E fr bi c V x τ τ' g r) := by
  unfold Check.check at hck
  rw [hFl] at hck
  simp only [hR] at hck
  split at hck
  · rename_i hok
    split at hck
    · rename_i henc
      cases hck
      have hM := Check.moduleOk_sound hok
      obtain ⟨hn, he, hs, hsh⟩ := Check.table_spec hR
      have hwf := Check.table_wf hs (Check.encOkB_class henc)
      have hen : EncOk (FromIL.storeOf F) M E (Check.cert (FromIL.storeOf F) M R) := by
        refine encOk rfl hwf (Check.table_mod hs hn he henc) (Check.table_repOk hsh henc) ?_ hE hM.eqPos hM.eqRooted (Check.table_names henc)
        intro τ hτ
        simp only [Check.cert, Check.inputs, List.mem_cons, List.mem_map] at hτ
        rcases hτ with rfl | rfl | ⟨x, hx, rfl⟩
        · exact .nat
        · exact .bool
        · exact .var hx
      exact ruleC_correct (v := mkEv (FromIL.storeOf F) M R) hF hE hk hM hen rfl hwf (reqB_sound hg).1 hd (sizeB_sound hsz) hV mkEv_kind hv hr hst hb
    · cases hck
  · cases hck

end RuleTr
