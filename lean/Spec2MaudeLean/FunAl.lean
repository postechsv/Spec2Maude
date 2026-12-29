import Spec2MaudeLean.FunIt

/-!
# Definitions with one variable and one clause (step H7 of `PLAN.md`)

`den1`: what the call denotes, the body denotes. `al_cal`: a definition `def $f(N) = $h(N)` can be called when `$h` can.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {R : Rep} {L : List Id} {ρ : Id → Exp → Prop}

/-- What the call denotes, the body denotes. -/
theorem den1 {f p N : Id} {τ τ' τr : Typ} {b u : Exp} {n : ℕ} (hx : lookupFun S f = some ⟨[.exp p τ], τr, [.mk [.exp N τ'] [.exp (.var N)] (.mk b [])]⟩) (hf : flat b = true)
    (hD : Den fr bi S L ρ (.call f [.exp (nE n)]) u) : ∃ (L : List Id) (ρ : Id → Exp → Prop), (∀ w, ρ N w → w = nE n) ∧ Den fr bi S L ρ b u := by
  letI F : Flag := ⟨True⟩
  obtain ⟨L', ρ', hD⟩ := den_call (vs' := [nE n]) hx (by simp) (by simp [isAt]) hD
  refine cs_sound (F := F) (ws := [nE n]) (as := [nE n]) (Q := fun w => ∃ (L : List Id) (ρ : Id → Exp → Prop), (∀ w, ρ N w → w = nE n) ∧ Den fr bi S L ρ b w) trivial (by simp [isData])
    ⟨by simp [core, wn, pvs], by simp [ish]⟩ ?_ hD
  refine .cons (ps := [.var N]) ⟨by simp [isExpParam], by simp [nm], rfl, by simp [pt, wn], by simp [pvs], by simp [pvs, nm, Param.name], flat_nom hf, by simp [IfE], .inr rfl⟩
    (fun η' _ hM L ρ hr _ w hD => ?_) fun _ => .nil
  have hM' : η' N = nE n := by simpa [MtW, ish] using hM
  exact ⟨L, ρ, fun w hw => by rw [← hM']; exact hr _ (by simp [nm, Param.name]) w hw, hD⟩

/-- The values of the parameter only. -/
theorem den1_restr {b : Exp} (hf : flat b = true) (hi : insB [N] b = true) (hr : ∀ w, ρ N w → w = nE n) (h : Den fr bi S L ρ b u) :
    Den fr bi S [N] (fun y w => w = strip ((fun _ => nE n : Id → Exp) y)) b u := by
  refine (den_restr hf hi (h.anyL [])).mono ?_
  rintro y w ⟨hy, hw⟩
  simp only [List.mem_singleton] at hy; subst hy; exact hr _ hw

/-- **`def $f(N) = $h(N)` can be called.** -/
theorem al_cal {f h p N : Id} {g g' X s : Name} {τ τ' τr τ₂ : Typ} {q : Stmt} (hx : lookupFun S f = some ⟨[.exp p τ], τr, [.mk [.exp N τ'] [.exp (.var N)] (.mk (.call h [.exp (.var N)]) [])]⟩)
    (hc : CalOk fr bi S M E R h g' [τ₂] τr) (hn : AlNat R τ) (hn₂ : ∀ n, Enc R .own τ₂ (nE n) (natLit n)) (hq : q ∈ M.eqs) (ho : ¬ IsOwise q) (hl : q.lhs = .app g [.var X s]) (hr : q.rhs = .app g' [.var X s])
    (hqc : q.cond = []) (hs : ∀ n, HasSort M (natLit n) s) (hk : isKind s = false) (hu : s ≠ "Universal") (hg : g' ∉ gone) : CalOk fr bi S M E R f g [τ] τr := by
  intro vs ts hlv hlt henc
  match vs, ts, hlv, hlt with
  | [v₀], [t₀], _, _ =>
    obtain ⟨n, rfl, rfl⟩ := hn _ _ (henc 0 (by simp) (by simp) (by simp))
    have hstep : EqStar M E (.app g [natLit n]) (.app g' [natLit n]) := by
      have := EqTop.ordinary (E := E) (t := .app g [natLit n]) (σ := [((X, s), natLit n)]) (σ' := [((X, s), natLit n)]) hq ho
        ⟨⟨substOk_cons (hs n) hk hu substOk_nil, fun x => by rw [hl]; simp [Term.vars, Term.varsL]⟩, by
          rw [hl]; simp only [Term.subst, Term.substs, Maude.Subst.lookup]; simp; exact .refl⟩ (by rw [hqc]; exact .nil)
      rw [hr] at this
      refine .step (.top this) (.ax ?_)
      simp only [Term.subst, Term.substs, Maude.Subst.lookup]; simp; exact .refl
    have hstr : ∀ {vs' : List Exp}, vs'.map strip = [nE n].map strip → vs' = [nE n] := by
      intro vs' h
      have hl := congrArg List.length h
      match vs', hl with
      | [a], _ => simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h; rw [strip_num_inv h]
    have hfl : flat (.call h [.exp (.var N)]) = true := by simp [flat, flatA]
    have hin : insB [N] (.call h [.exp (.var N)]) = true := by simp [insB, insAs]
    have key := call_eval' (L := [N]) (η := fun _ => nE n) (σ := []) (es := [.var N]) (Ps := [natLit n]) hc rfl rfl fun i hi => ⟨(nE n, natLit n), fun h₁ h₂ h₃ => by
      obtain rfl : i = 0 := by simpa using hi
      refine ⟨hn₂ n, ?_, EV.var (by simp) (.num _)⟩
      rw [subst_nil]; exact .ax .refl⟩
    rw [subst_nil] at key
    have dn : ∀ {L ρ u}, Den fr bi S L ρ (.call f ([nE n].map .exp)) u → Den fr bi S [N] (fun y w => w = strip ((fun _ => nE n : Id → Exp) y)) (.call h [.exp (.var N)]) u := fun hD => by
      obtain ⟨L, ρ, h1, h2⟩ := den1 hx hfl hD; exact den1_restr hfl hin h1 h2
    rcases key with ⟨w, t, h1, h2, h3⟩ | ⟨h1, u, h2, h3⟩
    · refine .inl ⟨w, t, h1, hstep.trans' h2, fun vs' _ he => ?_⟩
      obtain rfl := hstr he
      refine ⟨fun L ρ u hD => h3.1 _ (fun _ _ h => h) _ (dn hD), ?_⟩
      obtain ⟨r, hr, hsr⟩ := h3.2 (.call h ([nE n].map .exp)) (.call (es := [.var N]) (es' := [nE n]) rfl fun i h₁ h₂ => by
        obtain rfl : i = 0 := by simpa using h₁
        exact .var ⟨by simp, rfl⟩)
      refine ⟨r, ⟨?_, hr.1⟩, hsr⟩
      have hL : Last (({ exp := [(N, nE n)] } ++ {} : Formal.Subst)).exp N (nE n) := ⟨[], [], rfl, by simp⟩
      have hb' : SubstR fr (.exp ({ exp := [(N, nE n)] } ++ {}) (.call h [.exp (.var N)]) (.call h ([nE n].map .exp))) :=
        .exp_CALL (.inr ⟨(by intro y hy; exact List.not_mem_nil (show _ ∈ ([] : List (Id × Id)) from hy)), rfl⟩) rfl (all2_one (.arg_EXP (.exp_VAR_subst (Last.mem hL) hL)))
      refine .reduceExp_step (.stepExp_CALL_apply hx fun e he => by simp at he; subst he; exact .num _)
        (.reduceExp_step (.stepExp_MATCH_match (s := { exp := [(N, nE n)] }) (qs' := []) (ams := []) rfl .stepArgmatch_EXP
          (.expprems .refreshPrems_nil hb' rfl (fun _ h => by simp at h))) (.reduceExp_step .stepExp_MATCH_true hr.2))
    · refine .inr ⟨fun vs' _ he L ρ u hD => ?_, u, hstep.trans' h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, fun _ => h3.2.2.2.2 hg⟩
      obtain rfl := hstr he
      exact h1 _ (fun _ _ h => h) _ (dn hD)

end

/-! ## The test -/

/-- `$f(N) = $h(N)`: the type of the parameter and of the result, and `h`. -/
def alIL (S : Store) (f : Id) : Option (Typ × Typ × Id) := match lookupFun S f with
  | some ⟨[.exp _ τ], τr, [.mk [.exp N _] [.exp (.var N₁)] (.mk (.call h [.exp (.var N₂)]) [])]⟩ => if N₁ == N && N₂ == N then some (τ, τr, h) else none
  | _ => none

theorem alIL_sound {S : Store} {f h : Id} (hb : alIL S f = some (τ, τr, h)) :
    ∃ p N τ', lookupFun S f = some ⟨[.exp p τ], τr, [.mk [.exp N τ'] [.exp (.var N)] (.mk (.call h [.exp (.var N)]) [])]⟩ := by
  unfold alIL at hb; split at hb
  · rename_i h1
    split_ifs at hb with h2
    cases hb; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨_, _, _, by rw [h1, h2.1, h2.2]⟩
  · cases hb

/-- The equation `g(X) = g'(X)`. -/
def alEq (M : Module) (g : Name) (q : Stmt) : Option Name := match q.lhs, q.rhs with
  | .app g₁ [.var X s], .app g' [.var X' s'] => if g₁ == g && X' == X && s' == s && !q.attrs.any Check.isOwiseB && q.cond.isEmpty && Maude.subB M 8 "Nat" s && !isKind s && s != "Universal" then some g' else none
  | _, _ => none

theorem alEq_sound {M : Module} {g g' : Name} {q : Stmt} (h : alEq M g q = some g') :
    ∃ X s, q.lhs = .app g [.var X s] ∧ q.rhs = .app g' [.var X s] ∧ ¬ IsOwise q ∧ q.cond = [] ∧ SubsortStar M "Nat" s ∧ isKind s = false ∧ s ≠ "Universal" := by
  unfold alEq at h; split at h
  · rename_i h1 h2
    split_ifs at h with h3
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff, bne_iff_ne, ne_eq] at h3
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h3
    exact ⟨_, _, h1, h2, not_owise h4, h5, Maude.subB_sound h6, h7, h8⟩
  · cases h

/-- The definitions that can be called: closed ones, and other names of them. -/
def calA (v : Ev) (x : Id) (g : Name) : Option (List Typ × Typ) := match calC v x g with
  | some t => some t
  | none => (alIL v.S x).bind fun (τ, τr, h) => (v.M.eqs.findSome? (alEq v.M g)).bind fun g' =>
      if alNatB v.R 8 τ && !gone.contains g' then match calC v h g' with
        | some ([τ₂], τr') => if alNatB v.R 8 τ₂ && tyB τr' τr then some ([τ], τr) else none
        | _ => none
      else none

theorem calA_sound {v : Ev} {E : Engine} {fr : Id → Prop} {bi : Builtins} (hn : ∀ n, HasSort v.M (natLit n) "Nat")
    (hC : ∀ {x g τs τ}, calC v x g = some (τs, τ) → CalOk fr bi v.S v.M E v.R x g τs τ) {x g τs τ} (h : calA v x g = some (τs, τ)) : CalOk fr bi v.S v.M E v.R x g τs τ := by
  unfold calA at h; split at h
  · rename_i t h1; cases h; exact hC h1
  · obtain ⟨⟨τ₁, τr, y⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    split_ifs at h4 with h5
    split at h4
    · rename_i τ₂ τr' h6
      split_ifs at h4 with h7
      cases h4
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h5 h7
      obtain ⟨p, N, τ', h8⟩ := alIL_sound h1
      obtain ⟨q, h9, h10⟩ := List.exists_of_findSome?_eq_some h3
      obtain ⟨X, s, a1, a2, a3, a4, a5, a6, a7⟩ := alEq_sound h10
      rw [tyB_eq h7.2] at h6
      exact al_cal h8 (hC h6) (alNatB_sound h5.1) (alNat_enc h7.1) h9 a3 a1 a2 a4 (fun n => (hn n).up a5) a6 a7 h5.2
    · cases h4

end RuleTr
