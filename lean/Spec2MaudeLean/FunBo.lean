import Spec2MaudeLean.FunSh

/-!
# Truth values as numbers, and results with a range (step H7 of `PLAN.md`)

    $bool(c)                 g(#(C))
    (e) : uN(N)              E >= 0 and E <= 2 ^ N - 1 = true

`nb_eval`: a number, or a truth value as a number, has the same value in the IL and in Maude, or none in both.
`rc_eval`: the condition of an equation is true exactly when the number has a value within the bound.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## What is needed of `g` -/

def sortedB (M : Module) (g : Name) : Bool := M.ops.all fun d => d.name != g || isKind d.range || d.domain.all fun s => !isKind s && s != "Universal"
def hashEq (q : Stmt) : Bool := match q.lhs with | .app _ [.app f [.const _ s]] => f == "#_" && !isKind s | _ => false
/-- `#_` is only applied to arguments that have a sort. -/
def srtOp (d : OpDecl) : Bool := !d.domain.isEmpty && d.domain.all fun s => !isKind s && s != "Universal"
def boTests (M : Module) (g : Name) : List Bool :=
  [freeOpB M g (fun _ => false), sortedB M g, !(Check.rlHeads M).contains g, !gone.contains g, M.eqs.all fun q => decide (topOp q.lhs ≠ some g) || hashEq q,
   freeOpB M "#_" srtOp, sortedB M "#_", !(Check.rlHeads M).contains "#_", M.eqs.all fun q => decide (topOp q.lhs ≠ some "#_")]
def boB (M : Module) (g : Name) : Bool := (boTests M g).all id

section
variable {M : Module} {E : Engine} {R : Rep} {F : Name → Prop}

/-- One argument has no sort. -/
def NsA (M : Module) (as : List Term) : Prop := ∃ a ∈ as, ∀ s, isKind s = false → ¬ HasSort M a s

theorem nsA_ax {as bs : List Term} (hb : List.Forall₂ (AxEq M) as bs) (h : NsA M as) : NsA M bs := by
  obtain ⟨a, hm, hn⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hi' : i < bs.length := hb.length_eq ▸ hi
  exact ⟨_, List.getElem_mem hi', fun s hs hh => hn s hs (.ax ((List.forall₂_iff_get.mp hb).2 i hi hi') hh)⟩

theorem nsA_fit {as : List Term} {d : OpDecl} (h1 : ∀ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal") (h : NsA M as) : ¬ ArgsFit M d as := fun hfit => by
  obtain ⟨a, hm, hn⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hi' : i < d.domain.length := hfit.1 ▸ hi
  have h2 := h1 _ (List.getElem_mem hi')
  have h3 := hfit.2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')
  generalize d.domain[i] = s' at h2 h3
  cases h3 with
  | sort _ _ hh => exact hn _ h2.1 hh
  | kind k => rw [h2.1] at k; cases k
  | universal => exact h2.2 rfl

theorem free_ns {f : Name} (hf : FreeOpN M f fun _ => True) : FreeOpN M f (NsA M) :=
  ⟨fun _ _ hb h => nsA_ax hb h, hf.assoc, hf.comm, hf.poly, fun d hd e he => ⟨(hf.idOp d hd e he).1, fun d' hd' hn as _ h => (hf.idOp d hd e he).2 d' hd' hn as trivial h⟩, hf.iter, hf.mbs, hf.nk⟩

theorem ns1 {f : Name} {u : Term} (hP : FreeOpN M f (NsA M)) (hs : sortedB M f = true) (hu : ∀ s, isKind s = false → ¬ HasSort M u s) :
    ∀ s, isKind s = false → ¬ HasSort M (.app f [u]) s := by
  intro s hk hh
  refine hP.noSort (fun as h d hd hdn hdk => nsA_fit (fun s' hs' => ?_) h) hh hk _ rfl ⟨u, by simp, hu⟩
  have h1 := List.all_eq_true.mp hs d hd
  simp only [hdn, bne_self_eq_false, hdk, Bool.false_or] at h1
  simpa using List.all_eq_true.mp h1 _ hs'

/-- `g(#(u))` is stuck when `u` is. -/
theorem bo_stuck (hU : NuM M E R F) {g : Name} (hb : boB M g = true) {u : Term} (hu : NSt M E R u) : NSt M E R (.app g [.app "#_" [u]]) := by
  simp only [boB, boTests, List.all_cons, List.all_nil, Bool.and_true, id, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hb
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b5⟩ := hb
  have fg := freeOpB_sound (P := fun _ => True) a1 (fun _ _ _ _ => trivial) (fun _ _ h => by cases h)
  have fh := freeOpB_sound (P := NsA M) b1 (fun _ _ => nsA_ax) (fun d _ h as => nsA_fit fun s hs => by
    simp only [srtOp, Bool.and_eq_true, List.all_eq_true] at h; simpa using h.2 s hs)
  have hP : NsA M [u] := ⟨u, by simp, hu.ns⟩
  have hno : ∀ q ∈ M.eqs, topOp q.lhs ≠ some "#_" := fun q hq => by simpa using List.all_eq_true.mp b5 q hq
  have hhash : ∀ q ∈ M.eqs, topOp q.lhs = some g → ∃ c s, q.lhs = .app g [.app "#_" [.const c s]] ∧ isKind s = false := fun q hq ht => by
    have := List.all_eq_true.mp a5 q hq
    simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
    unfold hashEq at this; split at this
    · rename_i f' f s c hl
      rw [hl] at ht; simp only [topOp, Option.some.injEq] at ht; subst ht
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
      exact ⟨_, _, by rw [hl, this.1], this.2⟩
    · cases this
  have ch : Canonical M E (.app "#_" [u]) := fh.canonical hU.hN.hE hU.hN.hf.eqRooted (fun q hq ht => (hno q hq ht).elim) hP (by simpa using hu.can)
    fun q hq ps σ hl _ _ _ => hno q hq (by rw [hl]; rfl)
  refine ⟨fg.canonical hU.hN.hE hU.hN.hf.eqRooted (fun q hq ht => by obtain ⟨c, s, h, -⟩ := hhash q hq ht; exact ⟨_, h⟩) trivial (by simpa using ch) ?_,
    ns1 (free_ns fg.toFreeOpN) a2 (ns1 fh.toFreeOpN b2 hu.ns), fun h hh => ?_, ?_, fun h hh => ?_⟩
  · intro q hq ps σ hl _ _ hfm
    obtain ⟨c, s, h, hk⟩ := hhash q hq (by rw [hl]; rfl)
    rw [hl] at h; simp only [Term.app.injEq, true_and] at h; subst h
    simp only [Term.substs, Term.subst] at hfm
    cases hfm with | cons x1 _ =>
    obtain ⟨bs, h1, h2⟩ := (fh.toFreeOpN.axEq x1).2 _ rfl hP
    simp only [Term.app.injEq, true_and] at h1; subst h1
    cases h2 with | cons x2 _ => exact hu.ns s hk (.ax x2 .const)
  · have h1 : g ≠ h := fun he => a3 (Check.rlHead_mem (he ▸ hh))
    have h2 : "#_" ≠ h := fun he => b3 (Check.rlHead_mem (he ▸ hh))
    simp [cnt, cntL, ind, h1, h2, hu.nr h hh]
  · obtain ⟨h, p1, p2, p3⟩ := hu.mark
    exact ⟨h, p1, p2, by simp only [cnt, cntL]; omega⟩
  · have h1 : g ≠ h := fun he => a4 (he ▸ hh)
    have h2 : "#_" ≠ h := fun he => by subst he; simp [gone] at hh
    simp [cnt, cntL, ind, h1, h2, hu.nd h hh]

end

/-! ## Numbers and truth values -/

inductive NbT (M : Module) (R : Rep) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) : Exp → Term → Prop
  | num (h : NuT R O C .nat e P) : NbT M R O C e P
  | bool (hc : CmT R O C c P) (hg : C x g [boolT] natT) (hb : boB M g = true) : NbT M R O C (.call x [.exp c]) (.app g [.app "#_" [P]])

section
variable {M : Module} {E : Engine} {R : Rep} {F : Name → Prop} {fr : Id → Prop} {bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {K : List Name} {T : SrtT} {A : List Id}
  {O : List VE} {σ : Maude.Subst} {C : Id → Name → List Typ → Typ → Prop}

theorem nov_call1 {x : Id} {c : Exp} (h : NoV fr bi S L η c) : NoV fr bi S L η (.call x [.exp c]) := by
  intro ρ hρ w hD
  cases hD with
  | other h => simp [known] at h
  | call hl ha hd hvv hx h' =>
    obtain ⟨v, hv⟩ := hvv 0 (by simp) (by simpa using hl ▸ Nat.one_pos) ⟨c, rfl⟩
    exact h ρ hρ _ (ha 0 (by simp) _ c v rfl hv)
  | callB hl ha hd hvv hx hb hr =>
    obtain ⟨v, hv⟩ := hvv 0 (by simp) (by simpa using hl ▸ Nat.one_pos) ⟨c, rfl⟩
    exact h ρ hρ _ (ha 0 (by simp) _ c v rfl hv)

theorem nb_eval (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (h : NbT M R O C e P) :
    (∃ n : ℕ, EqStar M E (P.subst σ) (natLit n) ∧ EV fr bi S L η e (nE n)) ∨ (NoV fr bi S L η e ∧ ∃ u, EqStar M E (P.subst σ) u ∧ NSt M E R u) := by
  cases h with
  | num h =>
    rcases nu_eval' (fr := fr) (bi := bi) (S := S) hU hM hη hO hC h with ⟨z, h1, h2, h3⟩ | ⟨⟨h, hm, hn⟩, h2⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h1 rfl)
      exact .inl ⟨n, h2, by simpa [numE] using h3⟩
    · exact .inr ⟨hz_nov hn hm, h2⟩
  | @bool c P x g hc hg hb =>
    rcases cm_eval (fr := fr) (bi := bi) (S := S) hU hM hη hO hC hc with ⟨b, h1, h2⟩ | ⟨⟨h, hm, hn⟩, u, h2, h3⟩
    · have hh : EqStar M E (Term.subst σ (.app "#_" [P])) (boolTerm b) := by
        simp only [Term.subst, Term.substs]
        have := EqStar.cong (f := "#_") (xs := []) (ys := []) h1
        cases b <;> exact this
      rcases call_eval' (fr := fr) (bi := bi) (S := S) (es := [c]) (Ps := [.app "#_" [P]]) (hC hg) rfl rfl (fun i hi => ⟨(.bool b, boolTerm b), fun _ _ _ => by
        obtain rfl : i = 0 := by simpa using hi
        exact ⟨.bool b, hh, h2⟩⟩) with ⟨v, t, k1, k2, k3⟩ | ⟨k1, u₀, k2, ⟨u, k8, -, -, g', p1, p2, p3⟩, k4, k5, k6, k7⟩
      · cases k1; exact .inl ⟨_, k2, by simpa [strip] using k3⟩
      · have hng : ∀ g' ∈ gone, g ≠ g' := fun g' hg' he => by
          simp only [boB, boTests, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', id] at hb
          have := hb.2.2.2.1; rw [he] at this; simp [hg'] at this
        exact .inr ⟨k1, _, k2, k4, k5, k6, ⟨g', p1, p2, (axEq_pos p1 (k8.of_canonical k4)).mpr p3⟩, fun g' hg' => k7 (fun h => hng g h rfl) g' hg' (hU.rest.2.2.1 g' hg').2⟩
    · refine .inr ⟨nov_call1 (hz_nov hn hm), _, ?_, bo_stuck hU hb h3⟩
      simp only [Term.subst, Term.substs]
      exact EqStar.cong (xs := []) (ys := []) (EqStar.cong (xs := []) (ys := []) h2)

/-- The condition `P >= 0 and P <= B`. -/
def rcQ (P B : Term) : Term × Term := (.app "_>=_" [P, .const "0" "Zero"], .app "_<=_" [P, B])

/-- **The condition is true exactly for a number up to the bound.** -/
theorem rc_eval (hP : pairB M "_and_" = true) (hU : NuM M E R F) {P B : Term} {Q : List Term} {m : ℕ} (hB : EqStar M E (B.subst σ) (natLit m))
    (ho : Q = [(rcQ P B).1, (rcQ P B).2] ∨ Q = [(rcQ P B).2, (rcQ P B).1]) :
    (∀ n : ℕ, EqStar M E (P.subst σ) (natLit n) → EqStar M E (Term.subst σ (.app "_and_" Q)) (boolC (decide (n ≤ m)))) ∧
      ∀ u, EqStar M E (P.subst σ) u → NSt M E R u → ∃ v, EqStar M E (Term.subst σ (.app "_and_" Q)) v ∧ Canonical M E v ∧ ¬ AxEq M v trueT := by
  constructor
  · intro n h
    have h1 : EqStar M E (Term.subst σ (rcQ P B).1) (boolC true) := by
      simp only [rcQ, Term.subst, Term.substs]
      refine (star2 h (.ax .refl)).trans' (star_bi ?_)
      have : E.builtin (.app "_>=_" [natLit n, .const "0" "Zero"]) (if (n : ℤ) ≥ 0 then trueT else falseT) := hU.hN.hk.int_ge n 0
      rwa [if_pos (Int.natCast_nonneg n)] at this
    have h2 : EqStar M E (Term.subst σ (rcQ P B).2) (boolC (decide (n ≤ m))) := by
      simp only [rcQ, Term.subst, Term.substs]
      refine (star2 h hB).trans' (star_bi ?_)
      have := hU.hN.hk.nat_le n m
      simpa [boolC] using this
    rcases ho with rfl | rfl <;> simp only [Term.subst, Term.substs]
    · simpa using (star2 h1 h2).trans' (hU.hN.and _ _)
    · simpa using (star2 h2 h1).trans' (hU.hN.and _ _)
  · intro u h hs
    have k1 : NSt M E R (.app "_>=_" [u, intLit 0]) := hU.stuck (by simp [arOps]) hs.ar (hU.arI 0) (.inl hs)
    have k2 : NSt M E R (.app "_<=_" [u, intLit m]) := hU.stuck (by simp [arOps]) hs.ar (hU.arI m) (.inl hs)
    have h1 : EqStar M E (Term.subst σ (rcQ P B).1) (.app "_>=_" [u, intLit 0]) := by
      simp only [rcQ, Term.subst, Term.substs]; exact star2 h (.ax .refl)
    have h2 : EqStar M E (Term.subst σ (rcQ P B).2) (.app "_<=_" [u, intLit m]) := by
      simp only [rcQ, Term.subst, Term.substs]; exact star2 h hB
    have := and_st hP hU k1.can (ng_of hU (by simp [gone]) (k1.nd _ (by simp [gone]))) k2 (.inl ⟨rfl, rfl⟩) h1 h2 (ho.elim (fun h => .inl rfl) fun h => .inl rfl)
    have h' := and_st hP hU k1.can (ng_of hU (by simp [gone]) (k1.nd _ (by simp [gone]))) k2 (.inl ⟨rfl, rfl⟩) h1 h2 (.inr rfl)
    rcases ho with rfl | rfl <;> simp only [Term.subst, Term.substs]
    exacts [this, h']

end

end RuleTr
