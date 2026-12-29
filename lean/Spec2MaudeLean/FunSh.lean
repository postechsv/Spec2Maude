import Spec2MaudeLean.FunSg

/-!
# Two clauses with conditions on numbers: Maude and the test (step H7 of `PLAN.md`)

`sg_correct`: the definition has the same results in Maude. `sgC`: the test; `checked_sg`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Conditions that exclude each other -/

/-- The comparisons of a condition. -/
def cj : Exp → List Exp
  | .bin (.bool .and) a b => cj a ++ cj b
  | e => [e]

/-- `q` is the opposite of `p`. -/
def ng : Exp → Exp → Bool
  | .cmp (.num .lt) a b, .cmp (.num .le) b' a' | .cmp (.num .le) a b, .cmp (.num .lt) b' a' => exB a a' && exB b b'
  | _, _ => false

def dj (c₁ c₂ : Exp) : Bool := (cj c₁).any fun p => (cj c₂).any fun q => ng p q

section
variable {M : Module} {E : Engine} {R : Rep} {F : Name → Prop} {fr : Id → Prop} {bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {K : List Name} {T : SrtT} {A : List Id}
  {O : List VE} {σ : Maude.Subst} {C : Id → Name → List Typ → Typ → Prop} {ρ : Id → Exp → Prop}

theorem cj_tr : ∀ {c : Exp}, Den fr bi S L ρ c (.bool true) → ∀ p ∈ cj c, Den fr bi S L ρ p (.bool true) := by
  intro c
  fun_induction cj c with
  | case1 a b ih₁ ih₂ =>
    intro hD p hp
    have : Den fr bi S L ρ a (.bool true) ∧ Den fr bi S L ρ b (.bool true) := by
      generalize hw : Exp.bool true = w at hD
      cases hD with
      | other h => simp [known] at h
      | binBool h1 h2 =>
        rename_i x y
        cases x <;> cases y <;> simp [boolbin] at hw
        exact ⟨h1, h2⟩
    rcases List.mem_append.mp hp with hp | hp
    exacts [ih₁ this.1 p hp, ih₂ this.2 p hp]
  | case2 c _ => intro hD p hp; rw [List.mem_singleton.mp hp]; exact hD

theorem cj_co (h : CoT R O C c P) : ∀ p ∈ cj c, ∃ P', CmT R O C p P' := by
  have one : ∀ {c P}, CmT R O C c P → cj c = [c] := fun h => by cases h <;> rfl
  cases h with
  | cm h => intro p hp; rw [one h] at hp; rw [List.mem_singleton.mp hp]; exact ⟨_, h⟩
  | and h₁ h₂ _ =>
    intro p hp; simp only [cj, one h₁, one h₂, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl; exacts [⟨_, h₁⟩, ⟨_, h₂⟩]

theorem num_ng {a b : Num} (h : numcmp .lt a b = some true) (h' : numcmp .le b a = some true) : False := by
  cases a <;> cases b <;> simp [numcmp] at h h'
  · omega
  · omega
  · exact absurd h (not_lt.mpr h')
  · exact absurd h (not_lt.mpr h')

/-- **Opposite conditions do not hold together.** -/
theorem dj_no (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (hd : dj c₁ c₂ = true) (hc : CoT R O C c₁ P) (hρ : ∀ y w, ρ y w → w = strip (η y))
    (h1 : Den fr bi S L ρ c₁ (.bool true)) (h2 : Den fr bi S L ρ c₂ (.bool true)) : False := by
  obtain ⟨p, hp, h3⟩ := List.any_eq_true.mp hd
  obtain ⟨q, hq, h4⟩ := List.any_eq_true.mp h3
  have d1 := cj_tr h1 p hp
  have d2 := cj_tr h2 q hq
  obtain ⟨P', h5⟩ := cj_co hc p hp
  have un : ∀ {k e Q}, NuT R O C k e Q → ∀ {n m}, Den fr bi S L ρ e (.num n) → Den fr bi S L ρ e (.num m) → n = m := fun h _ _ g g' => by
    rcases nu_eval hU hM hη hO hC h with ⟨z, -, -, e⟩ | ⟨e, -⟩
    · have := (e.1 ρ hρ _ g).trans (e.1 ρ hρ _ g').symm; simpa using this
    · exact (e ρ hρ _ g).elim
  have cn : ∀ {op a b}, Den fr bi S L ρ (.cmp (.num op) a b) (.bool true) → ∃ n m, Den fr bi S L ρ a (.num n) ∧ Den fr bi S L ρ b (.num m) ∧ numcmp op n m = some true := fun h => by
    cases h with
    | other h => simp [known] at h
    | cmpNum g1 g2 g3 => exact ⟨_, _, g1, g2, g3⟩
  unfold ng at h4
  split at h4
  · rw [Bool.and_eq_true] at h4
    obtain rfl := exB_eq h4.1; obtain rfl := exB_eq h4.2
    cases h5 with | lt k1 k2 =>
    obtain ⟨n, m, g1, g2, g3⟩ := cn d1
    obtain ⟨m', n', g1', g2', g3'⟩ := cn d2
    rw [un k1 g1 g2', un k2 g2 g1'] at g3
    exact num_ng g3 g3'
  · rw [Bool.and_eq_true] at h4
    obtain rfl := exB_eq h4.1; obtain rfl := exB_eq h4.2
    cases h5 with | le k1 k2 =>
    obtain ⟨n, m, g1, g2, g3⟩ := cn d1
    obtain ⟨m', n', g1', g2', g3'⟩ := cn d2
    rw [un k1 g1 g2', un k2 g2 g1'] at g3
    exact num_ng g3' g3
  · cases h4

end

/-! ## The equations -/

/-- An equation: its variables, their sorts, the result and the condition. -/
structure SgE where
  X : Name
  Y : Name
  s₀ : Name
  s₁ : Name
  P : Term
  Pc : Term
  k : NumTyp

def SgE.O (d : SgE) (τ₀ τ₁ : Typ) (i j : Id) : List VE := [⟨i, τ₀, d.X, d.s₀, .own⟩, ⟨j, τ₁, d.Y, d.s₁, .own⟩]

/-- The equation `q` is the translation of the clause `f(i, j) = b -- if c`. -/
structure SgOk (M : Module) (R : Rep) (T : SrtT) (C : Id → Name → List Typ → Typ → Prop) (g : Name) (τ₀ τ₁ τ : Typ) (i j : Id) (b c : Exp) (q : Stmt) (d : SgE) : Prop where
  ne : d.X ≠ d.Y
  how : ¬ IsOwise q
  hl : q.lhs = .app g [.var d.X d.s₀, .var d.Y d.s₁]
  hr : q.rhs = d.P
  hcd : q.cond = [.eq d.Pc trueT]
  hc : CoT R (d.O τ₀ τ₁ i j) C c d.Pc
  hb : NuT R (d.O τ₀ τ₁ i j) C d.k b d.P
  enc : ∀ z, (d.k = .nat → 0 ≤ z) → Enc R .own τ (numE d.k z) (intLit z)
  srt : ∀ v ∈ d.O τ₀ τ₁ i j, SrtV M R T v

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}
  {C : Id → Name → List Typ → Typ → Prop} {τ₀ τ₁ τ : Typ} {i j : Id}

/-- The condition of an equation holds exactly when the condition of the clause has the value `true`. -/
theorem sg_cond (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (hnb : nuB M R = true) (hP : pairB M "_and_" = true)
    {b e : Exp} {k : ℕ} (hI : ClI i j k b e) {g : Name} {q : Stmt} {d : SgE} (h : SgOk M R T C g τ₀ τ₁ τ i j b e q d) {η : Id → Exp} (hη : ∀ y ∈ [i, j], IsVal (η y)) {σ σ' : Maude.Subst} (hO : Vars M R [i, j] (d.O τ₀ τ₁ i j) η σ) :
    (CondE M E σ q.cond σ' ↔ σ' = σ ∧ EV fr bi S [i, j] η e (.bool true)) ∧ ((∃ x, EV fr bi S [i, j] η e (.bool x)) ∨ ∃ h ∈ hz e, NoV fr bi S [i, j] η h) := by
  have hN := hv.bd.sk.hN
  have hU : NuM M E R _ := ⟨hN, hv.hMo, hv.hrl, hv.bd.canon, hnb⟩
  rw [h.hcd]
  rcases co_eval (S := S) (fr := fr) (bi := bi) hP hU hv.wm hη hO hC h.hc with ⟨x, h1, h2⟩ | ⟨h1, u, h2, h3, h4⟩
  · refine ⟨?_, .inl ⟨x, h2⟩⟩
    rw [hN.cond_iff h1 (hN.boolCan _) (r := trueT) (b := trueT) (.ax .refl) (hN.boolCan true), hN.boolI]
    refine and_congr_right fun _ => ⟨fun hx => hx ▸ h2, fun h' => ?_⟩
    have := h2.1 _ (fun _ _ h => h.2) _ (ev_den hη hI.fc hI.ic h')
    simpa using this.symm
  · refine ⟨?_, .inr h1⟩
    rw [hN.cond_iff h2 h3 (r := trueT) (b := trueT) (.ax .refl) (hN.boolCan true)]
    refine ⟨fun h => (h4 h.2).elim, fun ⟨_, h'⟩ => ?_⟩
    obtain ⟨h, hm, hn⟩ := h1
    exact (hz_nov hn hm _ (fun _ _ h => h.2) _ (ev_den hη hI.fc hI.ic h')).elim

/-- An equation whose condition holds gives the result of the clause. -/
theorem sg_star (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (hnb : nuB M R = true) (hP : pairB M "_and_" = true)
    {b e : Exp} {k : ℕ} (hI : ClI i j k b e) {g : Name} {q : Stmt} {d : SgE} (h : SgOk M R T C g τ₀ τ₁ τ i j b e q d) (hq : q ∈ M.eqs) {η : Id → Exp} (hη : ∀ y ∈ [i, j], IsVal (η y))
    {t₀ t₁ : Term} (h₀ : Enc R .own τ₀ (η i) t₀) (h₁ : Enc R .own τ₁ (η j) t₁) :
    ((∃ x, EV fr bi S [i, j] η e (.bool x)) ∨ ∃ h ∈ hz e, NoV fr bi S [i, j] η h) ∧
    (EV fr bi S [i, j] η e (.bool true) → (∃ v t, Enc R .own τ v t ∧ EqStar M E (.app g [t₀, t₁]) t ∧ EV fr bi S [i, j] η b v ∧ strip v = v) ∨ ((∃ h ∈ hz b, NoV fr bi S [i, j] η h) ∧ StkW M E R (.app g [t₀, t₁]))) := by
  have hN := hv.bd.sk.hN
  have hU : NuM M E R _ := ⟨hN, hv.hMo, hv.hrl, hv.bd.canon, hnb⟩
  have srt : ∀ {τ v t y X s}, (⟨y, τ, X, s, .own⟩ : VE) ∈ d.O τ₀ τ₁ i j → Enc R .own τ v t → HasSort M t s ∧ isKind s = false ∧ s ≠ "Universal" := fun hm he => by
    obtain ⟨h1, h2, h3⟩ := h.srt _ hm
    exact ⟨(enc_sort hv.bd.srt he).1.up h3, h1, h2⟩
  obtain ⟨a1, a2, a3⟩ := srt (.head _) h₀
  obtain ⟨b1, b2, b3⟩ := srt (.tail _ (.head _)) h₁
  let σ : Maude.Subst := [((d.X, d.s₀), t₀), ((d.Y, d.s₁), t₁)]
  have hX : Term.subst σ (.var d.X d.s₀) = t₀ := by simp [σ, Term.subst, Maude.Subst.lookup]
  have hY : Term.subst σ (.var d.Y d.s₁) = t₁ := by simp [σ, Term.subst, Maude.Subst.lookup, Ne.symm h.ne]
  have hO : Vars M R [i, j] (d.O τ₀ τ₁ i j) η σ := by
    intro v hv
    simp only [SgE.O, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by simp, t₀, h₀, by rw [hX]; exact .refl⟩
    · exact ⟨by simp, t₁, h₁, by rw [hY]; exact .refl⟩
  refine ⟨(sg_cond (σ' := σ) hv hC hnb hP hI h hη hO).2, fun he => ?_⟩
  have hstep : EqStar M E (.app g [t₀, t₁]) (d.P.subst σ) := by
    have := EqTop.ordinary (E := E) (t := .app g [t₀, t₁]) (σ := σ) (σ' := σ) hq h.how
      ⟨⟨substOk_cons a1 a2 a3 (substOk_cons b1 b2 b3 substOk_nil), fun x => by rw [h.hl]; simp [σ, Term.vars, Term.varsL]⟩, by
        rw [h.hl]; simp only [Term.subst, Term.substs] at hX hY ⊢; rw [hX, hY]; exact .refl⟩ ((sg_cond hv hC hnb hP hI h hη hO).1.mpr ⟨rfl, he⟩)
    rw [h.hr] at this
    exact .step (.top this) (.ax .refl)
  rcases nu_eval' (S := S) (fr := fr) (bi := bi) hU hv.wm hη hO hC h.hb with ⟨z, h1, h2, h3⟩ | ⟨h1, u, h2, h3⟩
  · exact .inl ⟨_, _, h.enc z h1, hstep.trans' h2, h3, by unfold numE; split <;> rfl⟩
  · obtain ⟨u', g1, g2, g3, g4⟩ := h3.w h2
    exact .inr ⟨h1, u', hstep.trans' g1, g2, g3, g4⟩

/-- The tests of the definition. -/
structure SgH (S : Store) (M : Module) (R : Rep) (T : SrtT) (C : Id → Name → List Typ → Typ → Prop) (k : ℕ) (g : Name) (τ₀ τ₁ τ : Typ) (i j : Id) (b₁ c₁ b₂ c₂ : Exp) : Prop where
  nu : nuB M R = true
  pr : pairB M "_and_" = true
  t₀ : TyOk S τ₀
  t₁ : TyOk S τ₁
  n₀ : ∀ v t, Enc R .own τ₀ v t → ∃ n, v = .num n
  n₁ : ∀ v t, Enc R .own τ₁ v t → ∃ n, v = .num n
  ij : i ≠ j
  I₁ : ClI i j k b₁ c₁
  I₂ : ClI i j k b₂ c₂
  dj : dj c₁ c₂ = true
  hz : ∀ h ∈ hz c₁, h ∈ hz c₂
  e₁ : ∃ q ∈ M.eqs, ∃ d, SgOk M R T C g τ₀ τ₁ τ i j b₁ c₁ q d
  e₂ : ∃ q ∈ M.eqs, ∃ d, SgOk M R T C g τ₀ τ₁ τ i j b₂ c₂ q d
  un : ∀ q ∈ M.eqs, topOp q.lhs = some g → ∃ d, SgOk M R T C g τ₀ τ₁ τ i j b₁ c₁ q d ∨ SgOk M R T C g τ₀ τ₁ τ i j b₂ c₂ q d
  fr : FreeOp M g fun _ => True
  po : PosOk M g
  en : R.encName g = false
  rl : ¬ RlHead M g

/-- One clause applies, or none and the call is stuck. -/
theorem sg_core (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ)
    {x p₀ p₁ : Id} {g : Name} {b₁ c₁ b₂ c₂ : Exp} {k : ℕ} (hx : lookupFun S x = some ⟨[.exp p₀ τ₀, .exp p₁ τ₁], τ, [cl2 τ₀ τ₁ i j b₁ c₁, cl2 τ₀ τ₁ i j b₂ c₂]⟩)
    (H : SgH S M R T C k g τ₀ τ₁ τ i j b₁ c₁ b₂ c₂) {n₀ n₁ : Num} {t₀ t₁ : Term} (h₀ : Enc R .own τ₀ (.num n₀) t₀) (h₁ : Enc R .own τ₁ (.num n₁) t₁) :
    (∃ (η : Id → Exp) (b : Exp), (b = b₁ ∨ b = b₂) ∧
        ((∃ v t, Enc R .own τ v t ∧ EqStar M E (.app g [t₀, t₁]) t ∧ EV fr bi S [i, j] η b v ∧ strip v = v) ∨ ((∃ h ∈ hz b, NoV fr bi S [i, j] η h) ∧ StkW M E R (.app g [t₀, t₁]))) ∧
        (∀ {L ρ u}, Den fr bi S L ρ (.call x ([Exp.num n₀, .num n₁].map .exp)) u → Den fr bi S [i, j] (ρ2 i j η) b u) ∧ ∀ w, EV fr bi S [i, j] η b w → HasR fr bi S w (.call x [.exp (.num n₀), .exp (.num n₁)])) ∨
      ((∀ {L ρ u}, ¬ Den fr bi S L ρ (.call x ([Exp.num n₀, .num n₁].map .exp)) u) ∧ Canonical M E (.app g [t₀, t₁])) := by
  have hN := hv.bd.sk.hN
  obtain ⟨hnb, hP, ht₀, ht₁, -, -, hij, I₁, I₂, hd, hz', e₁, e₂, un, hfr, -, -, -⟩ := H
  have hU : NuM M E R _ := ⟨hN, hv.hMo, hv.hrl, hv.bd.canon, hnb⟩
  let η : Id → Exp := fun y => if y = i then .num n₀ else .num n₁
  have η₀ : η i = .num n₀ := by simp [η]
  have η₁ : η j = .num n₁ := by simp [η, hij.symm]
  have hη : ∀ y ∈ [i, j], IsVal (η y) := fun y _ => by dsimp only [η]; split <;> exact .num _
  obtain ⟨q₁, m₁, d₁, o₁⟩ := e₁
  obtain ⟨q₂, m₂, d₂, o₂⟩ := e₂
  obtain ⟨s₁, r₁⟩ := sg_star hv hC hnb hP I₁ o₁ m₁ hη (η₀ ▸ h₀) (η₁ ▸ h₁)
  obtain ⟨s₂, r₂⟩ := sg_star hv hC hnb hP I₂ o₂ m₂ hη (η₀ ▸ h₀) (η₁ ▸ h₁)
  have hρ : ∀ y w, ρ2 i j η y w → w = strip (η y) := fun _ _ h => h.2
  -- the results in the IL
  have hS : ∀ {L ρ u}, Den fr bi S L ρ (.call x ([Exp.num n₀, .num n₁].map .exp)) u →
      (EV fr bi S [i, j] η c₁ (.bool true) ∧ Den fr bi S [i, j] (ρ2 i j η) b₁ u) ∨
        (EV fr bi S [i, j] η c₁ (.bool false) ∧ EV fr bi S [i, j] η c₂ (.bool true) ∧ Den fr bi S [i, j] (ρ2 i j η) b₂ u) := by
    intro L ρ u hD
    obtain ⟨L', ρ', hD'⟩ := den_call hx (by simp) (by simp [isAt]) hD
    have st : ∀ {c' x}, ((∃ x, EV fr bi S [i, j] η c' (.bool x)) ∨ ∃ h ∈ hz c', NoV fr bi S [i, j] η h) → Den fr bi S [i, j] (ρ2 i j η) c' (.bool x) → EV fr bi S [i, j] η c' (.bool x) := by
      rintro c' x (⟨x', h⟩ | ⟨h, hm, hn⟩) hD
      · have := h.1 _ hρ _ hD; simp only [Exp.bool.injEq] at this; exact this ▸ h
      · exact (hz_nov hn hm _ hρ _ hD).elim
    rcases sg_sound hij η₀ η₁ I₁ I₂ hD' with ⟨a, b⟩ | ⟨a, b, c⟩
    exacts [.inl ⟨st s₁ a, b⟩, .inr ⟨st s₁ a, st s₂ b, c⟩]
  have hno : EV fr bi S [i, j] η c₁ (.bool true) → EV fr bi S [i, j] η c₂ (.bool true) → False := fun a b => by
    have hO : Vars M R [i, j] (d₁.O τ₀ τ₁ i j) η [((d₁.X, d₁.s₀), t₀), ((d₁.Y, d₁.s₁), t₁)] := by
      intro v hv
      simp only [SgE.O, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by simp, t₀, η₀ ▸ h₀, by simp [Term.subst, Maude.Subst.lookup]; exact .refl⟩
      · exact ⟨by simp, t₁, η₁ ▸ h₁, by simp [Term.subst, Maude.Subst.lookup, Ne.symm o₁.ne]; exact .refl⟩
    exact dj_no hU hv.wm hη hO hC hd o₁.hc hρ (ev_den hη I₁.fc I₁.ic a) (ev_den hη I₂.fc I₂.ic b)
  have hf1 : EV fr bi S [i, j] η c₂ (.bool true) → EV fr bi S [i, j] η c₁ (.bool false) := fun b => by
    rcases s₁ with ⟨x, h⟩ | ⟨h, hm, hn⟩
    · cases x with
      | false => exact h
      | true => exact (hno h b).elim
    · exact (hz_nov hn (hz' h hm) _ hρ _ (ev_den hη I₂.fc I₂.ic b)).elim
  by_cases a₁ : EV fr bi S [i, j] η c₁ (.bool true)
  · refine .inl ⟨η, b₁, .inl rfl, r₁ a₁, fun hD => ?_, fun w hw => sg_complete hv.hF hij η₀ η₁ ht₀ ht₁ I₁ I₂ hx (.inl ⟨a₁, hw⟩)⟩
    rcases hS hD with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · have := a₁.1 _ hρ _ (ev_den hη I₁.fc I₁.ic h); simp at this
  · by_cases a₂ : EV fr bi S [i, j] η c₂ (.bool true)
    · refine .inl ⟨η, b₂, .inr rfl, r₂ a₂, fun hD => ?_, fun w hw => sg_complete hv.hF hij η₀ η₁ ht₀ ht₁ I₁ I₂ hx (.inr ⟨hf1 a₂, a₂, hw⟩)⟩
      rcases hS hD with ⟨h, -⟩ | ⟨-, -, h⟩
      exacts [(a₁ h).elim, h]
    · refine .inr ⟨fun hD => ?_, ?_⟩
      · rcases hS hD with ⟨h, -⟩ | ⟨-, h, -⟩
        exacts [(a₁ h).elim, (a₂ h).elim]
      · refine hfr.toFreeOpN.canonical hv.hE hN.hf.eqRooted (fun q hq ht => ?_) trivial (by simpa using ⟨hv.bd.canon h₀, hv.bd.canon h₁⟩) ?_ fun bs u _ hbi => ?_
        · obtain ⟨d, h | h⟩ := un q hq ht <;> exact ⟨_, h.hl⟩
        · intro q hq ps σ σ' hql _ _ hfm hcd
          obtain ⟨d, h⟩ := un q hq (by rw [hql]; rfl)
          have key : ∀ {b c'}, SgOk M R T C g τ₀ τ₁ τ i j b c' q d → ClI i j k b c' → ¬ EV fr bi S [i, j] η c' (.bool true) → False := fun h hI hn => by
            have h0 := h.hl
            rw [hql] at h0; simp only [Term.app.injEq, true_and] at h0; subst h0
            simp only [Term.substs] at hfm
            cases hfm with | cons x1 hfm => cases hfm with | cons x2 _ =>
            have hO : Vars M R [i, j] (d.O τ₀ τ₁ i j) η σ := by
              intro v hv
              simp only [SgE.O, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              exacts [⟨by simp, t₀, η₀ ▸ h₀, x1⟩, ⟨by simp, t₁, η₁ ▸ h₁, x2⟩]
            exact hn ((sg_cond hv hC hnb hP hI h hη hO).1.mp hcd).2
          rcases h with h | h
          exacts [key h I₁ a₁, key h I₂ a₂]
        · obtain ⟨g', cs, d, h1, hd, hn, hs, -⟩ := hv.hE.builtin_special hbi
          cases h1; exact hfr.special d hd hn hs

/-- **The definition has the same results.** -/
theorem sg_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ)
    {x p₀ p₁ : Id} {f : Name × Name} {b₁ c₁ b₂ c₂ : Exp} {k : ℕ} (hx : lookupFun S x = some ⟨[.exp p₀ τ₀, .exp p₁ τ₁], τ, [cl2 τ₀ τ₁ i j b₁ c₁, cl2 τ₀ τ₁ i j b₂ c₂]⟩)
    (hin₀ : τ₀ ∈ c.inputTypes ∨ ∀ v, ValOf S τ₀ v → ∃ u, c.enc τ₀ v u) (hin₁ : τ₁ ∈ c.inputTypes ∨ ∀ v, ValOf S τ₁ v → ∃ u, c.enc τ₁ v u) (H : SgH S M R T C k f.1 τ₀ τ₁ τ i j b₁ c₁ b₂ c₂) : DefSameD S M E fr bi c x f := by
  refine ⟨_, hx, by simp [isExpParam], fun y' t ht => by simp at ht; rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption, fun vs ts hl henc v => ?_⟩
  obtain ⟨-, hlt, hall⟩ := henc
  match vs, ts, hl, hlt with
  | [v₀, v₁], [t₀, t₁], _, _ =>
    have h₀ : Enc R .own τ₀ v₀ t₀ := hv.hc ▸ hall 0 (by simp [paramTypes]) (by simp) (by simp)
    have h₁ : Enc R .own τ₁ v₁ t₁ := hv.hc ▸ hall 1 (by simp [paramTypes]) (by simp) (by simp)
    obtain ⟨n₀, rfl⟩ := H.n₀ _ _ h₀
    obtain ⟨n₁, rfl⟩ := H.n₁ _ _ h₁
    have hcall : callTerm f [t₀, t₁] = .app f.1 [t₀, t₁] := rfl
    rw [hcall]
    have hρ : ∀ {η : Id → Exp}, ∀ y w, ρ2 i j η y w → w = strip (η y) := fun _ _ h => h.2
    have hdn : ∀ {v'}, CallEval fr bi S x ([.num n₀, .num n₁].map .exp) v' → Den fr bi S [] (fun _ _ => False) (.call x ([Exp.num n₀, .num n₁].map .exp)) (strip v') := by
      rintro v' ⟨hr, hv'⟩
      exact den_reduce hr _ _ rfl (.data (isVal_data hv'))
    suffices h : (∃ v', CallEval fr bi S x ([.num n₀, .num n₁].map .exp) v' ∧ SameVal v v') ↔ MaudeResults M E c τ (.app f.1 [t₀, t₁]) v from ⟨fun _ => h.1, fun _ => h.2⟩
    rcases sg_core hv hC hx H h₀ h₁ with ⟨η, b, -, ⟨w, t, h1, h2, h3, h4⟩ | ⟨⟨h, hm, h1⟩, h2⟩, hs, hc⟩ | ⟨hn, hcan⟩
    · have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl h2 h1
      constructor
      · rintro ⟨v', hce, hs'⟩
        refine hres.mpr (strip_sameVal (enc_val h1) (sameVal_isVal hs' hce.2) ?_)
        rw [sameVal_strip hs', h4, h3.1 _ hρ _ (hs (hdn hce))]
      · intro hmr
        have hsv := hres.mp hmr
        obtain ⟨r, hr, hsr⟩ := hc _ h3
        have hvl : IsVal v := by obtain ⟨_, _, _, _, _, he, _⟩ := hmr; rw [hv.hc] at he; exact enc_val he
        exact ⟨r, ⟨hr.2, hr.1⟩, strip_sameVal hvl hr.1 (by rw [← sameVal_strip hsv, hsr, h4])⟩
    · constructor
      · rintro ⟨v', hce, -⟩; exact (hz_nov h1 hm _ hρ _ (hs (hdn hce))).elim
      · intro hmr; exact (stk_result hv (.ax .refl) h2 hmr).elim
    · constructor
      · rintro ⟨v', hce, -⟩; exact (hn (hdn hce)).elim
      · intro hmr
        refine (stk_result hv (.ax .refl) ⟨_, .ax .refl, hcan, fun g hg => ?_, f.1, H.po, H.en, pos_app_self _ _⟩ hmr).elim
        have : f.1 ≠ g := by rintro rfl; exact H.rl hg
        simp [cnt, cntL, ind, this, enc_cnt hv.hMo h₀ (hv.hrl g hg), enc_cnt hv.hMo h₁ (hv.hrl g hg)]

/-- The definition can be called, when its bodies always have values. -/
theorem sg_cal (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ)
    {x p₀ p₁ : Id} {g : Name} {b₁ c₁ b₂ c₂ : Exp} {k : ℕ} (hx : lookupFun S x = some ⟨[.exp p₀ τ₀, .exp p₁ τ₁], τ, [cl2 τ₀ τ₁ i j b₁ c₁, cl2 τ₀ τ₁ i j b₂ c₂]⟩)
    (H : SgH S M R T C k g τ₀ τ₁ τ i j b₁ c₁ b₂ c₂) (hz₁ : hz b₁ = []) (hz₂ : hz b₂ = [])
    (hkr : ∀ d ∈ M.ops, d.name = g → isKind d.range = true) : CalOk fr bi S M E R x g [τ₀, τ₁] τ := by
  intro vs ts hl hlt henc
  match vs, ts, hl, hlt with
  | [v₀, v₁], [t₀, t₁], _, _ =>
    have h₀ : Enc R .own τ₀ v₀ t₀ := henc 0 (by simp) (by simp) (by simp)
    have h₁ : Enc R .own τ₁ v₁ t₁ := henc 1 (by simp) (by simp) (by simp)
    obtain ⟨n₀, rfl⟩ := H.n₀ _ _ h₀
    obtain ⟨n₁, rfl⟩ := H.n₁ _ _ h₁
    have hstr : ∀ {vs' : List Exp}, vs'.map strip = [Exp.num n₀, .num n₁].map strip → vs' = [.num n₀, .num n₁] := by
      intro vs' h
      have hl := congrArg List.length h
      match vs', hl with
      | [a, b], _ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        rw [strip_num_inv h.1, strip_num_inv h.2]
    rcases sg_core hv hC hx H h₀ h₁ with ⟨η, b, hb, ⟨w, t, h1, h2, h3, h4⟩ | ⟨⟨h, h1, -⟩, -⟩, hs, hc⟩ | ⟨hn, hcan⟩
    · refine .inl ⟨w, t, h1, h2, fun vs' _ h => ?_⟩
      obtain rfl := hstr h
      obtain ⟨r, hr, hsr⟩ := hc _ h3
      exact ⟨fun L ρ u hD => by rw [h4, h3.1 _ (fun _ _ h => h.2) _ (hs hD)], r, ⟨hr.2, hr.1⟩, by rw [hsr, h4]⟩
    · rcases hb with rfl | rfl
      · rw [hz₁] at h1; cases h1
      · rw [hz₂] at h1; cases h1
    · have hcz : ∀ h, g ≠ h → R.encName h = false → cnt (ind h) (.app g [t₀, t₁]) = 0 := fun h h1 h2 => by
        simp [cnt, cntL, ind, h1, enc_cnt hv.hMo h₀ h2, enc_cnt hv.hMo h₁ h2]
      have hrz : ∀ h, RlHead M h → cnt (ind h) (.app g [t₀, t₁]) = 0 := fun h hh => hcz h (fun he => H.rl (he ▸ hh)) (hv.hrl h hh)
      refine .inr ⟨fun vs' _ h L ρ u hD => ?_, _, .ax .refl, ⟨_, .ax .refl, hcan, hrz, g, H.po, H.en, pos_app_self _ _⟩, hcan, fun s hs h => ?_, hrz, fun h0 h hh => hcz h fun he => h0 (he ▸ hh)⟩
      · obtain rfl := hstr h; exact hn hD
      · exact H.fr.toFreeOpN.noSort (fun _ _ d hd hn hk => by rw [hkr d hd hn] at hk; cases hk) h hs _ rfl trivial

end

/-! ## The test -/

def cmD (v : Ev) (cc : Id → Name → Option (List Typ × Typ)) (O : List VE) : Exp → Term → Bool
  | .cmp (.num .lt) a b, .app "_<_" [P, Q] | .cmp (.num .le) a b, .app "_<=_" [P, Q] | .cmp (.num .gt) a b, .app "_>_" [P, Q] | .cmp (.num .ge) a b, .app "_>=_" [P, Q] => (nuD v cc O 12 true a P && nuD v cc O 12 true b Q) || (nuD v cc O 12 false a P && nuD v cc O 12 false b Q)
  | .cmp (.poly .eq) a b, .app "_==_" [P, Q] | .cmp (.poly .ne) a b, .app "_=/=_" [P, Q] => (toC v.R O 12 a P && toC v.R O 12 b Q) ||
      match accC v.R O a P, accC v.R O b Q with | some τ, some τ' => tyB τ τ' | _, _ => false
  | _, _ => false
abbrev cmC (v : Ev) := cmD v (calC v)
def coC (v : Ev) (O : List VE) (c : Exp) (P : Term) : Bool :=
  cmC v O c P || match c, P with
  | .bin (.bool .and) a b, .app "_and_" [P, Q] => (cmC v O a P && cmC v O b Q) || (cmC v O a Q && cmC v O b P)
  | _, _ => false

theorem eqC_sound {R : Rep} {O : List VE} (h : ((toC R O 12 a P && toC R O 12 b Q) || match accC R O a P, accC R O b Q with | some τ, some τ' => tyB τ τ' | _, _ => false) = true) :
    ∃ τ, ArT R O τ a P ∧ ArT R O τ b Q := by
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨natT, .inr ⟨.nat, toC_sound h.1⟩, .inr ⟨.nat, toC_sound h.2⟩⟩
  · split at h
    · rename_i τ τ' h1 h2; exact ⟨τ', .inl (tyB_eq h ▸ accC_sound h1), .inl (accC_sound h2)⟩
    · cases h

theorem cmD_sound {v : Ev} {cc : Id → Name → Option (List Typ × Typ)} {O : List VE} (h : cmD v cc O c P = true) : CmT v.R O (fun x g τs τ => cc x g = some (τs, τ)) c P := by
  unfold cmD at h; split at h
  · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact .lt (nuD_sound h.1) (nuD_sound h.2)
  · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact .le (nuD_sound h.1) (nuD_sound h.2)
  · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact .gt (nuD_sound h.1) (nuD_sound h.2)
  · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact .ge (nuD_sound h.1) (nuD_sound h.2)
  · obtain ⟨τ, h1, h2⟩ := eqC_sound h; exact .eq h1 h2
  · obtain ⟨τ, h1, h2⟩ := eqC_sound h; exact .ne h1 h2
  · cases h
theorem cmC_sound {v : Ev} {O : List VE} (h : cmC v O c P = true) : CmT v.R O (fun x g τs τ => calC v x g = some (τs, τ)) c P := cmD_sound h
theorem coC_sound {v : Ev} {O : List VE} (h : coC v O c P = true) : CoT v.R O (fun x g τs τ => calC v x g = some (τs, τ)) c P := by
  unfold coC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .cm (cmC_sound h)
  · split at h
    · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      exacts [.and (cmC_sound h.1) (cmC_sound h.2) (.inl rfl), .and (cmC_sound h.1) (cmC_sound h.2) (.inr rfl)]
    · cases h

/-- The definition: two parameters, two clauses with a condition and the same variables. -/
structure SgD where
  p₀ : Id
  p₁ : Id
  τ₀ : Typ
  τ₁ : Typ
  τ : Typ
  i : Id
  j : Id
  b₁ : Exp
  c₁ : Exp
  b₂ : Exp
  c₂ : Exp

def sgIL (S : Store) (x : Id) : Option SgD :=
  match lookupFun S x with
  | some ⟨[.exp p₀ τ₀, .exp p₁ τ₁], τ, [.mk [.exp i σ₀, .exp j σ₁] [.exp (.var i₁), .exp (.var j₁)] (.mk b₁ [.if_ c₁]), .mk [.exp i' σ₀', .exp j' σ₁'] [.exp (.var i₂), .exp (.var j₂)] (.mk b₂ [.if_ c₂])]⟩ =>
    if (i₁ == i && j₁ == j && i' == i && j' == j && i₂ == i && j₂ == j) && (tyB σ₀ τ₀ && tyB σ₁ τ₁ && tyB σ₀' τ₀ && tyB σ₁' τ₁) then some ⟨p₀, p₁, τ₀, τ₁, τ, i, j, b₁, c₁, b₂, c₂⟩ else none
  | _ => none

theorem sgIL_sound {S : Store} {x : Id} {d : SgD} (h : sgIL S x = some d) :
    lookupFun S x = some ⟨[.exp d.p₀ d.τ₀, .exp d.p₁ d.τ₁], d.τ, [cl2 d.τ₀ d.τ₁ d.i d.j d.b₁ d.c₁, cl2 d.τ₀ d.τ₁ d.i d.j d.b₂ d.c₂]⟩ := by
  unfold sgIL at h; split at h
  · rename_i h1
    split_ifs at h with h2
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ⟨⟨a, b⟩, c⟩, d⟩ := h2
    rw [tyB_eq a, tyB_eq b, tyB_eq c, tyB_eq d] at h1
    exact h1
  · cases h

/-- The parts of an equation. -/
def sgParts (g : Name) (q : Stmt) (k : NumTyp) : Option SgE :=
  match q.lhs, q.cond with
  | .app g' [.var X s, .var Y s'], [.eq P t] => if g' == g && X != Y && tEq t trueT && !q.attrs.any Check.isOwiseB then some ⟨X, Y, s, s', q.rhs, P, k⟩ else none
  | _, _ => none

def isInt : NumTyp → Bool | .int => true | _ => false
def sgE1 (v : Ev) (g : Name) (d : SgD) (b c : Exp) (q : Stmt) (k : NumTyp) : Bool :=
  match sgParts g q k with
  | some e => let O := e.O d.τ₀ d.τ₁ d.i d.j
    coC v O c e.Pc && nuC v O 12 (isInt k) b e.P && O.all (srtVB v) && (if isInt k then tyB d.τ intT else alNatB v.R 8 d.τ)
  | none => false
def sgEq (v : Ev) (g : Name) (d : SgD) (b c : Exp) (q : Stmt) : Bool := sgE1 v g d b c q .int || sgE1 v g d b c q .nat

/-- A type of numbers. -/
def numT (v : Ev) (τ : Typ) : Bool := tyB τ intT || alNatB v.R 8 τ
def cdB (i j : Id) (b c : Exp) : Bool := cal b && cal c && insB [i, j] b && insB [i, j] c && decide (szE szK b < szK) && decide (szE szK c < szK)

def sgTests (v : Ev) (inputs : List Typ) (g : Name) (d : SgD) : List (String × Bool) :=
  [("params", inB d.τ₀ && inB d.τ₁ && tyOkB v.S 8 d.τ₀ && tyOkB v.S 8 d.τ₁ && numT v d.τ₀ && numT v d.τ₁ && d.i != d.j),
   ("clauses", cdB d.i d.j d.b₁ d.c₁ && cdB d.i d.j d.b₂ d.c₂),
   ("conditions", dj d.c₁ d.c₂ && (hz d.c₁).all fun h => (hz d.c₂).any fun h' => hzB h h'),
   ("module", nuB v.M v.R && pairB v.M "_and_" && Check.encOkB v.M v.R (Check.cover v.R)),
   ("equations", v.M.eqs.any (sgEq v g d d.b₁ d.c₁) && v.M.eqs.any (sgEq v g d d.b₂ d.c₂)),
   ("no other", v.M.eqs.all fun q => decide (topOp q.lhs ≠ some g) || sgEq v g d d.b₁ d.c₁ q || sgEq v g d d.b₂ d.c₂ q),
   ("operator", freeOpB v.M g (fun _ => false) && Check.posOkB v.M g && !v.R.encName g && !(Check.rlHeads v.M).contains g)]
where
  hzB : Exp → Exp → Bool := exB
  inB (τ : Typ) : Bool := inputs.any (tyB · τ) || Check.typOkB (Check.cover v.R) τ
def sgC (v : Ev) (inputs : List Typ) (x : Id) (g : Name) : Option SgD := (sgIL v.S x).bind fun d => if (sgTests v inputs g d).all (·.2) then some d else none

theorem sgEq_sound {v : Ev} {g : Name} {d : SgD} {b c : Exp} {q : Stmt} (h : sgEq v g d b c q = true) :
    ∃ e, SgOk v.M v.R v.T (fun x g τs τ => calC v x g = some (τs, τ)) g d.τ₀ d.τ₁ d.τ d.i d.j b c q e := by
  have one : ∀ {k}, (k = .int ∨ k = .nat) → sgE1 v g d b c q k = true → ∃ e, SgOk v.M v.R v.T (fun x g τs τ => calC v x g = some (τs, τ)) g d.τ₀ d.τ₁ d.τ d.i d.j b c q e := by
    intro k hk h
    unfold sgE1 at h; split at h
    · rename_i e he
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      unfold sgParts at he; split at he
      · rename_i hl hc
        split_ifs at he with h5
        cases he
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h5
        obtain ⟨⟨⟨rfl, h5⟩, h6⟩, h7⟩ := h5
        refine ⟨_, h5, not_owise h7, hl, rfl, by rw [hc, (tEq_iff _ _).mp h6], coC_sound h1, ?_, ?_, fun w hw => srtVB_sound (h3 w hw)⟩
        · have := nuC_sound h2
          rcases hk with rfl | rfl <;> simpa [isInt] using this
        · intro z hz
          rcases hk with rfl | rfl
          · simp only [isInt, if_true] at h4; rw [tyB_eq h4]; exact .int z
          · simp only [isInt, Bool.false_eq_true, if_false] at h4
            have := alNat_enc h4 z.toNat
            have h8 : intLit z = natLit z.toNat := by
              obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hz rfl); rfl
            rw [h8]; exact this
      · cases he
    · cases h
  unfold sgEq at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  exacts [one (.inl rfl) h, one (.inr rfl) h]

/-- What the test says. -/
theorem sgTests_sound {v : Ev} {inputs : List Typ} {g : Name} {d : SgD} (h3 : (sgTests v inputs g d).all (·.2) = true) :
    (sgTests.inB v inputs d.τ₀ = true ∧ sgTests.inB v inputs d.τ₁ = true) ∧ Check.encOkB v.M v.R (Check.cover v.R) = true ∧ SgH v.S v.M v.R v.T (fun x g τs τ => calC v x g = some (τs, τ)) szK g d.τ₀ d.τ₁ d.τ d.i d.j d.b₁ d.c₁ d.b₂ d.c₂ := by
  simp only [sgTests, sgTests.hzB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_false_iff_not] at h3
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨⟨d1, d2⟩, d3⟩, ⟨e1, e2⟩, u, ⟨⟨o1, o2⟩, o3⟩, o4⟩ := h3
  have num : ∀ {τ}, numT v τ = true → ∀ w t, Enc v.R .own τ w t → ∃ n, w = .num n := fun h w t he => by
    unfold numT at h; rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [tyB_eq h] at he; cases he; exact ⟨_, rfl⟩
    · obtain ⟨n, rfl, -⟩ := alNatB_sound h _ _ he; exact ⟨_, rfl⟩
  have cl : ∀ {b c}, cdB d.i d.j b c = true → ClI d.i d.j szK b c := fun h => by
    simp only [cdB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  refine ⟨⟨a1, a2⟩, d3, d1, d2, tyOkB_sound a3, tyOkB_sound a4, num a5, num a6, a7, cl b1, cl b2, c1, fun h hm => ?_, ?_, ?_, fun q hq ht => ?_,
    freeOpB_sound o1 (fun _ _ _ _ => trivial) (fun _ _ h => by cases h), Check.posOkB_sound o2, o3, fun h => o4 (Check.rlHead_mem h)⟩
  · obtain ⟨h', h4, h5⟩ := List.any_eq_true.mp (List.all_eq_true.mp c2 h hm); rw [exB_eq h5]; exact h4
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp e1; exact ⟨q, hq, sgEq_sound h⟩
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp e2; exact ⟨q, hq, sgEq_sound h⟩
  · have := List.all_eq_true.mp u q hq
    simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.or_eq_true] at this
    rcases this with h | h
    · obtain ⟨e, h⟩ := sgEq_sound h; exact ⟨e, .inl h⟩
    · obtain ⟨e, h⟩ := sgEq_sound h; exact ⟨e, .inr h⟩

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_sg {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : SgD} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : sgC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) : DefSameD (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, hcal, -⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  obtain ⟨⟨a1, a2⟩, m, H⟩ := sgTests_sound h3
  have inp : ∀ {τ}, sgTests.inB (mkEv (FromIL.storeOf F) M R) (Check.cert (FromIL.storeOf F) M R).inputTypes τ = true →
      τ ∈ (Check.cert (FromIL.storeOf F) M R).inputTypes ∨ ∀ v, ValOf (FromIL.storeOf F) τ v → ∃ u, (Check.cert (FromIL.storeOf F) M R).enc τ v u := fun h => by
    simp only [sgTests.inB, Bool.or_eq_true] at h
    refine h.imp (fun h => ?_) fun h v hv => ?_
    · obtain ⟨τ', h4, h5⟩ := List.any_eq_true.mp h; rw [← tyB_eq h5]; exact h4
    · exact enc_total (Check.table_repOk (Check.table_spec hR).2.2.2 m) hv (Check.typOkB_sound _ h)
  exact sg_correct henv hcal (sgIL_sound h1) (inp a1) (inp a2) H

end RuleTr
