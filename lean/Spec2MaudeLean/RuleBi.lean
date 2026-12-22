import Spec2MaudeLean.RulePu

/-!
# Rules whose conditions compute a value (step 13 of `PLAN.md`)

* `succ_sound`, `succ_complete`: the pattern `l + 1` on the left-hand side
  (`L := sd(N, 1)` and `L + 1 = N`).
* `idx_sound`, `idx_complete`: the result `f(l*[i])` on the right-hand side
  (`RESULT := f(#rat(L*[I]))`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Conditions `X := t` -/

theorem sig_mem {σ : Maude.Subst} {X s : Name} : (X, s) ∈ σ.map Prod.fst ↔ ∃ t, σ.lookup X s = some t := by
  induction σ with
  | nil => simp [Maude.Subst.lookup]
  | cons p σ ih =>
    obtain ⟨⟨Y, r⟩, t⟩ := p
    simp only [List.map_cons, List.mem_cons, Prod.mk.injEq, Maude.Subst.lookup, ih]
    by_cases h : X = Y ∧ s = r <;> simp [h]

theorem lookup_append {σ θ : Maude.Subst} {X s : Name} : (σ ++ θ).lookup X s = (σ.lookup X s).or (θ.lookup X s) := by
  induction σ with
  | nil => simp [Maude.Subst.lookup]
  | cons p σ ih =>
    obtain ⟨⟨Y, r⟩, t⟩ := p
    simp only [List.cons_append, Maude.Subst.lookup]
    by_cases h : X = Y ∧ s = r <;> simp [h, ih]

theorem subst_app_old {σ θ : Maude.Subst} {X s : Name} (h : (X, s) ∈ σ.map Prod.fst) :
    Term.subst (σ ++ θ) (.var X s) = Term.subst σ (.var X s) := by
  obtain ⟨t, h⟩ := sig_mem.mp h; simp [Term.subst, lookup_append, h]

theorem subst_app_new {σ θ : Maude.Subst} {X s : Name} (h : (X, s) ∉ σ.map Prod.fst) :
    Term.subst (σ ++ θ) (.var X s) = Term.subst θ (.var X s) := by
  have : σ.lookup X s = none := by
    cases h' : σ.lookup X s with
    | none => rfl
    | some t => exact (h (sig_mem.mpr ⟨t, h'⟩)).elim
  simp [Term.subst, lookup_append, this]

theorem subst_var_id {σ : Maude.Subst} {X s : Name} (h : (X, s) ∉ σ.map Prod.fst) : Term.subst σ (.var X s) = .var X s := by
  simpa [Term.subst, Maude.Subst.lookup] using subst_app_new (θ := []) h

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {R : Rep} {F : Name → Prop}

theorem match_inv {σ σ' : Maude.Subst} {X s : Name} {t : Term} (hx : (X, s) ∉ σ.map Prod.fst) (h : CondE M E σ [.match_ (.var X s) t] σ') :
    ∃ v θ, E.red (t.subst σ) = some v ∧ σ' = σ ++ θ ∧ AxEq M (Term.subst σ' (.var X s)) v := by
  cases h with
  | match_ h1 h2 h3 =>
    rename_i v θ
    cases h3
    rw [subst_var_id hx] at h2
    exact ⟨v, θ, h1, rfl, by rw [subst_app_new hx]; exact h2.2⟩

theorem match_intro {σ : Maude.Subst} {X s : Name} {t v : Term} (hx : (X, s) ∉ σ.map Prod.fst) (h : E.red (t.subst σ) = some v)
    (hv : Fits M v s) : CondE M E σ [.match_ (.var X s) t] (σ ++ [((X, s), v)]) := by
  refine .match_ (θ := [((X, s), v)]) h ?_ .nil
  rw [subst_var_id hx]
  refine ⟨⟨?_, ?_⟩, by rw [subst_cons_eq]; exact .refl⟩
  · intro x r u hm; obtain h := List.mem_singleton.mp hm; cases h; exact hv
  · intro x; simp [Term.vars]

/-- The values of `y(..)` are the cases `m` with a number, represented by the number. -/
def NatTy (R : Rep) (y : Id) (m : Mixop) : Prop :=
  ∀ as v t, Enc R .own (.var y as) v t ↔ ∃ t₀ n, v = .inj t₀ m (.tup [.num (.nat n)]) (some trueqpr) ∧ t = natLit n

/-! ## The pattern `l + 1` -/

/-- The IL expression `l.m.0 + 1`. -/
def succE (l : Id) (m : Mixop) : Exp := .bin (.num .add) (.sel (.acc (.var l) (.proj .root m)) 0) (.num (.nat 1))

structure SuccS (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (R : Rep) (qv : List (Id × Typ)) (lt : Term) (O₁ O₂ : List Occ)
    (l : VE) (y : Id) (m : Mixop) (a : AE) : Prop where
  iv : (O₁.flatMap Occ.iv).Nodup
  new : l.y ∉ O₁.flatMap Occ.iv
  vs : ∀ q ∈ qv, q = (l.y, l.τ) ∨ ∃ v, .var v ∈ O₁ ∧ v.y = q.1 ∧ v.τ = q.2
  own : l.k = .own
  ty : l.τ = .var y []
  nat : NatTy R y m
  e : a.e = succE l.y m
  wrap : .wrap y m (.var a.X a.s) ∈ O₁
  aux : .aux a ∈ O₁
  bind : ∀ x, x ∈ O₁.flatMap Occ.mv ↔ x ∈ lt.vars
  newX : (l.X, l.s) ∉ lt.vars
  srt : l.s = "Nat"
  one : ∀ o ∈ O₁, match o with | .var v => v.k = .own | .aux b => b = a | .wrap .. => True | .sub v x₁ x₂ => .var v ∈ O₁ ∧ CoOk fr bi S R x₁ x₂ | _ => False
  two : ∀ o ∈ O₂, match o with | .var v => v = l ∨ .var v ∈ O₁ | .sub v x₁ x₂ => .var v ∈ O₁ ∧ CoOk fr bi S R x₁ x₂ | _ => False

/-- `l := sd(n, 1) /\ l + 1 = n`. -/
def succC (l : VE) (a : AE) : List Cond :=
  [.match_ (.var l.X l.s) (.app "sd" [.var a.X a.s, natLit 1]), .eq (.app "_+_" [.var l.X l.s, natLit 1]) (.var a.X a.s)]

variable {qv : List (Id × Typ)} {O₁ O₂ : List Occ} {lt P' : Term} {l : VE} {y : Id} {m : Mixop} {a : AE}

theorem mv_mem {O : List Occ} {v : VE} (h : .var v ∈ O) : (v.X, v.s) ∈ O.flatMap Occ.mv :=
  List.mem_flatMap.mpr ⟨_, h, List.mem_singleton.mpr rfl⟩

theorem mv_aux {O : List Occ} (h : .aux a ∈ O) : (a.X, a.s) ∈ O.flatMap Occ.mv :=
  List.mem_flatMap.mpr ⟨_, h, List.mem_singleton.mpr rfl⟩

theorem ev_succ {L : List Id} {η : Id → Exp} {t₀ : Typ} {k : ℕ} (hη : ∀ y ∈ L, IsVal (η y))
    (h : η l.y = .inj t₀ m (.tup [.num (.nat k)]) (some trueqpr)) : EV fr bi S L η (succE l.y m) (.num (.nat (k + 1))) :=
  .binNum (.proj0 hη h) (.num _) rfl

theorem succ_sound (hN : Na M E R F) (hS : SuccS fr bi S M R qv lt O₁ O₂ l y m a) :
    CondS S M E fr bi R qv [] lt P' P' O₁ O₂ (succC l a) := by
  intro σ σ' _ hb hM hj
  obtain ⟨n, t₀, hn, hred, hok⟩ := hM _ hS.wrap
  obtain ⟨η, hs, hnew⟩ := eta_ma (fun _ => .inj t₀ m (.tup [.num (.nat (n - 1))]) (some trueqpr)) hS.iv hM
  have hl := hnew _ hS.new
  have key : ∀ x, x ∈ σ.map Prod.fst ↔ x ∈ O₁.flatMap Occ.mv := fun x => (hb x).trans (hS.bind x).symm
  have hq : ∀ q ∈ qv, IsVal (η q.1) ∧ Holds fr bi (.okExp (storeenv S) (η q.1) q.2) := by
    intro q h
    rcases hS.vs q h with rfl | ⟨v, h1, h2, h3⟩
    · exact ⟨by rw [hl]; exact .inj _ _ _ (.tup _ (by intro v hv; obtain rfl := List.mem_singleton.mp hv; exact .num _)),
        by rw [hl, hS.ty]; exact hok _⟩
    · have := (hs.var v h1).1; rw [← h2, ← h3]; exact ⟨wt_val this, wt_okExp this⟩
  have hη : ∀ y ∈ qv.map (·.1), IsVal (η y) := by
    intro y hy; obtain ⟨q, h, rfl⟩ := List.mem_map.mp hy; exact (hq q h).1
  -- Maude's conditions
  have hnx : (l.X, l.s) ∉ σ.map Prod.fst := fun h => hS.newX ((hb _).mp h)
  cases hj with
  | cond_eq _ hc hj =>
    obtain ⟨v, θ, h1, rfl, h2⟩ := match_inv hnx hc
    have hold : ∀ {X s}, (X, s) ∈ O₁.flatMap Occ.mv → Term.subst (σ ++ θ) (.var X s) = Term.subst σ (.var X s) :=
      fun h => subst_app_old ((key _).mpr h)
    have h3 : EqStar M E (Term.subst σ (.app "sd" [.var a.X a.s, natLit 1])) (natLit (if n ≥ 1 then n - 1 else 1 - n)) := by
      simp only [Term.substs, subst_natLit, Term.subst.eq_3]
      exact (star2 (.ax hn) (.ax .refl)).trans' (star_bi (hN.hk.nat_sd n 1))
    obtain ⟨w, h4, h5⟩ := canonNat hN h3
    rw [h1] at h4; cases h4
    have h6 := h2.trans h5.symm
    cases hj with
    | cond_eq _ hc hj =>
      obtain rfl := cond_nil_inv hj
      have h7 : EqStar M E (Term.subst (σ ++ θ) (.app "_+_" [.var l.X l.s, natLit 1])) (natLit ((if n ≥ 1 then n - 1 else 1 - n) + 1)) := by
        simp only [Term.substs, subst_natLit, Term.subst.eq_3]
        exact (star2 (.ax h6) (.ax .refl)).trans' (star_bi (hN.hk.nat_add _ 1))
      have h8 : EqStar M E (Term.subst (σ ++ θ) (.var a.X a.s)) (natLit n) := by
        rw [hold (mv_aux hS.aux)]; exact .ax hn
      obtain ⟨rfl, h9⟩ := (hN.cond_iff h7 (hN.natC _) h8 (hN.natC _)).mp hc
      have h9 := hN.natI h9
      have hpos : n ≥ 1 := by by_contra h; rw [if_neg h] at h9; omega
      rw [if_pos hpos] at h6
      have hEV := ev_succ (fr := fr) (bi := bi) (S := S) hη hl
      rw [Nat.sub_add_cancel hpos] at hEV
      refine ⟨η, σ ++ θ, .ax .refl, hq, fun o ho => ?_, fun o ho => ?_, by simp⟩
      · have := hS.one o ho
        cases o with
        | var v => exact ⟨⟨(hs.var v ho).2, fun w h => h.2⟩, trivial⟩
        | aux b =>
          cases this
          refine ⟨⟨n, hn, fun w hw => ?_⟩, fun e' hi => ?_⟩
          · rw [hS.e] at hw; exact hEV.1 _ (fun _ _ h => h.2) _ hw
          · rw [hS.e] at hi; obtain ⟨r, h, -⟩ := hEV.2 _ hi; exact ⟨r, h⟩
        | wrap => obtain ⟨n, t₀, h1, h2, -⟩ := hM _ ho; exact ⟨trivial, n, t₀, h1, h2⟩
        | sub v => exact ⟨this.2, (hs.var v this.1).1⟩
        | len | comp => exact this.elim
      · have := hS.two o ho
        cases o with
        | var v =>
          refine ⟨⟨?_, fun w h => h.2⟩, trivial⟩
          rcases this with rfl | h
          · rw [hl]
            simp only [Held, hS.own]
            exact ⟨_, by rw [hS.ty]; exact (hS.nat _ _ _).mpr ⟨_, _, rfl, rfl⟩, h6⟩
          · rw [hold (mv_mem h)]; exact (hs.var v h).2
        | sub v => exact ⟨this.2, (hs.var v this.1).1⟩
        | aux | wrap | len | comp => exact this.elim

/-- `l + 1` in the IL rule: the value of `l`, if the result of the rule is well-typed. -/
theorem succ_complete (hN : Na M E R F) {T : SrtT} (hT : srtB M R T = true) (hS : SuccS fr bi S M R qv lt O₁ O₂ l y m a)
    (hl₂ : .var l ∈ O₂) (hmv : (O₁.flatMap Occ.mv).Nodup) (hso : ∀ v, .var v ∈ O₁ → SrtV M R T v)
    (has : isKind a.s = false ∧ a.s ≠ "Universal" ∧ SubsortStar M "Nat" a.s) :
    CondC S M E fr bi R (qv.map (·.1)) [] lt P' P' O₁ O₂ O₂ (succC l a) := by
  intro ρ hf hsv hI hI₂ _
  obtain ⟨η, h1, h2, h3⟩ := eta_il (O := .var l :: O₁) hf hsv (by
    simp only [List.flatMap_cons, Occ.iv, List.singleton_append, List.nodup_cons]; exact ⟨hS.new, hS.iv⟩) (by
    intro o ho; rcases List.mem_cons.mp ho with rfl | ho
    · exact hI₂ _ hl₂
    · exact hI o ho)
  obtain ⟨-, ⟨t, h4⟩, h5⟩ := h1 l List.mem_cons_self
  rw [hS.ty] at h4
  obtain ⟨t₀, n, hl, rfl⟩ := (hS.nat _ _ _).mp h4
  have hη : ∀ y ∈ qv.map (·.1), IsVal (η y) := fun y _ => h3 y
  have hEV := ev_succ (fr := fr) (bi := bi) (S := S) (L := qv.map (·.1)) hη hl
  obtain ⟨σ, h6, h7, h8, h9⟩ := st_ex (A := fun _ k => k = n + 1) (fr := fr) (bi := bi) (S := S) hN hT hmv
    (fun v hv => ⟨(h1 v (List.mem_cons_of_mem _ hv)).1, (h1 v (List.mem_cons_of_mem _ hv)).2.1⟩)
    (fun v m hv hk => by have := hS.one _ hv; rw [show v.k = .own from this] at hk; cases hk) hso
    (fun b hb => by have := hS.one _ hb; cases this; exact ⟨⟨_, rfl⟩, has⟩)
  obtain ⟨_, rfl, hn⟩ := h9 a hS.aux
  have hb : Binds σ lt := fun x => by rw [h7]; exact hS.bind x
  have hnx : (l.X, l.s) ∉ σ.map Prod.fst := fun h => hS.newX ((hb _).mp h)
  have h10 : EqStar M E (Term.subst σ (.app "sd" [.var a.X a.s, natLit 1])) (natLit n) := by
    simp only [Term.substs, subst_natLit, Term.subst.eq_3]
    refine (star2 (.ax hn) (.ax .refl)).trans' ?_
    simpa using star_bi (M := M) (hN.hk.nat_sd (n + 1) 1)
  obtain ⟨v, h11, h12⟩ := canonNat hN h10
  have hfit : Fits M v l.s := by rw [hS.srt]; exact .sort (hN.nk (by simp)) (by decide) (.ax h12.symm (hN.natS n))
  have hnew : Term.subst (σ ++ [((l.X, l.s), v)]) (.var l.X l.s) = v := by rw [subst_app_new hnx, subst_cons_eq]
  have hold : ∀ {X s}, (X, s) ∈ O₁.flatMap Occ.mv → Term.subst (σ ++ [((l.X, l.s), v)]) (.var X s) = Term.subst σ (.var X s) :=
    fun h => subst_app_old (by rw [h7]; exact h)
  refine ⟨η, σ, σ ++ [((l.X, l.s), v)], _, .ax .refl, h6, hb, .cond_eq rfl (match_intro hnx h11 hfit) (.cond_eq rfl ?_ .cond_nil), ?_, ?_⟩
  · refine (hN.cond_iff (a := natLit (n + 1)) (b := natLit (n + 1)) ?_ (hN.natC _) ?_ (hN.natC _)).mpr ⟨rfl, .refl⟩
    · simp only [Term.substs, subst_natLit, Term.subst.eq_3, hnew]
      exact (star2 (.ax h12.symm) (.ax .refl)).trans' (star_bi (hN.hk.nat_add n 1))
    · rw [hold (mv_aux hS.aux)]; exact .ax hn
  · intro o ho
    have := hS.one o ho
    cases o with
    | var v => exact ⟨(h8.var v ho).2, fun w h => h2 _ _ h⟩
    | aux b => cases this; exact ⟨_, hn, fun w hw => by rw [hS.e] at hw; exact hEV.1 _ h2 _ hw⟩
    | wrap => trivial
    | sub v => exact this.2
    | len | comp => exact this.elim
  · intro o ho
    have := hS.two o ho
    cases o with
    | var v =>
      refine ⟨?_, fun w h => h2 _ _ h⟩
      rcases this with rfl | h
      · rw [hl, hnew]
        simp only [Held, hS.own]
        exact ⟨_, by rw [hS.ty]; exact (hS.nat _ _ _).mpr ⟨_, _, rfl, rfl⟩, h12.symm⟩
      · rw [hold (mv_mem h)]; exact (h8.var v h).2
    | sub v => exact this.2
    | aux | wrap | len | comp => exact this.elim

/-! ## The result `f(l*[i])` -/

def itE (z : Id) (t : Typ) (y : Id) : Exp := .iter (.var z) .star [.mk z t (.var y)]
def rawE (i : Id) (m : Mixop) : Exp := .sel (.acc (.var i) (.proj .root m)) 0
def idxE (z : Id) (t : Typ) (l i : Id) (m : Mixop) : Exp := .acc (itE z t l) (.idx .root (rawE i m))
def ltE (z : Id) (t : Typ) (l i : Id) (m : Mixop) : Exp := .cmp (.num .lt) (rawE i m) (.len (itE z t l))

/-- `i < size(l*) = true /\ X := f(#rat(l*[i]))`. -/
def idxC (l i : VE) (X s f : Name) : List Cond :=
  [.eq (.app "_<_" [.var i.X i.s, .app "size" [.var l.X l.s]]) trueT,
   .match_ (.var X s) (.app f [.app "#rat" [.app "_[_]" [.var l.X l.s, .var i.X i.s]]])]

structure IdxS (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (E : Engine) (R : Rep) (qv : List (Id × Typ)) (lt : Term) (O₁ : List Occ)
    (l i : VE) (m : Mixop) (t : Typ) (z z' : Id) (X s f : Name) : Prop where
  occ : OccS fr bi S R qv O₁ []
  len : ∀ y n, .len y n ∉ O₁
  wr : ∀ y m P, .wrap y m P ∉ O₁
  hl : .var l ∈ O₁
  hi : .var i ∈ O₁
  lk : l.k = .own
  ik : i.k = .raw m
  lt' : l.τ = .iter t .star
  hz : z ∉ qv.map (·.1)
  hz' : z' ∉ qv.map (·.1)
  cls : R.clsOf t = .native
  nat : ∀ v u, Enc R .own t v u → ∃ k, u = natLit k
  can : ∀ v u, Enc R .own t v u → Canonical M E (.app f [u])
  bind : ∀ x, x ∈ O₁.flatMap Occ.mv ↔ x ∈ lt.vars
  newX : (X, s) ∉ lt.vars

variable {T : SrtT} {i : VE} {t t₁ t₂ : Typ} {z z' : Id} {X s f K sK : Name}

/-- The conditions, for corresponding values. -/
theorem idx_core (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) (hT : srtB M R T = true)
    (hS : IdxS fr bi S M E R qv lt O₁ l i m t z z' X s f) {η : Id → Exp} {σ : Maude.Subst} (hs : St fr bi S M R O₁ η σ)
    (hη : ∀ y ∈ qv.map (·.1), IsVal (η y)) :
    ∃ n us, us.length = us.length ∧ EV fr bi S (qv.map (·.1)) η (ltE z t₁ l.y i.y m) (.bool (decide (n < us.length))) ∧
      EqStar M E (Term.subst σ (.app "_<_" [.var i.X i.s, .app "size" [.var l.X l.s]])) (boolC (decide (n < List.length us))) ∧
      ∀ h : n < us.length, ∃ k, Enc R .own t us[n] (natLit k) ∧ EV fr bi S (qv.map (·.1)) η (idxE z' t₂ l.y i.y m) (strip us[n]) ∧
        ∃ v, E.red (Term.subst σ (.app f [.app "#rat" [.app "_[_]" [.var l.X l.s, .var i.X i.s]]])) = some v ∧ AxEq M (.app f [natLit k]) v := by
  obtain ⟨n, t₀, h1, -, h2⟩ := held_raw hS.ik (hs.var i hS.hi).2
  obtain ⟨u, h3, h4⟩ := held_own hS.lk (hs.var l hS.hl).2
  rw [hS.lt'] at h3
  obtain ⟨us, ts, h5, rfl, h6, h7⟩ := enc_list_inv h3
  have hsort : ∀ u ∈ ts, HasSort M u ST := by
    intro u hu; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; exact (enc_sort hT (h7 j (by omega) hj)).2
  have hz2 := hN.size (by rw [← seqT_seqOf]; exact h4) hsort
  have hiv : IsVal (.list us) := by rw [← h5]; exact wt_val (hs.var l hS.hl).1
  have hraw : EV fr bi S (qv.map (·.1)) η (rawE i.y m) (.num (.nat n)) := .proj0 hη h1
  have hit : ∀ {z t}, z ∉ qv.map (·.1) → EV fr bi S (qv.map (·.1)) η (itE z t l.y) (.list (us.map strip)) := by
    intro z t hz; have := EV.it (Bi := bi) (S := S) (t := t) hF hη h5 hiv hz; simpa [strip, stripL_eq, itE] using this
  refine ⟨n, us, rfl, ?_, ?_, fun h => ?_⟩
  · have := EV.cmpNum hraw (EV.len (hit (t := t₁) hS.hz)) (op := .lt) (c := decide (n < us.length)) (by simp [numcmp])
    exact this
  · simp only [Term.substs, Term.subst.eq_3]
    rw [← h6] at hz2
    refine (star2 (.ax h2) hz2).trans' ?_
    have := star_bi (M := M) (hN.hk.nat_lt n us.length)
    simpa [boolC] using this
  · have h8 := h7 n h (by omega)
    have h9 : ∃ k, Enc R .own t us[n] (natLit k) ∧ ts[n] = .app "#_" [natLit k] := by
      generalize ts[n] = w at h8
      cases h8 with
      | elemSeq hc | elemOther hc => rw [hS.cls] at hc; cases hc
      | elemNat _ h => obtain ⟨k, rfl⟩ := hS.nat _ _ h; exact ⟨k, h, rfl⟩
    obtain ⟨k, h10, h11⟩ := h9
    refine ⟨k, h10, .idx (hit hS.hz') hraw (by simp [h]), ?_⟩
    refine hN.hE.red_complete ?_ (hS.can _ _ h10)
    simp only [Term.substs, Term.subst.eq_3]
    refine star1 ((star1 ?_).trans' (hN.rat k))
    refine (star2 (.ax (seqT_seqOf (R := R) (l := ts) ▸ h4)) (.ax h2)).trans' ?_
    rw [← h11]; exact hN.idx ts n (by omega) hsort

theorem idx_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) (hT : srtB M R T = true)
    (hS : IdxS fr bi S M E R qv lt O₁ l i m t z z' X s f) :
    CondS S M E fr bi R qv [ltE z t₁ l.y i.y m] lt (.var X s) (.app f [.var K sK]) O₁ [.comp t (idxE z' t₂ l.y i.y m) K sK] (idxC l i X s f) := by
  intro σ σ' _ hb hM hj
  obtain ⟨η, hs, -⟩ := eta_ma (fun _ => .bool true) hS.occ.iv hM
  have hq : ∀ q ∈ qv, WT fr bi S q.2 (η q.1) := by
    intro q h; obtain ⟨v, h1, h2, h3⟩ := hS.occ.qv q h; rw [← h2, ← h3]; exact (hs.var v h1).1
  have hη : ∀ y ∈ qv.map (·.1), IsVal (η y) := by
    intro y hy; obtain ⟨q, h, rfl⟩ := List.mem_map.mp hy; exact wt_val (hq q h)
  obtain ⟨n, us, -, h1, h2, h3⟩ := idx_core (t₁ := t₁) (t₂ := t₂) hF hN hT hS hs hη
  have hnx : (X, s) ∉ σ.map Prod.fst := fun h => hS.newX ((hb _).mp h)
  cases hj with
  | cond_eq _ hc hj =>
    obtain ⟨rfl, h4⟩ := (hN.cond_iff h2 (hN.boolCan _) (r := trueT) (b := boolC true) (.ax .refl) (hN.boolCan true)).mp hc
    have h4 : n < us.length := by simpa using hN.boolI.mp h4
    obtain ⟨k, h5, h6, v, h7, h8⟩ := h3 h4
    cases hj with
    | cond_eq _ hc hj =>
      obtain rfl := cond_nil_inv hj
      obtain ⟨w, θ, h9, rfl, h10⟩ := match_inv hnx hc
      rw [h7] at h9; cases h9
      refine ⟨η, [((K, sK), natLit k)], .ax ?_, fun q h => ⟨wt_val (hq q h), wt_okExp (hq q h)⟩, fun o ho => ?_, fun o ho => ?_, ?_⟩
      · simp only [Term.substs, Term.subst.eq_3, subst_cons_eq]
        exact h10.trans h8.symm
      · have h11 := hS.occ.one o ho
        cases o with
        | var v => exact ⟨⟨(hs.var v ho).2, fun w h => h.2⟩, trivial⟩
        | aux | comp => exact h11.elim
        | wrap y m P => exact (hS.wr _ _ _ ho).elim
        | len y n => exact (hS.len _ _ ho).elim
        | sub v x₁ x₂ => obtain ⟨h1, h2⟩ := hS.occ.sub v x₁ x₂ (.inl ho); exact ⟨h2, (hs.var v h1).1⟩
      · obtain rfl := List.mem_singleton.mp ho
        refine ⟨⟨us[n], natLit k, h5, by rw [subst_cons_eq]; exact .refl, fun w hw => h6.1 _ (fun _ _ h => h.2) _ hw⟩, fun e' hi => ?_⟩
        obtain ⟨r, h, -⟩ := h6.2 _ hi; exact ⟨r, h⟩
      · intro c hc c' hi
        obtain rfl := List.mem_singleton.mp hc
        obtain ⟨r, ⟨-, h1⟩, h2⟩ := h1.2 c' hi
        rw [strip_bool_inv h2, decide_eq_true h4] at h1; exact h1

theorem idx_complete (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hR : RepWF R) (hN : Na M E R F) (hT : srtB M R T = true)
    (hS : IdxS fr bi S M E R qv lt O₁ l i m t z z' X s f)
    (hmv : (O₁.flatMap Occ.mv).Nodup) (hraw : ∀ v, .var v ∈ O₁ → RawP R [ltE z t₁ l.y i.y m] v) (hso : ∀ v, .var v ∈ O₁ → SrtV M R T v)
    (hrs : isKind s = false ∧ s ≠ "Universal") (hrt : ∀ v u, Enc R .own t v u → HasSort M (.app f [u]) s) :
    CondC S M E fr bi R (qv.map (·.1)) [ltE z t₁ l.y i.y m] lt (.var X s) (.app f [.var K sK]) O₁ [.comp t (idxE z' t₂ l.y i.y m) K sK] []
      (idxC l i X s f) := by
  intro ρ hf hsv hI _ hcs
  obtain ⟨η, h1, h2, h3⟩ := eta_il hf hsv hS.occ.iv hI
  obtain ⟨σ, h4, h5, hs, -⟩ := st_ex (A := fun _ _ => False) (fr := fr) (bi := bi) (S := S) hN hT hmv (fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1⟩) (by
    intro v m hv hk
    obtain ⟨x, as, cs', e1, e2, e3, op, e₂, e4⟩ := hraw v hv m hk
    obtain ⟨-, ⟨t, e5⟩, e6⟩ := h1 v hv
    rw [e1] at e5 ⊢
    exact raw_val hR hf (hcs _ e4) e6 e5 e2 e3) hso (fun a ha => (hS.occ.one _ ha).elim)
  have hη : ∀ y ∈ qv.map (·.1), IsVal (η y) := fun y _ => h3 y
  obtain ⟨n, us, -, h6, h7, h8⟩ := idx_core (t₁ := t₁) (t₂ := t₂) hF hN hT hS hs hη
  have h9 := h6.1 ρ h2 _ (hcs _ (List.mem_singleton.mpr rfl))
  have h9 : n < us.length := by simpa using h9.symm
  obtain ⟨k, h10, h11, v, h12, h13⟩ := h8 h9
  have hb : Binds σ lt := fun x => by rw [h5]; exact hS.bind x
  have hnx : (X, s) ∉ σ.map Prod.fst := fun h => hS.newX ((hb _).mp h)
  refine ⟨η, σ, σ ++ [((X, s), v)], [((K, sK), natLit k)], .ax ?_, h4, hb,
    .cond_eq rfl ((hN.cond_iff h7 (hN.boolCan _) (r := trueT) (b := boolC true) (.ax .refl) (hN.boolCan true)).mpr ⟨rfl, hN.boolI.mpr (by simpa using h9)⟩)
      (.cond_eq rfl (match_intro hnx h12 (.sort hrs.1 hrs.2 (.ax h13.symm (hrt _ _ h10)))) .cond_nil), ?_, ?_⟩
  · simp only [Term.substs, Term.subst.eq_3, subst_cons_eq]
    rw [subst_app_new hnx, subst_cons_eq]; exact h13.symm
  · intro o ho
    have h7 := hS.occ.one o ho
    cases o with
    | var v => exact ⟨(hs.var v ho).2, fun w h => h2 _ _ h⟩
    | aux | comp => exact h7.elim
    | sub v x₁ x₂ => exact (hS.occ.sub v x₁ x₂ (.inl ho)).2
    | _ => trivial
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    exact ⟨us[n], natLit k, h10, by rw [subst_cons_eq]; exact .refl, fun w hw => h11.1 _ h2 _ hw⟩

end

end RuleTr
