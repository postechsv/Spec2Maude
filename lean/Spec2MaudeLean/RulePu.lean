import Spec2MaudeLean.RuleCd

/-!
# Rules whose conditions bind no variables (step 13 of `PLAN.md`)
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- What a condition says about the values of the IL variables. -/
inductive CK where
  /-- `|y| = n` (the IL iteration `^n` over `y`) -/
  | sz (y n : Id)
  /-- holds for all values of the type -/
  | one
  /-- an IL premise -/
  | prem (e : Exp)

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {R : Rep} {F : Name → Prop}

def CK.PS (fr : Id → Prop) (bi : Builtins) (S : Store) (L : List Id) (η : Id → Exp) : CK → Prop
  | .sz y n => ∃ vs, η y = .list vs ∧ η n = .num (.nat vs.length)
  | .one => True
  | .prem e => EV fr bi S L η e (.bool true)

def CK.PC (fr : Id → Prop) (bi : Builtins) (S : Store) (L : List Id) (η : Id → Exp) : CK → Prop
  | .sz y n => ∃ vs, η y = .list vs ∧ η n = .num (.nat vs.length)
  | .one => True
  | .prem e => ∀ b, EV fr bi S L η e (.bool b) → b = true

/-- The values of type `τ` have the Maude type `ty` (they satisfy the typing condition). -/
def TcOk (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (E : Engine) (R : Rep) (τ : Typ) (ty : Name) : Prop :=
  ∀ u t, WT fr bi S τ u → Enc R .own τ u t → EqStar M E (.app "typecheck" [t, .const ty "SpectecType"]) trueT

/-- The condition `c` means `k`; `tcs`: the types for which `typecheck` has to be evaluated. -/
structure CdOk (fr : Id → Prop) (bi : Builtins) (S : Store) (M : Module) (E : Engine) (R : Rep) (O : List Occ) (L : List Id)
    (tcs : List (Typ × Name)) (c : Cond) (k : CK) : Prop where
  rw : c.isRw = false
  s : ∀ η σ σ', St fr bi S M R O η σ → (∀ y ∈ L, IsVal (η y)) → CondE M E σ [c] σ' → σ' = σ ∧ k.PS fr bi S L η
  c : (∀ p ∈ tcs, TcOk fr bi S M E R p.1 p.2) → ∀ η σ, St fr bi S M R O η σ → (∀ y ∈ L, IsVal (η y)) → k.PC fr bi S L η →
    CondE M E σ [c] σ

variable {T : SrtT} {O : List Occ} {L : List Id} {tcs : List (Typ × Name)}

theorem subst_true (σ : Maude.Subst) : trueT.subst σ = trueT := rfl

theorem CdOk.prem (hN : Na M E R F) {p : Term} {e : Exp} (h : BT fr bi S M E R O L p e) :
    CdOk fr bi S M E R O L tcs (.eq p trueT) (.prem e) := by
  have key : ∀ {η σ} b, EqStar M E (p.subst σ) (boolC b) → EV fr bi S L η e (.bool b) → ∀ σ', CondE M E σ [.eq p trueT] σ' ↔ σ' = σ ∧ b = true := by
    intro η σ b h1 _ σ'
    rw [hN.cond_iff h1 (hN.boolCan b) (r := trueT) (b := trueT) (.ax .refl) (hN.boolCan true), hN.boolI]
  refine ⟨rfl, fun η σ σ' hs hη hc => ?_, fun _ η σ hs hη hk => ?_⟩
  · obtain ⟨b, h1, h2⟩ := h η σ hs hη
    obtain ⟨rfl, rfl⟩ := (key b h1 h2 σ').mp hc
    exact ⟨rfl, h2⟩
  · obtain ⟨b, h1, h2⟩ := h η σ hs hη
    exact (key b h1 h2 σ).mpr ⟨rfl, hk b h2⟩

theorem CdOk.sz (hN : Na M E R F) (hT : srtB M R T = true) {v w : VE} {t : Typ} (hv : .var v ∈ O) (hk : v.k = .own) (ht : v.τ = .iter t .star)
    (hw : .var w ∈ O) (hk' : w.k = .own) (hn : AlNat R w.τ) :
    CdOk fr bi S M E R O L tcs (.eq (.app "size" [.var v.X v.s]) (.var w.X w.s)) (.sz v.y w.y) := by
  have key : ∀ {η σ}, St fr bi S M R O η σ → ∃ us n, η v.y = .list us ∧ η w.y = .num (.nat n) ∧
      ∀ σ', CondE M E σ [.eq (.app "size" [.var v.X v.s]) (.var w.X w.s)] σ' ↔ σ' = σ ∧ us.length = n := by
    intro η σ hs
    obtain ⟨us, h1, h2⟩ := size_star hT O hN hs hv hk ht
    obtain ⟨u, h3, h4⟩ := held_own hk' (hs.var w hw).2
    obtain ⟨n, h5, rfl⟩ := hn _ _ h3
    refine ⟨us, n, h1, h5, fun σ' => ?_⟩
    rw [hN.cond_iff (l := .app "size" [.var v.X v.s]) (show EqStar M E (.app "size" [Term.subst σ (.var v.X v.s)]) _ from h2) (hN.natC _) (.ax h4) (hN.natC _)]
    exact and_congr_right fun _ => ⟨hN.natI, fun h => by rw [h]; exact .refl⟩
  refine ⟨rfl, fun η σ σ' hs hη hc => ?_, fun _ η σ hs hη hk => ?_⟩
  · obtain ⟨us, n, h1, h2, h3⟩ := key hs
    obtain ⟨rfl, h4⟩ := (h3 σ').mp hc
    exact ⟨rfl, us, h1, by rw [h2, h4]⟩
  · obtain ⟨us, n, h1, h2, h3⟩ := key hs
    obtain ⟨vs, h4, h5⟩ := hk
    rw [h1] at h4; cases h4
    rw [h2] at h5; cases h5
    exact (h3 σ).mpr ⟨rfl, rfl⟩

theorem CdOk.one_of {l : Term} (h : (∀ p ∈ tcs, TcOk fr bi S M E R p.1 p.2) → ∀ η σ, St fr bi S M R O η σ → EqStar M E (l.subst σ) trueT)
    (hN : Na M E R F) : CdOk fr bi S M E R O L tcs (.eq l trueT) .one := by
  refine ⟨rfl, fun η σ σ' hs hη hc => ?_, fun ht η σ hs hη hk => ?_⟩
  · cases hc with | eq _ _ _ h => cases h; exact ⟨rfl, trivial⟩
  · exact (hN.cond_iff (h ht η σ hs) (hN.boolCan true) (r := trueT) (b := boolC true) (.ax .refl) (hN.boolCan true)).mpr ⟨rfl, .refl⟩

theorem CdOk.tc (hN : Na M E R F) {v : VE} {ty : Name} (hv : .var v ∈ O) (hk : v.k = .own) (ht : (v.τ, ty) ∈ tcs) :
    CdOk fr bi S M E R O L tcs (.eq (.app "typecheck" [.var v.X v.s, .const ty "SpectecType"]) trueT) .one := by
  refine .one_of (fun h η σ hs => ?_) hN
  obtain ⟨h1, h2⟩ := hs.var v hv
  obtain ⟨u, h3, h4⟩ := held_own hk h2
  exact .axL (.cong (xs := []) (ys := [_]) h4) (h _ ht _ _ h1 h3)

theorem CdOk.opt (hN : Na M E R F) (hT : srtB M R T = true) {v : VE} {t : Typ} (hv : .var v ∈ O) (hk : v.k = .own) (ht : v.τ = .iter t .quest) :
    CdOk fr bi S M E R O L tcs (.eq (.app "_<=_" [.app "size" [.var v.X v.s], natLit 1]) trueT) .one := by
  refine .one_of (fun h η σ hs => ?_) hN
  obtain ⟨h1, h2⟩ := hs.var v hv
  obtain ⟨u, h3, h4⟩ := held_own hk h2
  rw [ht] at h3
  have key : ∃ n, n ≤ 1 ∧ EqStar M E (.app "size" [Term.subst σ (.var v.X v.s)]) (natLit n) := by
    generalize η v.y = a at h3
    cases h3 with
    | none => exact ⟨0, by omega, hN.size (ts := []) h4 (by simp)⟩
    | @some _ v' u' h =>
      have hq : HasSort M (.app "_?" [u']) ST := by
        have := hT
        simp only [srtB, srtTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at this
        exact unB_sound this.2.2.2.2.1 (enc_sort hT h).2
      exact ⟨1, le_rfl, hN.size (ts := [.app "_?" [u']]) h4 (by simpa using hq)⟩
  obtain ⟨n, h5, h6⟩ := key
  simp only [Term.subst, Term.substs, subst_natLit] at h6 ⊢
  refine (star2 h6 (.ax .refl)).trans' ?_
  have := star_bi (M := M) (hN.hk.nat_le n 1)
  simpa [h5] using this

/-! ## Terms for the variables of the pattern -/

/-- The IL variable `y`, of the numeric case `m`, in a premise. -/
theorem raw_val (hR : RepWF R) {ρ : Id → Exp → Prop} {op : Cmpop} {e₂ a : Exp} {b : Bool} {x : Id} {as : List Arg} {cs : List Case} {t : Term}
    (hf : ∀ y w w', ρ y w → ρ y w' → w = w') (hD : Den fr bi S L ρ (.cmp op (.sel (.acc (.var y) (.proj .root m)) 0) e₂) (.bool b)) (ha : ρ y (strip a))
    (he : Enc R .own (.var x as) a t) (hx : R.shape x = some (.variant cs)) (hc : .natw m ∈ cs) :
    ∃ n t₀, a = .inj t₀ m (.tup [.num (.nat n)]) (some trueqpr) ∧ Enc R .own (.var x as) a (.app "#_" [natLit n]) := by
  have h1 : ∃ w, Den fr bi S L ρ (.sel (.acc (.var y) (.proj .root m)) 0) w := by
    cases hD with
    | other h => simp [known] at h
    | eq h | ne h | cmpNum h => exact ⟨_, h⟩
  obtain ⟨w, h1⟩ := h1
  have h2 : ∃ w, ρ y (.inj dT m w none) := by
    cases h1 with
    | other h => simp [known] at h
    | sel h => cases h with
      | other h => simp [known] at h
      | proj h => cases h with
        | other h => simp [known] at h
        | root h => exact ⟨_, den_var h⟩
  obtain ⟨w', h2⟩ := h2
  have h3 := hf _ _ _ ha h2
  have hu : ∀ c ∈ cs, c.m = m → c = .natw m := fun c h h' => hR.caseUniq x cs hx c h _ hc h'
  cases he with
  | syn hx' | str _ hx' => rw [hx] at hx'; cases hx'
  | transp _ hx' hc' | whole _ hx' hc' | ctor _ hx' hc' =>
    rw [hx] at hx'; cases hx'
    simp only [strip, Exp.inj.injEq] at h3
    have := hu _ hc' h3.2.1; cases this
  | natw t₀ n hx' hc' =>
    rw [hx] at hx'; cases hx'
    simp only [strip, Exp.inj.injEq] at h3
    obtain rfl := h3.2.1
    exact ⟨n, t₀, rfl, .natw t₀ n hx hc'⟩

/-- The sort of the variable `v` contains the terms of its type. -/
def SrtV (M : Module) (R : Rep) (T : SrtT) (v : VE) : Prop :=
  isKind v.s = false ∧ v.s ≠ "Universal" ∧ SubsortStar M (match v.k with | .own => T.own R v.τ | .raw _ => "Nat") v.s

/-- The values `η` give a match. -/
theorem st_ex (hN : Na M E R F) (hT : srtB M R T = true) {O : List Occ} {η : Id → Exp} {A : AE → ℕ → Prop} (hn : (O.flatMap Occ.mv).Nodup)
    (hv : ∀ v, .var v ∈ O → WT fr bi S v.τ (η v.y) ∧ ∃ t, Enc R .own v.τ (η v.y) t)
    (hr : ∀ v m, .var v ∈ O → v.k = .raw m → ∃ n t₀, η v.y = .inj t₀ m (.tup [.num (.nat n)]) (some trueqpr) ∧
      Enc R .own v.τ (η v.y) (.app "#_" [natLit n]))
    (hs : ∀ v, .var v ∈ O → SrtV M R T v)
    (ha : ∀ a, .aux a ∈ O → (∃ k, A a k) ∧ isKind a.s = false ∧ a.s ≠ "Universal" ∧ SubsortStar M "Nat" a.s) :
    ∃ σ, SubstOk M σ ∧ σ.map Prod.fst = O.flatMap Occ.mv ∧ St fr bi S M R O η σ ∧
      ∀ a, .aux a ∈ O → ∃ k, A a k ∧ AxEq M (Term.subst σ (.var a.X a.s)) (natLit k) := by
  let G : Occ → Term → Prop := fun
    | .var v, t => Held M R v (η v.y) t
    | .aux a, t => ∃ k, A a k ∧ AxEq M t (natLit k)
    | _, _ => True
  obtain ⟨σ, h1, h2, h3⟩ := sigma_ex (M := M) (G := G) hn (by
    intro o ho p hp
    cases o with
    | var v =>
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨h1, h2, h3⟩ := hs v ho
      cases hk : v.k with
      | own =>
        rw [hk] at h3
        obtain ⟨t, h4⟩ := (hv v ho).2
        exact ⟨t, by simpa [G, Held, hk] using ⟨t, h4, .refl⟩, .sort h1 h2 (.up (enc_sort hT h4).1 h3)⟩
      | raw m =>
        rw [hk] at h3
        obtain ⟨n, t₀, h4, h5⟩ := hr v m ho hk
        exact ⟨natLit n, by simpa only [G, Held, hk] using ⟨n, t₀, h4, h5, .refl⟩, .sort h1 h2 (.up (hN.natS n) h3)⟩
    | aux a =>
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨⟨k, h0⟩, h1, h2, h3⟩ := ha a ho
      exact ⟨natLit k, ⟨k, h0, .refl⟩, .sort h1 h2 (.up (hN.natS k) h3)⟩
    | _ => cases hp)
  exact ⟨σ, h1, h2, ⟨fun v h => ⟨(hv v h).1, h3 _ h _ (List.mem_singleton.mpr rfl)⟩⟩, fun a h => h3 _ h _ (List.mem_singleton.mpr rfl)⟩

/-! ## Lists of conditions -/

theorem conds_s {cds : List Cond} {ks : List CK} (h : List.Forall₂ (CdOk fr bi S M E R O L tcs) cds ks) {η : Id → Exp} {σ σ' : Maude.Subst}
    (hs : St fr bi S M R O η σ) (hη : ∀ y ∈ L, IsVal (η y)) (hj : RJ M E (.cond σ cds σ')) : σ' = σ ∧ ∀ k ∈ ks, k.PS fr bi S L η := by
  induction h with
  | nil => exact ⟨cond_nil_inv hj, by simp⟩
  | cons h _ ih =>
    cases hj with
    | cond_eq _ hc hj =>
      obtain ⟨rfl, h1⟩ := h.s η σ _ hs hη hc
      obtain ⟨rfl, h2⟩ := ih hj
      exact ⟨rfl, by simpa using ⟨h1, h2⟩⟩
    | cond_rw => cases h.rw

theorem conds_c {cds : List Cond} {ks : List CK} (h : List.Forall₂ (CdOk fr bi S M E R O L tcs) cds ks) {η : Id → Exp} {σ : Maude.Subst}
    (ht : ∀ p ∈ tcs, TcOk fr bi S M E R p.1 p.2) (hs : St fr bi S M R O η σ) (hη : ∀ y ∈ L, IsVal (η y)) (hk : ∀ k ∈ ks, k.PC fr bi S L η) :
    RJ M E (.cond σ cds σ) := by
  induction h with
  | nil => exact .cond_nil
  | cons h _ ih => exact .cond_eq h.rw (h.c ht η σ hs hη (hk _ (by simp))) (ih fun k h => hk k (by simp [h]))

end

/-! ## Rules -/

/-- The static conditions on the occurrences. -/
structure OccS (fr : Id → Prop) (bi : Builtins) (S : Store) (R : Rep) (qv : List (Id × Typ)) (O₁ O₂ : List Occ) : Prop where
  iv : (O₁.flatMap Occ.iv).Nodup
  qv : ∀ q ∈ qv, ∃ v, .var v ∈ O₁ ∧ v.y = q.1 ∧ v.τ = q.2
  sub : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ O₁ ∨ .sub v x₁ x₂ ∈ O₂ → .var v ∈ O₁ ∧ CoOk fr bi S R x₁ x₂
  one : ∀ o ∈ O₁, match o with | .aux _ | .comp .. => False | _ => True
  two : ∀ o ∈ O₂, match o with | .var v => .var v ∈ O₁ | .aux _ | .comp .. | .wrap .. => False | _ => True

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {R : Rep} {F : Name → Prop}
  {T : SrtT} {tcs : List (Typ × Name)} {qv : List (Id × Typ)} {cs : List Exp} {O₁ O₂ : List Occ} {ks : List CK} {lt P' : Term} {cond : List Cond}

theorem pure_sound (hO : OccS fr bi S R qv O₁ O₂) (hcd : List.Forall₂ (CdOk fr bi S M E R O₁ (qv.map (·.1)) tcs) cond ks)
    (hlen : ∀ y n, .len y n ∈ O₁ ∨ .len y n ∈ O₂ → .sz y n ∈ ks) (hprem : ∀ e ∈ cs, .prem e ∈ ks) :
    CondS S M E fr bi R qv cs lt P' P' O₁ O₂ cond := by
  intro σ σ' _ _ hM hj
  obtain ⟨η, hs, -⟩ := eta_ma (fun _ => .bool true) hO.iv hM
  have hq : ∀ q ∈ qv, WT fr bi S q.2 (η q.1) := by
    intro q h; obtain ⟨v, h1, h2, h3⟩ := hO.qv q h; rw [← h2, ← h3]; exact (hs.var v h1).1
  have hη : ∀ y ∈ qv.map (·.1), IsVal (η y) := by
    intro y hy; obtain ⟨q, h, rfl⟩ := List.mem_map.mp hy; exact wt_val (hq q h)
  obtain ⟨rfl, hk⟩ := conds_s hcd hs hη hj
  have hcase : ∀ o, (o ∈ O₁ ∨ o ∈ O₂ ∧ match o with | .wrap .. => False | _ => True) →
      (match o with | .var v => .var v ∈ O₁ | .aux _ | .comp .. => False | _ => True) →
      OccA fr bi S M R (qv.map (·.1)) (VS (qv.map (·.1)) η) η σ' o ∧ OccP fr bi S M (qv.map (·.1)) η σ' o := by
    intro o ho hm
    cases o with
    | var v => exact ⟨⟨(hs.var v hm).2, fun w h => h.2⟩, trivial⟩
    | aux | comp => exact hm.elim
    | wrap y m P =>
      rcases ho with ho | ⟨-, h⟩
      · obtain ⟨n, t₀, h1, h2, -⟩ := hM _ ho; exact ⟨trivial, n, t₀, h1, h2⟩
      · exact h.elim
    | len y n => exact ⟨trivial, hk _ (hlen y n (ho.imp id fun h => h.1))⟩
    | sub v x₁ x₂ =>
      obtain ⟨h1, h2⟩ := hO.sub v x₁ x₂ (ho.imp id fun h => h.1)
      exact ⟨h2, (hs.var v h1).1⟩
  refine ⟨η, σ', .ax .refl, fun q h => ⟨wt_val (hq q h), wt_okExp (hq q h)⟩, fun o ho => hcase o (.inl ho) ?_, fun o ho => hcase o (.inr ⟨ho, ?_⟩) ?_, ?_⟩
  · have := hO.one o ho; cases o <;> first | exact ho | exact this
  · have := hO.two o ho; cases o <;> first | trivial | exact this
  · have := hO.two o ho; cases o <;> first | trivial | exact this
  · intro c hc c' hi
    obtain ⟨r, ⟨-, h1⟩, h2⟩ := (hk _ (hprem c hc)).2 c' hi
    rw [strip_bool_inv h2] at h1; exact h1

/-- A `.raw` occurrence has a premise that determines its case. -/
def RawP (R : Rep) (cs : List Exp) (v : VE) : Prop :=
  ∀ m, v.k = .raw m → ∃ x as cs', v.τ = .var x as ∧ R.shape x = some (.variant cs') ∧ .natw m ∈ cs' ∧
    ∃ op e₂, .cmp op (.sel (.acc (.var v.y) (.proj .root m)) 0) e₂ ∈ cs

theorem pure_complete (hR : RepWF R) (hN : Na M E R F) (hT : srtB M R T = true) (hO : OccS fr bi S R qv O₁ O₂)
    (hcd : List.Forall₂ (CdOk fr bi S M E R O₁ (qv.map (·.1)) tcs) cond ks)
    (hmv : (O₁.flatMap Occ.mv).Nodup) (hlt : ∀ x, x ∈ O₁.flatMap Occ.mv ↔ x ∈ lt.vars)
    (hsz : ∀ y n, .sz y n ∈ ks → .len y n ∈ O₁) (hpr : ∀ e, .prem e ∈ ks → e ∈ cs)
    (hraw : ∀ v, .var v ∈ O₁ → RawP R cs v) (hso : ∀ v, .var v ∈ O₁ → SrtV M R T v)
    (htc : ∀ p ∈ tcs, TcOk fr bi S M E R p.1 p.2) :
    CondC S M E fr bi R (qv.map (·.1)) cs lt P' P' O₁ O₂ [] cond := by
  intro ρ hf hsv hI _ hcs
  obtain ⟨η, h1, h2, h3⟩ := eta_il hf hsv hO.iv hI
  obtain ⟨σ, h4, h5, h6, -⟩ := st_ex (A := fun _ _ => False) (fr := fr) (bi := bi) (S := S) hN hT hmv (fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1⟩) (by
    intro v m hv hk
    obtain ⟨x, as, cs', e1, e2, e3, op, e₂, e4⟩ := hraw v hv m hk
    obtain ⟨-, ⟨t, e5⟩, e6⟩ := h1 v hv
    rw [e1] at e5 ⊢
    exact raw_val hR hf (hcs _ e4) e6 e5 e2 e3) hso (fun a ha => (hO.one _ ha).elim)
  have hη : ∀ y ∈ qv.map (·.1), IsVal (η y) := fun y _ => h3 y
  refine ⟨η, σ, σ, σ, .ax .refl, h4, fun x => by rw [h5]; exact hlt x, conds_c hcd htc h6 hη ?_, ?_, ?_⟩
  · intro k hk
    cases k with
    | one => trivial
    | prem e =>
      intro b hb
      have := hb.1 ρ h2 _ (hcs e (hpr e hk))
      cases this; rfl
    | sz y n =>
      obtain ⟨ws, e1, e2⟩ := hI _ (hsz y n hk)
      obtain ⟨vs, e3, rfl⟩ := strip_list_inv (h2 _ _ e1).symm
      exact ⟨vs, e3, by simpa using strip_num_inv (h2 _ _ e2).symm⟩
  · intro o ho
    have h7 := hO.one o ho
    cases o with
    | var v => exact ⟨(h6.var v ho).2, fun w h => h2 _ _ h⟩
    | aux | comp => exact h7.elim
    | sub v x₁ x₂ => exact (hO.sub v x₁ x₂ (.inl ho)).2
    | _ => trivial
  · intro o ho
    have h7 := hO.two o ho
    cases o with
    | var v => exact ⟨(h6.var v h7).2, fun w h => h2 _ _ h⟩
    | aux | comp | wrap => exact h7.elim
    | sub v x₁ x₂ => exact (hO.sub v x₁ x₂ (.inr ho)).2
    | _ => trivial

end

end RuleTr
