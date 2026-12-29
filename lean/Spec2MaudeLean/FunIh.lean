import Spec2MaudeLean.FunIg

/-!
# Integer operations: the IL and Maude (step H7 of `PLAN.md`)

    f(N, U, i, j) = (e)     ceq g(N, U, X, Y) = P if P >= 0 and P <= B = true .
    f(N, S, i, j) = (e')    ceq g(N, S, X, Y) = P' if P' >= 0 and P' <= B' = true .

`(e)` has the type `uN(N)` or `uN(32)`; the IL checks its range when it builds the result, the equation in its condition. The
number is always in the range (`RgC`: a remainder by `2^N`, or a truth value), so both have the same results (`ig_correct`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- `DefSame` for parameters whose type depends on an earlier one (`iN(N)`): every value of the type has a representation. -/
def DefSameD (S : Store) (M : Module) (E : Engine) (fr : Id → Prop) (bi : Builtins) (c : Cert) (x : Id) (f : Name × Name) : Prop :=
  ∃ d, lookupFun S x = some d ∧ (∀ p ∈ d.ps, isExpParam p = true) ∧ (∀ y t, .exp y t ∈ d.ps → t ∈ c.inputTypes ∨ ∀ v, ValOf S t v → ∃ u, c.enc t v u) ∧
    ∀ vs ts, vs.length = d.ps.length → EncAll c (paramTypes d.ps) vs ts → ∀ v,
      (ArgsWT S fr bi d.ps vs → (∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v') → MaudeResults M E c d.t (callTerm f ts) v) ∧
      (ArgsCl S fr bi d.ps vs → MaudeResults M E c d.t (callTerm f ts) v → ∃ v', CallEval fr bi S x (vs.map .exp) v' ∧ SameVal v v')

theorem DefSame.d {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {c : Cert} {x : Id} {f : Name × Name} (h : DefSame S M E fr bi c x f) : DefSameD S M E fr bi c x f := by
  obtain ⟨d, h1, h2, h3, h4⟩ := h; exact ⟨d, h1, h2, fun y t h => .inl (h3 y t h), h4⟩

/-! ## The range -/

/-- `2^N - 1`, as the type `uN(N)` says it. -/
def rgB (N : Exp) : Exp := .cvt (.bin (.num .sub) (nI (.bin (.num .pow) (nE 2) N)) (nI (nE 1))) .int .nat

/-- Remainders by `2^N`. -/
inductive BdE (N : Id) : Exp → Prop
  | mod : BdE N (.bin (.num .mod) a (.bin (.num .pow) (nE 2) (.var N)))
  | imod : BdE N (.cvt (.bin (.num .mod) a (.cvt (.bin (.num .pow) (nE 2) (.var N)) .nat .int)) .int .nat)

/-- A call of a closed definition whose results are at most `K`. -/
def BdK (S : Store) (e : Exp) (K : ℕ) : Prop :=
  ∃ x o a b ps t, ∃ ents : List Ent, e = .call x [.exp (.cmp o a b)] ∧ lookupFun S x = some ⟨ps, t, ents.map Ent.clause⟩ ∧ ents ≠ [] ∧
    ∀ d ∈ ents, d.ps.length = 1 ∧ (∀ p ∈ d.ps, isAt p = true) ∧ isData d.r = true ∧ ∀ j, strip d.r = nE j → j ≤ K

/-- The type `t` of the result is `uN(N)` or `uN(k)`, `eB` its bound, and `e` stays in the range. -/
def RgC (S : Store) (c : Cs) (N : Id) : Prop :=
  (∃ y, c.t = .var y [.exp (.var N)] ∧ c.eB = rgB (.var N) ∧ (∀ n, RgT S c.m n (.var y [.exp (nE n)])) ∧ BdE N c.e) ∨
  ∃ y k, c.t = .var y [] ∧ c.eB = nE (2 ^ k - 1) ∧ RgT S c.m k (.var y []) ∧ BdK S c.e (2 ^ k - 1)

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {ρ : Id → Exp → Prop}

theorem den_pow {N : Id} {n : ℕ} {w : Exp} (hρ : ∀ w, ρ N w → w = nE n) (h : Den fr bi S L ρ (.bin (.num .pow) (nE 2) (.var N)) w) : w = nE (2 ^ n) := by
  cases h with
  | other h => simp [known] at h
  | binNum h1 h2 h3 =>
    have g1 := h1.data_eq rfl
    have g2 := hρ _ (den_var h2)
    simp only [strip, Exp.num.injEq] at g1 g2; subst g1 g2
    simp only [numbin, Option.some.injEq] at h3; rw [← h3]

theorem mod_nat {a : Num} {m k : ℕ} (hm : 0 < m) (h : numbin .mod a (.nat m) = some (.nat k)) : k < m := by
  cases a <;> simp only [numbin] at h <;> try (cases h; done)
  rw [if_pos hm.ne'] at h
  simp only [Option.some.injEq, Num.nat.injEq] at h
  rw [← h]; exact Nat.mod_lt _ hm

theorem mod_int {a b : Num} {m k : ℕ} (hm : 0 < m) (h : numbin .mod a (.int m) = some b) (hc : numcvt .nat b = some (.nat k)) : k < m := by
  cases a <;> simp only [numbin] at h <;> try (cases h; done)
  rename_i a
  rw [if_pos (by exact_mod_cast hm.ne')] at h
  simp only [Option.some.injEq] at h; subst h
  simp only [numcvt, numcvtNat] at hc
  split_ifs at hc with h0
  simp only [Option.some.injEq, Num.nat.injEq] at hc
  have h4 : a.tmod (m : ℤ) < (m : ℤ) := Int.tmod_lt_of_pos _ (by exact_mod_cast hm)
  omega

theorem BdE.lt {N : Id} {n k : ℕ} (hb : BdE N e) (hρ : ∀ w, ρ N w → w = nE n) (h : Den fr bi S L ρ e (nE k)) : k + 1 ≤ 2 ^ n := by
  have hp : 0 < 2 ^ n := by positivity
  cases hb with
  | mod =>
    generalize hw : nE k = w at h
    cases h with
    | other h => simp [known] at h
    | binNum h1 h2 h3 =>
      have g := den_pow hρ h2
      simp only [Exp.num.injEq] at g hw; subst g hw
      exact mod_nat hp h3
  | imod =>
    generalize hw : nE k = w at h
    cases h with
    | other h => simp [known] at h
    | cvt h hc =>
      simp only [Exp.num.injEq] at hw; subst hw
      generalize hw : Exp.num _ = w at h
      cases h with
      | other h => simp [known] at h
      | binNum h1 h2 h3 =>
        simp only [Exp.num.injEq] at hw; subst hw
        generalize hw : Exp.num _ = w at h2
        cases h2 with
        | other h => simp [known] at h
        | cvt h2 hc2 =>
          simp only [Exp.num.injEq] at hw; subst hw
          have g := den_pow hρ h2
          simp only [Exp.num.injEq] at g; subst g
          simp only [numcvt, numcvtInt, Option.some.injEq] at hc2; subst hc2
          exact mod_int hp h3 hc

theorem BdK.le {K k : ℕ} (hb : BdK S e K) (h : Den fr bi S L ρ e (nE k)) : k ≤ K := by
  obtain ⟨x, o, a, b, ps, t, ents, rfl, hx, hne, he⟩ := hb
  have hcl : ents.map Ent.clause ≠ [] := by simpa using hne
  generalize hw : nE k = w at h
  cases h with
  | other h => simp [known] at h
  | callB _ _ _ _ hx' => rw [hx] at hx'; injection hx' with h; injection h with _ _ h; exact absurd h hcl
  | @call _ _ _ _ _ _ L' ρ' _ _ as hl ha hd hvv hx' h =>
    rw [hx] at hx'; cases hx'
    match as, hl with
    | [a'], _ =>
      obtain ⟨v, hv⟩ := hvv 0 (by simp) (by simp) ⟨_, rfl⟩
      simp only [List.getElem_cons_zero] at hv; subst hv
      have hD := ha 0 (by simp) (by simp) _ v rfl rfl
      have hat : isAt v = true := by
        have hv := hd v (by simp)
        have : ∃ b, strip v = .bool b := by
          generalize strip v = u at hD
          cases hD with
          | other h => simp [known] at h
          | _ => exact ⟨_, rfl⟩
        obtain ⟨b, h⟩ := this
        rw [strip_bool_inv h]; rfl
      obtain ⟨d, hd', -, h2⟩ := den_closed (vs := [v]) (by simpa using hat) (fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩) h
      exact (he d hd').2.2.2 _ (by rw [← h2, hw])

/-- A value gives a value of the denotation. -/
theorem ev_denC {e w : Exp} (hη : ∀ y ∈ L, IsVal (η y)) (hf : cal e = true) (hi : insB L e = true) (h : EV fr bi S L η e w) : Den fr bi S L (fun y w => y ∈ L ∧ w = strip (η y)) e w := by
  obtain ⟨e', h1⟩ := cal_inst (η := η) hf hi
  obtain ⟨r, hr, rfl⟩ := h.2 _ h1
  exact red_den h1 hr (by rintro y a ⟨h, rfl⟩; exact hη y h) (by rintro y a ⟨h, rfl⟩; exact ⟨h, rfl⟩)

theorem ev_denI (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {k : ℕ} {qv : List (Id × Typ)} {e w : Exp} (hη : ∀ y ∈ qv.map (·.1), IsVal (η y)) (hz : szE k e < k) (hi : insB (qv.map (·.1)) e = true)
    (h : EV fr bi S (qv.map (·.1)) η e w) : Den fr bi S (qv.map (·.1)) (fun y w => y ∈ qv.map (·.1) ∧ w = strip (η y)) e w := by
  obtain ⟨e', he'⟩ := subst_ex hF k _ (.E e) le_rfl hz (vals qv η)
  have h1 := vals_ins hη hi he'
  obtain ⟨r, hr, rfl⟩ := h.2 _ h1
  exact red_den h1 hr (by rintro y a ⟨h, rfl⟩; exact hη y h) (by rintro y a ⟨h, rfl⟩; exact ⟨h, rfl⟩)

theorem rgB_ev {N : Id} {n : ℕ} (hN : N ∈ L) (hη : η N = nE n) : EV fr bi S L η (rgB (.var N)) (nE (2 ^ n - 1)) := by
  have h0 : EV fr bi S L η (.var N) (nE n) := by have := EV.var (Fresh := fr) (Bi := bi) (S := S) hN (η := η) (by rw [hη]; exact .num _); rwa [hη] at this
  have h1 : EV fr bi S L η (nI (.bin (.num .pow) (nE 2) (.var N))) (.num (.int ((2 ^ n : ℕ) : ℤ))) := ((EV.num _).binNum h0 (c := .nat (2 ^ n)) (by simp [numbin])).cvt (by simp [numcvt, numcvtInt])
  have h2 : EV fr bi S L η (nI (nE 1)) (.num (.int 1)) := (EV.num _).cvt (by simp [numcvt, numcvtInt])
  refine (h1.binNum h2 (c := .int ((2 ^ n - 1 : ℕ) : ℤ)) ?_).cvt ?_
  · have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [numbin]; congr 2; push_cast [Nat.cast_sub this]; ring
  · show (if (0 : ℤ) ≤ ((2 ^ n - 1 : ℕ) : ℤ) then some (Num.nat ((2 ^ n - 1 : ℕ) : ℤ).toNat) else none) = _
    rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast]

/-- What the range gives for given arguments. -/
theorem RgC.get {c : Cs} {N : Id} (h : RgC S c N) (hN : N ∈ c.nm) (hnd : c.nm.Nodup) {n : ℕ} (hη : η N = nE n) : ∃ j t', SubstR fr (.typ (vals c.qv η) c.t t') ∧ SubstR fr (.typ {} t' t') ∧ RgT S c.m j t' ∧
    EV fr bi S c.nm η c.eB (nE (2 ^ j - 1)) ∧ (cal c.eB = true ∧ insB c.nm c.eB = true) ∧ ∀ k, Den fr bi S c.nm (fun y w => y ∈ c.nm ∧ w = strip (η y)) c.e (nE k) → k + 1 ≤ 2 ^ j := by
  rcases h with ⟨y, h1, h2, h3, h4⟩ | ⟨y, k, h1, h2, h3, h4⟩
  · refine ⟨n, .var y [.exp (nE n)], ?_, .typ_VAR (by simp) rfl (all2_one (.arg_EXP .exp_num)), h3 n, h2 ▸ rgB_ev hN hη, by rw [h2]; exact ⟨rfl, by simpa [rgB, insB] using hN⟩,
      fun k hD => h4.lt (fun w hw => by rw [hw.2, hη]; rfl) hD⟩
    rw [h1]
    refine .typ_VAR (by simp [vals]) rfl (all2_one (.arg_EXP ?_))
    have hy : (N, η N) ∈ (vals c.qv η).exp := vals_mem.mpr ⟨hN, rfl⟩
    rw [← hη]; exact .exp_VAR_subst hy (.nodup (by simpa [vals, Function.comp_def, Cs.nm] using hnd) hy)
  · refine ⟨k, .var y [], by rw [h1]; exact subst_var_nil' _ rfl _, subst_var_nil' _ rfl _, h3, by rw [h2]; exact EV.num _, by rw [h2]; exact ⟨rfl, rfl⟩, fun j hD => ?_⟩
    have := h4.le hD; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

/-! ## Types that depend on the first parameter -/

/-- `τp`: the type of a parameter, `z` the first parameter; `τ`: the type of the variable, `N` the first variable. -/
def Dq (S : Store) (z N : Id) (τp τ : Typ) : Prop :=
  (TyOk S τp ∧ τ = τp) ∨ ∃ y, τp = .var y [.exp (.var z)] ∧ τ = .var y [.exp (.var N)] ∧ ∀ n, TyOk S (.var y [.exp (nE n)])
def inT (z : Id) (n : ℕ) : Typ → Typ
  | .var y [.exp (.var x)] => if x = z then .var y [.exp (nE n)] else .var y [.exp (.var x)]
  | t => t
def DT (S : Store) (z : Id) (τ : Typ) : Prop := TyOk S τ ∨ ∃ y, τ = .var y [.exp (.var z)] ∧ ∀ n, TyOk S (.var y [.exp (nE n)])

theorem inT_ok {z : Id} {n : ℕ} (h : TyOk S τ) : inT z n τ = τ := by cases h <;> rfl
theorem DT.ok {z : Id} {n : ℕ} (h : DT S z τ) : TyOk S (inT z n τ) := by
  rcases h with h | ⟨y, rfl, h⟩
  · rwa [inT_ok h]
  · simpa [inT] using h n
theorem Dq.dt {z N : Id} (h : Dq S z N τp τ) : DT S z τp := h.imp (·.1) fun ⟨y, h1, _, h2⟩ => ⟨y, h1, h2⟩

theorem Dq.sub {z N : Id} {n : ℕ} {s : Formal.Subst} (h : Dq S z N τp τ) (hs : s.typ = []) (h1 : SubstR fr (.exp s (.var N) (nE n))) : SubstR fr (.typ s τ (inT z n τp)) := by
  rcases h with ⟨h, rfl⟩ | ⟨y, rfl, rfl, h⟩
  · rw [inT_ok h]; exact tyOk_subst h hs
  · simp only [inT, if_true]; exact .typ_VAR (by simp) rfl (all2_one (.arg_EXP h1))

theorem DT.inv {z : Id} {n : ℕ} (h : DT S z τ) (hs : SubstR fr (.typ { exp := [(z, nE n)] } τ t')) : t' = inT z n τ := by
  rcases h with h | ⟨y, rfl, h⟩
  · rw [inT_ok h]; exact tyOk_subst_inv h rfl hs
  · simp only [inT, if_true]
    cases hs with
    | @typ_VAR _ _ _ as' _ hl h =>
      match as', hl with
      | [a], _ =>
        have := h 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at this
        cases this with
        | arg_EXP g0 =>
          cases g0 with
          | exp_VAR_subst g _ => simp at g; rw [g]
          | exp_VAR g => exact absurd (by simp) (g (nE n))

/-- The types of the arguments. -/
theorem wt_args {z : Id} {n : ℕ} {τ₀ : Typ} {tbs : List TypBind} {ws : List Exp} (h0 : ∀ b ∈ tbs, DT S z b.t) (hw : WT fr bi S (.tup (.mk z τ₀ :: tbs)) (.tup (nE n :: ws))) :
    WT fr bi S τ₀ (nE n) ∧ ∀ i (h₁ : i < tbs.length) (h₂ : i < ws.length), WT fr bi S (inT z n tbs[i].t) ws[i] := by
  cases hw with
  | tupCons h₁ hs h₂ =>
    refine ⟨h₁, ?_⟩
    cases hs with
    | @typ_TUP _ _ tbs' hl h =>
      have h3 : ∀ i (a : i < tbs.length) (b : i < tbs'.length), tbs'[i].t = inT z n tbs[i].t := fun i a b => by
        have h4 := h i a b
        have h5 := h0 _ (List.getElem_mem a)
        generalize tbs[i] = b at *
        generalize tbs'[i] = b' at *
        cases h4 with | typbind h4 => exact h5.inv h4
      obtain ⟨-, h6⟩ := wt_tup_ok (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        rw [h3 i (by omega) hi]; exact (h0 _ (List.getElem_mem _)).ok) h₂
      intro i a b
      rw [← h3 i a (by omega)]; exact h6 i b (by omega)

theorem inT_gt {z : Id} {n : ℕ} (h : gt S τ = true) : gt S (inT z n τ) = true := by
  unfold inT; split
  · split_ifs
    · simpa [gt, isExpArg] using h
    · exact h
  · exact h
theorem inT_nm {z : Id} {n : ℕ} (h : nmT τ = true) : nmT (inT z n τ) = true := by
  unfold inT; split
  · split_ifs <;> simp [nmT]
  · exact h

end

/-! ## The equation -/

/-- `q` is the translation of the clause `c`. -/
structure CsM (M : Module) (R : Rep) (T : SrtT) (C : Id → Name → List Typ → Typ → Prop) (g : Name) (τ : Typ) (c : Cs) (q : Stmt) : Prop where
  how : ¬ IsOwise q
  hl : q.lhs = .app g (c.l.map Pc.tm)
  hr : q.rhs = c.P
  hc : q.cond = [.eq (.app "_and_" c.Q) trueT]
  ho : c.Q = [(rcQ c.P c.B).1, (rcQ c.P c.B).2] ∨ c.Q = [(rcQ c.P c.B).2, (rcQ c.P c.B).1]
  nb : NbT M R (c.l.flatMap Pc.ve) C c.e c.P
  bb : NuT R (c.l.flatMap Pc.ve) C .nat c.eB c.B
  srt : ∀ v ∈ c.l.flatMap Pc.ve, SrtV M R T v
  xn : ((c.l.flatMap Pc.ve).map (·.X)).Nodup
  cst : ∀ t m τp P, Pc.c t m τp P ∈ c.l → noVars P = true ∧ ∀ t', Enc R .own τp (.inj t' m (.tup []) (some trueqpr)) P
  enc : ∀ t' n, Enc R .own τ (.inj t' c.m (.tup [nE n]) (some trueqpr)) (natLit n)

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {R : Rep} {T : SrtT} {η : Id → Exp} {l : List Pc} {ws : List Exp} {ts : List Term}

/-- The arguments of the call and their translations. -/
def EnL (R : Rep) (l : List Pc) (ws : List Exp) (ts : List Term) : Prop :=
  l.length = ts.length ∧ ∀ i (h₁ : i < l.length) (h₂ : i < ws.length) (h₃ : i < ts.length), Enc R .own l[i].ty ws[i] ts[i]

theorem EnL.tl {p : Pc} {w : Exp} {t : Term} (h : EnL R (p :: l) (w :: ws) (t :: ts)) : Enc R .own p.ty w t ∧ EnL R l ws ts :=
  ⟨h.2 0 (by simp) (by simp) (by simp), by simpa using h.1, fun i a b c => h.2 (i + 1) (by simpa using a) (by simpa using b) (by simpa using c)⟩

theorem inv_strip0 {w : Exp} {m : Mixop} (hw : IsVal w) (h : strip w = .inj dT m (.tup []) none) : ∃ t', w = .inj t' m (.tup []) (some trueqpr) := by
  cases hw with
  | inj t' m' u hu =>
    simp only [strip, Exp.inj.injEq] at h
    obtain ⟨-, rfl, h, -⟩ := h
    cases hu with
    | tup vs => simp only [strip, stripL_eq, Exp.tup.injEq, List.map_eq_nil_iff] at h; subst h; exact ⟨t', rfl⟩
    | opt o => cases o <;> simp [strip] at h
    | _ => simp [strip] at h
  | opt o => cases o <;> simp [strip] at h
  | _ => simp [strip] at h

theorem subs_skip {X s : Name} {t : Term} {σ : Maude.Subst} (hn : ∀ v ∈ l.flatMap Pc.ve, v.X ≠ X) (hc : ∀ t m τp P, Pc.c t m τp P ∈ l → noVars P = true) :
    Term.substs (((X, s), t) :: σ) (l.map Pc.tm) = Term.substs σ (l.map Pc.tm) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, Term.substs]
    rw [ih (fun v hv => hn v (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hv)) fun t m τp P h => hc t m τp P (.tail _ h)]
    congr 1
    cases p with
    | v x τ τp Y s' =>
      have h1 : Y ≠ X := hn ⟨x, τp, Y, s', .own⟩ (by simp [Pc.ve])
      simp [Pc.tm, Term.subst, Maude.Subst.lookup, h1]
    | c t m τp P => have := hc t m τp P (.head _); simp only [Pc.tm]; rw [subst_noVars _ _ this, subst_noVars _ _ this]

/-- The values give a match. -/
theorem cs_sg (hR : RepWF R) (hsT : srtB M R T = true) (hm : MtV η l ws) (hw : ∀ w ∈ ws, IsVal w) (he : EnL R l ws ts) (hs : ∀ v ∈ l.flatMap Pc.ve, SrtV M R T v) (hn : ((l.flatMap Pc.ve).map (·.X)).Nodup)
    (hc : ∀ t m τp P, Pc.c t m τp P ∈ l → noVars P = true ∧ ∀ t', Enc R .own τp (.inj t' m (.tup []) (some trueqpr)) P) :
    ∃ σ, SubstOk M σ ∧ (∀ x, x ∈ Term.varsL (l.map Pc.tm) ↔ x ∈ σ.map Prod.fst) ∧ Term.substs σ (l.map Pc.tm) = ts := by
  induction hm generalizing ts with
  | nil => obtain rfl := List.length_eq_zero_iff.mp he.1.symm; exact ⟨[], substOk_nil, by simp [Term.varsL], rfl⟩
  | @v x w l ws τ τp X s h _ ih =>
    match ts, he.1 with
    | t :: ts, _ =>
      obtain ⟨h1, h2⟩ := he.tl
      simp only [List.flatMap_cons, Pc.ve, List.singleton_append, List.map_cons, List.nodup_cons] at hn
      obtain ⟨σ, g1, g2, g3⟩ := ih (fun w h => hw w (.tail _ h)) h2 (fun v hv => hs v (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hv)) hn.2 fun t m τp P h => hc t m τp P (.tail _ h)
      obtain ⟨s1, s2, s3⟩ := hs ⟨x, τp, X, s, .own⟩ (by simp [Pc.ve])
      refine ⟨((X, s), t) :: σ, substOk_cons ((enc_sort hsT h1).1.up s3) s1 s2 g1, fun y => ?_, ?_⟩
      · simp only [List.map_cons, Term.varsL, Pc.tm, Term.vars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rw [g2 y]
      · simp only [List.map_cons, Term.substs]
        rw [subs_skip (fun v hv he => hn.1 (List.mem_map.mpr ⟨v, hv, he⟩)) fun t m τp P h => (hc t m τp P (.tail _ h)).1, g3]
        simp [Pc.tm, Term.subst, Maude.Subst.lookup]
  | @c w m l ws t τp P h _ ih =>
    match ts, he.1 with
    | u :: ts, _ =>
      obtain ⟨h1, h2⟩ := he.tl
      obtain ⟨σ, g1, g2, g3⟩ := ih (fun w h => hw w (.tail _ h)) h2 (fun v hv => hs v (by simpa [Pc.ve] using hv)) (by simpa [Pc.ve] using hn) fun t m τp P h => hc t m τp P (.tail _ h)
      obtain ⟨c1, c2⟩ := hc t m τp P (.head _)
      obtain ⟨t', rfl⟩ := inv_strip0 (hw _ (.head _)) h
      have hv := hw _ (.head _)
      obtain rfl := enc_det hR (c2 t') (strip_sameVal hv hv rfl) h1
      refine ⟨σ, g1, fun y => ?_, ?_⟩
      · simp only [List.map_cons, Term.varsL, Pc.tm]; rw [vars_nil _ c1, List.nil_append]; exact g2 y
      · simp only [List.map_cons, Term.substs]; rw [g3]; simp only [Pc.tm]; rw [subst_noVars _ _ c1]

/-- A match gives the values of the variables. -/
theorem cs_vars {L : List Id} {σ : Maude.Subst} (hL : ∀ y ∈ (l.flatMap Pc.q).map (·.1), y ∈ L) (hm : MtV η l ws) (he : EnL R l ws ts) (hx : List.Forall₂ (AxEq M) (Term.substs σ (l.map Pc.tm)) ts) :
    Vars M R L (l.flatMap Pc.ve) η σ := by
  induction hm generalizing ts with
  | nil => intro v hv; simp at hv
  | v h _ ih =>
    match ts, he.1 with
    | t :: ts, _ =>
      obtain ⟨h1, h2⟩ := he.tl
      simp only [List.map_cons, Term.substs] at hx
      cases hx with | cons x1 x2 =>
      intro v hv
      simp only [List.flatMap_cons, Pc.ve, List.singleton_append, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨hL _ (by simp [Pc.q]), t, h ▸ h1, x1⟩
      · exact ih (fun y hy => hL y (by simp only [List.flatMap_cons, List.map_append, List.mem_append]; exact .inr hy)) h2 x2 v hv
  | c h _ ih =>
    match ts, he.1 with
    | t :: ts, _ =>
      obtain ⟨h1, h2⟩ := he.tl
      simp only [List.map_cons, Term.substs] at hx
      cases hx with | cons x1 x2 =>
      intro v hv
      exact ih (fun y hy => hL y (by simpa [Pc.q] using hy)) h2 x2 v (by simpa [Pc.ve] using hv)

/-- A match gives the constants. -/
theorem cs_cm {σ : Maude.Subst} (hR : RepWF R) (hMo : ModOk M R) (hlw : l.length = ws.length) (he : EnL R l ws ts) (hx : List.Forall₂ (AxEq M) (Term.substs σ (l.map Pc.tm)) ts)
    (hc : ∀ t m τp P, Pc.c t m τp P ∈ l → noVars P = true ∧ ∀ t', Enc R .own τp (.inj t' m (.tup []) (some trueqpr)) P) : CM l ws := by
  induction l generalizing ws ts with
  | nil => obtain rfl := List.length_eq_zero_iff.mp hlw.symm; exact .nil
  | cons p l ih =>
    match ws, ts, hlw, he.1 with
    | w :: ws, t :: ts, hlw, _ =>
      obtain ⟨h1, h2⟩ := he.tl
      simp only [List.map_cons, Term.substs] at hx
      cases hx with | cons x1 x2 =>
      have h3 := ih (by simpa using hlw) h2 x2 fun t m τp P h => hc t m τp P (.tail _ h)
      cases p with
      | v => exact .v h3
      | c t' m τp P =>
        obtain ⟨c1, c2⟩ := hc t' m τp P (.head _)
        simp only [Pc.tm] at x1; rw [subst_noVars _ _ c1] at x1
        refine .c ?_ h3
        rw [← sameVal_strip (enc_inj hR hMo (c2 dT) h1 (axEq_obs hMo.obsOk x1))]; simp [strip, stripL]

theorem MtV.uniq {η' : Id → Exp} (h : MtV η l ws) (h' : MtV η' l ws) : ∀ y ∈ (l.flatMap Pc.q).map (·.1), η' y = η y := by
  induction h with
  | nil => simp
  | v h _ ih =>
    cases h' with | v g g' =>
    intro y hy
    simp only [List.flatMap_cons, Pc.q, List.singleton_append, List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    exacts [g.trans h.symm, ih g' y hy]
  | c _ _ ih => cases h' with | c g g' => intro y hy; exact ih g' y (by simpa [Pc.q] using hy)

end

/-! ## Both sides -/

/-- What the first parameter and the types of a clause satisfy. -/
structure CsT (S : Store) (z : Id) (τ₀ : Typ) (c : Cs) : Prop where
  hd : ∃ N X s l', c.l = .v N τ₀ τ₀ X s :: l' ∧ (∀ x τ τp X s, Pc.v x τ τp X s ∈ l' → Dq S z N τp τ ∧ gt S τp = true ∧ nmT τp = true) ∧ RgC S c N

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}
  {C : Id → Name → List Typ → Typ → Prop} {τ₀ τ : Typ} {z : Id} {ps' : List Param} {cs : List Cs}

/-- **The definition has the same results.** -/
theorem ig_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (hnb : nuB M R = true) (hP : pairB M "_and_" = true)
    {x : Id} {f : Name × Name} {k : ℕ} (hx : lookupFun S x = some ⟨.exp z τ₀ :: ps', τ, cs.map Cs.cl⟩) (hexp : ∀ p ∈ ps', isExpParam p = true)
    (hin : ∀ y t, Param.exp y t ∈ (.exp z τ₀ :: ps' : List Param) → t ∈ c.inputTypes ∨ ∀ v, ValOf S t v → ∃ u, c.enc t v u) (hne : cs ≠ [])
    (hdt : ∀ y t, Param.exp y t ∈ ps' → DT S z t) (ht₀ : TyOk S τ₀) (hg₀ : gt S τ₀ = true) (hn₀ : nmT τ₀ = true) (hnat : ∀ v t, Enc R .own τ₀ v t → ∃ n, v = nE n)
    (hty : ∀ c ∈ cs, c.l.map Pc.ty = τ₀ :: paramTypes ps') (hI : ∀ c ∈ cs, CsI S k c) (hT : ∀ c ∈ cs, CsT S z τ₀ c) (hd : cs.Pairwise fun a b => dfC a.l b.l = true)
    (he : ∀ c ∈ cs, ∃ q ∈ M.eqs, CsM M R T C f.1 τ c q) (un : ∀ q ∈ M.eqs, topOp q.lhs = some f.1 → ∃ c ∈ cs, CsM M R T C f.1 τ c q)
    (hfr : FreeOp M f.1 fun _ => True) (hpo : PosOk M f.1) (hen : R.encName f.1 = false) (hrl : ¬ RlHead M f.1) : DefSameD S M E fr bi c x f := by
  classical
  have hN := hv.bd.sk.hN
  have hU : NuM M E R _ := ⟨hN, hv.hMo, hv.hrl, hv.bd.canon, hnb⟩
  refine ⟨_, hx, by simpa [isExpParam] using hexp, hin, fun vs ts hl henc v => ?_⟩
  obtain ⟨hlt, hlvt, hall⟩ := henc
  have hpt : paramTypes (.exp z τ₀ :: ps') = τ₀ :: paramTypes ps' := by simp [paramTypes]
  have hencA : ∀ i (h₁ : i < (τ₀ :: paramTypes ps').length) (h₂ : i < vs.length) (h₃ : i < ts.length), Enc R .own (τ₀ :: paramTypes ps')[i] vs[i] ts[i] := fun i h₁ h₂ h₃ => by
    have := hall i (by rw [hpt]; exact h₁) h₂ h₃; rw [hv.hc] at this; simpa only [hpt] using this
  rw [hpt] at hlt
  have hlc : ∀ c ∈ cs, c.l.length = vs.length := fun c h => by have := congrArg List.length (hty c h); simpa using this.trans hlt
  -- the arguments with other annotations
  have hEn : ∀ {ws : List Exp}, SameVal (.tup vs) (.tup ws) → ∀ c ∈ cs, EnL R c.l ws ts := fun {ws} hs c hc => by
    cases hs with | tup hls hs =>
    refine ⟨by rw [hlc c hc, hlvt], fun i a b d => ?_⟩
    have h1 : c.l[i].ty = (τ₀ :: paramTypes ps')[i]'(by rw [← hty c hc]; simpa using a) := by simp only [← hty c hc, List.getElem_map]
    rw [h1]; exact enc_sameVal (hencA i _ (by omega) d) (hs i (by omega) b)
  have hvv : ∀ v ∈ vs, IsVal v := by intro v hm; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm; exact enc_val (hencA i (by omega) hi (by omega))
  have hvr : SameVal (.tup vs) (.tup vs) := strip_sameVal (.tup _ hvv) (.tup _ hvv) rfl
  have htn : ts ≠ [] := by rintro rfl; simp at hlvt; subst hlvt; simp at hlt
  have hcall : callTerm f ts = .app f.1 ts := by obtain ⟨f₁, f₂⟩ := f; cases ts with
    | nil => exact absurd rfl htn
    | cons => rfl
  rw [hcall]
  have hVal : ∀ {c : Cs} {η : Id → Exp} {ws : List Exp}, (∀ w ∈ ws, IsVal w) → MtV η c.l ws → ∀ y ∈ c.nm, IsVal (η y) := fun hw hm y hy => hw _ (hm.val y hy)
  -- the first argument
  have h1st : ∀ {c : Cs} {η : Id → Exp} {ws : List Exp}, c ∈ cs → EnL R c.l ws ts → MtV η c.l ws → ∃ N n, N ∈ c.nm ∧ η N = nE n ∧ RgC S c N ∧ ws.head? = some (nE n) := fun {c η ws} hc hE hm => by
    obtain ⟨N, X, s, l', h1, -, h3⟩ := (hT c hc).hd
    have hE' := hE
    rw [h1] at hm hE'
    cases hm with | v g r =>
    match ts, hE'.1 with
    | t :: ts, _ =>
      obtain ⟨n, rfl⟩ := hnat _ _ hE'.tl.1
      exact ⟨N, n, by simp [Cs.nm, Cs.qv, h1, Pc.q], g, h3, rfl⟩
  -- the number and the condition of an equation
  have hcond : ∀ {c : Cs} {q : Stmt} {η : Id → Exp} {ws : List Exp} {σ : Maude.Subst}, c ∈ cs → CsM M R T C f.1 τ c q → (∀ w ∈ ws, IsVal w) → EnL R c.l ws ts → MtV η c.l ws → Vars M R c.nm (c.l.flatMap Pc.ve) η σ →
      (∃ n : ℕ, EqStar M E (c.P.subst σ) (natLit n) ∧ EV fr bi S c.nm η c.e (nE n) ∧ CondE M E σ q.cond σ) ∨ (NoV fr bi S c.nm η c.e ∧ ∀ σ', ¬ CondE M E σ q.cond σ') := by
    intro c q η ws σ hc h hw hE hm hO
    have hη := hVal hw hm
    obtain ⟨N, n, g1, g2, g3, -⟩ := h1st hc hE hm
    obtain ⟨j, t', -, -, -, b1, ⟨b2, b3⟩, b4⟩ := g3.get (fr := fr) (bi := bi) g1 (hI c hc).nd g2
    have hB : EqStar M E (c.B.subst σ) (natLit (2 ^ j - 1)) := by
      rcases nu_eval' (fr := fr) (bi := bi) (S := S) hU hv.wm hη hO hC h.bb with ⟨w, k1, k2, k3⟩ | ⟨⟨a, k1, k2⟩, -⟩
      · have := k3.1 _ (fun _ _ h => h.2) _ (ev_denC hη b2 b3 b1)
        obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le (k1 rfl)
        simp [numE] at this; subst this; exact k2
      · exact (hz_nov k2 k1 _ (fun _ _ h => h.2) _ (ev_denC hη b2 b3 b1)).elim
    obtain ⟨r1, r2⟩ := rc_eval hP hU (P := c.P) hB h.ho
    rcases nb_eval (fr := fr) (bi := bi) (S := S) hU hv.wm hη hO hC h.nb with ⟨k, k1, k2⟩ | ⟨k1, u, k2, k3⟩
    · refine .inl ⟨k, k1, k2, ?_⟩
      have hk := b4 k (ev_denI hv.hF hη (hI c hc).sz (hI c hc).ins k2)
      rw [h.hc, hN.cond_iff (r1 k k1) (hN.boolCan _) (r := trueT) (b := trueT) (.ax .refl) (hN.boolCan true), hN.boolI]
      exact ⟨rfl, by simp; omega⟩
    · refine .inr ⟨k1, fun σ' hh => ?_⟩
      obtain ⟨w, w1, w2, w3⟩ := r2 u k2 k3
      rw [h.hc, hN.cond_iff w1 w2 (r := trueT) (b := trueT) (.ax .refl) (hN.boolCan true)] at hh
      exact w3 hh.2
  -- a clause that matches with a value, or none
  have core : ∀ {ws : List Exp}, (∀ w ∈ ws, IsVal w) → SameVal (.tup vs) (.tup ws) →
      (∃ c ∈ cs, ∃ η, MtV η c.l ws ∧ ∃ n : ℕ, EqStar M E (.app f.1 ts) (natLit n) ∧ EV fr bi S c.nm η c.e (nE n) ∧ ∀ t', Enc R .own τ (.inj t' c.m (.tup [nE n]) (some trueqpr)) (natLit n)) ∨
        ((∀ c ∈ cs, ∀ η, MtV η c.l ws → NoV fr bi S c.nm η c.e) ∧ StkW M E R (.app f.1 ts)) := by
    intro ws hw hs
    by_cases hex : ∃ c ∈ cs, ∃ η, MtV η c.l ws ∧ ¬ NoV fr bi S c.nm η c.e
    · obtain ⟨c, hc, η, hm, hnv⟩ := hex
      obtain ⟨q, hq, h⟩ := he c hc
      have hE := hEn hs c hc
      obtain ⟨σ, s1, s2, s3⟩ := cs_sg hv.bd.hR hv.bd.srt hm hw hE h.srt h.xn h.cst
      have hO : Vars M R c.nm (c.l.flatMap Pc.ve) η σ := cs_vars (fun _ h => h) hm hE (by rw [s3]; exact forall₂_refl M ts)
      rcases hcond hc h hw hE hm hO with ⟨n, n1, n2, n3⟩ | ⟨n1, -⟩
      · refine .inl ⟨c, hc, η, hm, n, ?_, n2, fun t' => h.enc t' n⟩
        have := EqTop.ordinary (E := E) (t := .app f.1 ts) (σ := σ) (σ' := σ) hq h.how ⟨⟨s1, fun y => by rw [h.hl]; simpa [Term.vars] using (s2 y).symm⟩, by
          rw [h.hl]; simp only [Term.subst]; rw [s3]; exact .refl⟩ n3
        rw [h.hr] at this
        exact .step (.top this) n1
      · exact (hnv n1).elim
    · push_neg at hex
      refine .inr ⟨hex, _, .ax .refl, ?_, fun g hg => ?_, f.1, hpo, hen, pos_app_self _ _⟩
      · refine hfr.toFreeOpN.canonical hv.hE hN.hf.eqRooted (fun q hq ht => ?_) trivial (fun a ha => ?_) ?_ fun bs u _ hbi => ?_
        · obtain ⟨c, -, h⟩ := un q hq ht; exact ⟨_, h.hl⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact hv.bd.canon (hencA i (by omega) (by omega) hi)
        · intro q hq ps σ σ' hql _ _ hfm hcd
          obtain ⟨c, hc, h⟩ := un q hq (by rw [hql]; rfl)
          have h0 := h.hl
          rw [hql] at h0; simp only [Term.app.injEq, true_and] at h0; subst h0
          have hE := hEn hs c hc
          have hlw : vs.length = ws.length := by cases hs with | tup h _ => exact h
          obtain ⟨η, hm⟩ := (cs_cm hv.bd.hR hv.hMo ((hlc c hc).trans hlw) hE hfm h.cst).ex (hI c hc).nd
          rcases hcond hc h hw hE hm (cs_vars (fun _ h => h) hm hE hfm) with ⟨n, -, n2, -⟩ | ⟨-, n1⟩
          · exact hex c hc η hm _ (fun _ _ h => h.2) _ (ev_denI hv.hF (hVal hw hm) (hI c hc).sz (hI c hc).ins n2)
          · exact n1 _ hcd
        · obtain ⟨g, cs, d, h1, hd, hn, hs, -⟩ := hv.hE.builtin_special hbi
          cases h1; exact hfr.special d hd hn hs
      · have h1 : f.1 ≠ g := by rintro rfl; exact hrl hg
        simp only [cnt, ind, h1, if_false, Nat.zero_add]
        exact cntL_enc hv.hMo hlt.symm (by omega) hencA (hv.hrl g hg)
  constructor
  · rintro - ⟨v', hce, hsv⟩
    obtain ⟨c', hc', η', hm', w, w1, w2⟩ := cs_res hx hne hI hvv rfl hlc hce
    rcases core hvv hvr with ⟨c₁, hc₁, η, hm, n, n1, n2, n3⟩ | ⟨h, -⟩
    · -- the same clause
      have : c' = c₁ := by
        by_contra hn
        rcases (List.pairwise_iff_getElem.mp hd) with hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₁
        rcases lt_trichotomy i j with h | rfl | h
        · exact dfC_no hm'.cm (hp i j hi hj h) hm.cm
        · exact hn rfl
        · exact dfC_no hm.cm (hp j i hj hi h) hm'.cm
      subst this
      have := n2.1 _ (fun y w h => by rw [h.2, hm.uniq hm' y h.1]) _ w2
      subst this
      refine (one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl n1 (n3 dT)).mpr (strip_sameVal (enc_val (n3 dT)) (sameVal_isVal hsv hce.2) ?_)
      rw [sameVal_strip hsv, w1]; simp [strip, stripL]
    · exact (h c' hc' η' hm' _ (fun _ _ h => h.2) _ w2).elim
  · rintro ⟨ws, hs, hwt, hcl⟩ hmr
    have hw : ∀ w ∈ ws, IsVal w := by
      cases hs with | tup hls hs =>
      intro w hm; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact enc_val (enc_sameVal (hencA i (by omega) (by omega) (by omega)) (hs i (by omega) hi))
    have hss : vs.map strip = ws.map strip := by have := sameVal_strip hs; simpa [strip, stripL_eq] using this
    rcases core hw hs with ⟨c₁, hc₁, η, hm, n, n1, n2, n3⟩ | ⟨-, h⟩
    · have hsv := (one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl n1 (n3 dT)).mp hmr
      have hE := hEn hs c₁ hc₁
      have hI₁ := hI c₁ hc₁
      obtain ⟨N, X, s, l', h1, h2, h3⟩ := (hT c₁ hc₁).hd
      have hNm : N ∈ c₁.nm := by simp [Cs.nm, Cs.qv, h1, Pc.q]
      obtain ⟨n₀, ws', rfl, hηN, hm'⟩ : ∃ n₀ ws', ws = nE n₀ :: ws' ∧ η N = nE n₀ ∧ MtV η l' ws' := by
        have hE' := hE
        rw [h1] at hm hE'
        cases hm with | v g r =>
        match ts, hE'.1 with
        | t :: ts, _ => obtain ⟨n₀, rfl⟩ := hnat _ _ hE'.tl.1; exact ⟨n₀, _, rfl, g, r⟩
      obtain ⟨j, t', t1, t2, t3, -, -, t4⟩ := h3.get (fr := fr) (bi := bi) hNm hI₁.nd hηN
      -- the types of the arguments
      obtain ⟨tbs, p1, p2, -⟩ := paramTup_get hexp
      have hwt' : WT fr bi S (.tup (.mk z τ₀ :: tbs)) (.tup (nE n₀ :: ws')) := by
        have : paramTup (.exp z τ₀ :: ps') = .tup (.mk z τ₀ :: tbs) := by
          simp only [paramTup, Typ.tup.injEq] at p1; simp only [paramTup, List.filterMap_cons, p1]
        rwa [this] at hwt
      have hdt' : ∀ b ∈ tbs, DT S z b.t := fun b hb => by
        have h4 : b.t ∈ paramTypes ps' := p2 ▸ List.mem_map_of_mem hb
        simp only [paramTypes, List.mem_filterMap] at h4
        obtain ⟨p, hp, h5⟩ := h4
        cases p <;> simp at h5
        subst h5; exact hdt _ _ hp
      obtain ⟨w₀, wr⟩ := wt_args hdt' hwt'
      have hl' : l'.map Pc.ty = tbs.map TypBind.t := by have := hty c₁ hc₁; rw [h1] at this; simpa [Pc.ty, p2] using this
      have hηd : (c₁.qv.map fun q => (q.1, η q.1)).map Prod.fst |>.Nodup := by simpa [Function.comp_def, Cs.nm] using hI₁.nd
      have hsN : SubstR fr (.exp (vals c₁.qv η) (.var N) (nE n₀)) := by
        have hy : (N, η N) ∈ (vals c₁.qv η).exp := vals_mem.mpr ⟨hNm, rfl⟩
        rw [← hηN]; exact .exp_VAR_subst hy (.nodup hηd hy)
      have hqv : QvOk fr bi S c₁.qv η := by
        intro q hq
        have hqm : q.1 ∈ c₁.nm := List.mem_map_of_mem hq
        have hval := hVal hw hm q.1 hqm
        refine ⟨hval, cl_tup hcl _ (hm.val _ hqm), ?_⟩
        simp only [Cs.qv, h1, List.flatMap_cons, Pc.q, List.singleton_append, List.mem_cons] at hq
        rcases hq with rfl | hq
        · refine ⟨τ₀, tyOk_subst ht₀ rfl, by rw [hηN]; exact wt_okExp w₀, ?_⟩
          rw [hηN]; exact (vx_valOf hv.gG hv.gT (wt_vx hv.gT w₀ hg₀) (.num _) hg₀).1 hn₀
        · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
          cases p with
          | c => simp [Pc.q] at hq
          | v y τ' τp X' s' =>
            simp only [Pc.q, List.mem_singleton] at hq; subst hq
            obtain ⟨d1, d2, d3⟩ := h2 _ _ _ _ _ hp
            obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
            have hlm := hm'.len
            have hlb : l'.length = tbs.length := by simpa using congrArg List.length hl'
            have hti : tbs[i].t = τp := by
              have := congrArg (·[i]?) hl'
              simpa [hi, show i < tbs.length by omega, hpi, Pc.ty] using this.symm
            have hyi : η y = ws'[i] := by
              rcases hm'.get i hi (by omega) with ⟨x', _, _, _, _, g1, g2⟩ | ⟨_, _, _, _, g1, _⟩ <;> rw [hpi] at g1 <;> cases g1
              exact g2
            have hwi := wr i (by omega) (by omega)
            rw [hti, ← hyi] at hwi
            exact ⟨_, d1.sub rfl hsN, wt_okExp hwi, (vx_valOf hv.gG hv.gT (wt_vx hv.gT hwi (inT_gt d2)) hval (inT_gt d2)).1 (inT_nm d3)⟩
      obtain ⟨pre, post, hcs⟩ := List.append_of_mem hc₁
      have hpre : ∀ c' ∈ pre, dfC c'.l c₁.l = true ∧ c'.l.length = (nE n₀ :: ws').length := fun c' h' => by
        rw [hcs] at hd
        refine ⟨(List.pairwise_append.mp hd).2.2 c' h' c₁ (.head _), (hlc c' (by rw [hcs]; exact List.mem_append_left _ h')).trans ?_⟩
        cases hs with | tup h _ => exact h
      obtain ⟨r, r1, r2⟩ := cs_call hv.hF (hcs ▸ hx) hI₁ hvv hw hss hm hpre hqv t1 t2 t3 (t4 n (ev_denI hv.hF (hVal hw hm) hI₁.sz hI₁.ins n2)) n2
      refine ⟨r, r1, strip_sameVal (enc_val (enc_sameVal (n3 dT) hsv)) r1.2 ?_⟩
      rw [← sameVal_strip hsv, r2]; simp [strip, stripL]
    · exact (stk_result hv (.ax .refl) h hmr).elim

end

end RuleTr
