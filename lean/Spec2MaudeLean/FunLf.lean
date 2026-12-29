import Spec2MaudeLean.FunCb

/-!
# Selecting the elements with one constructor (step H7 of `PLAN.md`)

Twelve definitions of Wasm 1.0 (`$funcs`, `$funcsxt`, ...) have the same three clauses:

    f([])                       = []
    f([m(p)] ++ xs*)            = [p] ++ f(xs*)
    f([y] ++ xs*)               = f(xs*)          -- otherwise

`LF m vs`: the arguments of the elements of `vs` with the constructor `m`. `lf_sound`, `lf_complete`: `f(vs)` evaluates
to `LF m vs` and to nothing else.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## The clauses -/

/-- `x*`: the list variable `xs`. -/
def xsP (z xs : Id) (t : Typ) : Exp := .iter (.var z) .star [.mk z t (.var xs)]

def clA : Clause := .mk [] ([Exp.list []].map .exp) (.mk (.list []) [])
def clB (f : Id) (p xs z z' : Id) (τp τe : Typ) (y : Id) (m : Mixop) : Clause :=
  .mk [.exp p τp, .exp xs (.iter τe .star)] ([Exp.cat (.list [.inj (.var y []) m (.var p) (some trueqpr)]) (xsP z xs τe)].map .exp) (.mk (.cat (.list [.var p]) (.call f [.exp (xsP z' xs τe)])) [])
def clC (f : Id) (e xs z z' : Id) (τe : Typ) : Clause :=
  .mk [.exp e τe, .exp xs (.iter τe .star)] ([Exp.cat (.list [.var e]) (xsP z xs τe)].map .exp) (.mk (.call f [.exp (xsP z' xs τe)]) [.else_])

def payM (m : Mixop) : Exp → Option Exp
  | .inj _ m' e _ => if m' = m then some e else none
  | _ => none
/-- The arguments of the elements with the constructor `m`. -/
def LF (m : Mixop) (vs : List Exp) : List Exp := vs.filterMap (payM m)

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

/-! ## Annotations of values and patterns -/

theorem trueqpr_step {o : Option QuantPrems} (h : Holds Fresh Bi (.stepQuantprems S trueqpr o)) : o = some trueqpr := by
  cases h with
  | stepQuantprems_guess _ _ _ _ h₂ hl h₃ => cases h₂; obtain rfl := List.length_eq_zero_iff.mp hl.symm; rfl
  | stepQuantprems_ctx h => exact (no_stepPrems_nil h rfl).elim
  | stepQuantprems_ctx_fail h => exact (no_stepPrems_nil h rfl).elim

theorem trueqpr_subst {s : Subst} {qp : QuantPrems} (h : SubstR Fresh (.quantprems s trueqpr qp)) : qp = trueqpr := by
  cases h with
  | quantprems h₁ _ hl _ hl' _ =>
    cases h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    obtain rfl := List.length_eq_zero_iff.mp hl'.symm; rfl

theorem qnf_true [Flag] : QNF Fresh Bi S trueqpr := by
  intro _ qp h h'
  have : ∀ {a b}, Relation.ReflTransGen (fun a b => Holds Fresh Bi (.stepQuantprems S a (some b)) ∨ ∃ s : Subst, SubstR Fresh (.quantprems s a b)) a b → a = trueqpr → b = trueqpr := by
    intro a b h ha
    induction h with
    | refl => exact ha
    | tail _ h ih =>
      subst ih
      rcases h with h | ⟨s, h⟩
      exacts [Option.some.inj (trueqpr_step h), trueqpr_subst h]
  obtain rfl := this h rfl
  cases trueqpr_step h'

/-- The declared variant `y`, whose cases `m` have no premises. -/
def CaseT (y : Id) (m : Mixop) (t : Typ) : Prop :=
  t = .var y [] ∨ ∃ tcs, t = .match_ y [] [.mk [] [] (.variant tcs)] ∧ ∀ t' qp, .mk m (.mk t' qp) ∈ tcs → qp = trueqpr

theorem caseT_step {tcs : List TypCase} (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : ∀ t' qp, .mk m (.mk t' qp) ∈ tcs → qp = trueqpr) (h : CaseT y m t) :
    (Holds Fresh Bi (.stepTyp S t (some t')) → CaseT y m t') ∧ ∀ s : Subst, s.typ = [] → SubstR Fresh (.typ s t t') → CaseT y m t' := by
  rcases h with rfl | ⟨tcs', rfl, h⟩
  · refine ⟨fun h => ?_, fun s hs h => .inl (subst_nul_inv hs h)⟩
    cases h with
    | stepTyp_VAR_apply hl => rw [hy] at hl; cases hl; exact .inr ⟨tcs, rfl, hm⟩
    | stepTyp_VAR_ctx hn => simp at hn
  · refine ⟨fun h' => ?_, fun s hs h' => ?_⟩
    · rcases match_red (.reduceTyp_step h' .reduceTyp_refl) with h1 | ⟨_, h1, -⟩
      · exact .inr ⟨tcs', h1, h⟩
      · cases h1
    · cases h' with
      | typ_MATCH hl _ hl' h₂ =>
        obtain rfl := List.length_eq_zero_iff.mp hl.symm
        obtain ⟨i, rfl, h₃⟩ := one_all2 hl' h₂
        cases h₃ with
        | inst h₁ _ hk₁ _ hk₂ _ h₄ =>
          cases h₁
          obtain rfl := List.length_eq_zero_iff.mp hk₁.symm
          obtain rfl := List.length_eq_zero_iff.mp hk₂.symm
          cases h₄ with
          | deftyp_VARIANT hl h₅ =>
            refine .inr ⟨_, rfl, fun t' qp hc => ?_⟩
            obtain ⟨i, hi, he⟩ := List.getElem_of_mem hc
            have h₆ := h₅ i (by omega) hi
            have hmem := List.getElem_mem (l := tcs') (n := i) (by omega)
            rw [he] at h₆
            generalize tcs'[i]'(by omega) = tc at h₆ hmem
            cases h₆ with
            | typcase h₇ => cases h₇ with
              | typprems _ g₂ _ g₃ _ hl₁ _ hl₂ _ =>
                have := h _ _ hmem
                cases this
                cases g₂; cases g₃
                obtain rfl := List.length_eq_zero_iff.mp hl₁.symm
                obtain rfl := List.length_eq_zero_iff.mp hl₂.symm; rfl

theorem cnf_decl [Flag] {tcs : List TypCase} (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : ∀ t' qp, .mk m (.mk t' qp) ∈ tcs → qp = trueqpr) :
    CNF Fresh Bi S (.var y []) m := by
  intro t₁ h tcs' t' qp e qp' hx hc hs
  have h1 : CaseT y m t₁ := by
    have : ∀ {a b}, TReach Fresh Bi S a b → CaseT y m a → CaseT y m b := by
      intro a b h ha
      induction h with
      | refl => exact ha
      | tail _ h ih => rcases h with h | ⟨s, hs, h⟩; exacts [(caseT_step (Fresh := Fresh) (Bi := Bi) hy hm ih).1 h, (caseT_step (Fresh := Fresh) (Bi := Bi) hy hm ih).2 s hs h]
    exact this h (.inl rfl)
  have h2 : ∀ tcs₂, Holds Fresh Bi (.expandTyp S t₁ (.variant tcs₂)) → ∀ t' qp, .mk m (.mk t' qp) ∈ tcs₂ → qp = trueqpr := by
    intro tcs₂ hx
    rcases h1 with rfl | ⟨tcs₃, rfl, h3⟩
    · rcases expand_case hy (.inl rfl) hx with h | ⟨_, h, -⟩ <;> cases h; exact hm
    · cases hx with
      | expandTyp_def hx => rcases match_red hx with h | ⟨_, h, -⟩ <;> cases h; exact h3
  obtain rfl := h2 _ hx _ _ hc
  obtain rfl := trueqpr_subst hs
  exact qnf_true

theorem wn_val [Flag] : ∀ (n : ℕ) (v : Exp), sizeOf v ≤ n → IsVal v → wn Fresh Bi S v := by
  intro n
  induction n with
  | zero => intro v h; cases v <;> simp at h
  | succ n ih =>
    intro v hn hv
    cases hv with
    | num | bool | text => simp [wn]
    | tup vs h | list vs h =>
      simp only [wn, wnL_iff]; simp at hn
      intro e he; have := List.sizeOf_lt_of_mem he; exact ih e (by omega) (h e he)
    | inj t m qp h => simp at hn; exact ⟨⟨trivial, fun h => (by cases h), fun qp h => by cases h; exact qnf_true⟩, ih _ (by omega) h⟩
    | opt o h => cases o with
      | none => simp [wn]
      | some e => simp only [wn]; simp at hn; exact ih e (by omega) (h e rfl)
    | str t fs hq h =>
      simp only [wn, wnF_iff]
      refine ⟨⟨trivial, fun ⟨f, hf, hn⟩ => by rw [hq f hf] at hn; cases hn⟩, fun f hf => ⟨fun qp h => by rw [hq f hf] at h; cases h; exact qnf_true, ?_⟩⟩
      have h1 := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at hn; exact ih _ (by omega) (h f hf)

/-! ## Every result is `LF m vs` -/

theorem bodyR_var {c w : Exp} (h : BodyR Fresh Bi S x (.var x) c w) : w = c := by cases h; rfl

theorem den_xs {z xs : Id} {t : Typ} {us : List Exp} {w : Exp} (hρ : ∀ w, ρ xs w → w = .list us) (hD : Den Fresh Bi S L ρ (xsP z xs t) w) : w = .list us := by
  cases hD with
  | other h => simp [xsP, known, bodyB, supNe, core] at h
  | star _ h hl hb =>
    cases h with
    | other h => simp [known] at h
    | var h =>
      cases hρ _ h
      refine congrArg _ (List.ext_getElem hl.symm fun i a b => ?_)
      exact bodyR_var (hb i b a)

/-- The value of an argument of a call of `f`. -/
theorem den_call1 {f : Id} {ps : List Param} {τ : Typ} {cls : List Clause} (hx : lookupFun S f = some ⟨ps, τ, cls⟩) (hne : cls ≠ []) {a : Exp} (ha : ∀ w, Den Fresh Bi S L ρ a w → w = .list us)
    (hD : Den Fresh Bi S L ρ (.call f [.exp a]) w) : ∃ vs : List Exp, (∀ v ∈ vs, IsVal v) ∧ vs.map strip = us ∧ ∃ L' ρ', Den Fresh Bi S L' ρ' (.match_ [.exp (.list vs)] cls) w := by
  have key : ∀ vs : List Arg, ([Arg.exp a]).length = vs.length → (∀ i (h₁ : i < [Arg.exp a].length) (h₂ : i < vs.length) e v, [Arg.exp a][i] = .exp e → vs[i] = .exp v → Den Fresh Bi S L ρ e (strip v)) →
      (∀ v, Arg.exp v ∈ vs → IsVal v) → (∀ i (h₁ : i < [Arg.exp a].length) (h₂ : i < vs.length), (∃ e, [Arg.exp a][i] = .exp e) → ∃ v, vs[i] = .exp v) →
      ∃ us' : List Exp, vs = [.exp (.list us')] ∧ (∀ v ∈ us', IsVal v) ∧ us'.map strip = us := by
    intro vs hl h1 h2 h3
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl.symm
    obtain ⟨v, hv⟩ := h3 0 (by simp) (by simp) ⟨a, rfl⟩
    simp only [List.getElem_cons_zero] at hv; subst hv
    have h4 := ha _ (h1 0 (by simp) (by simp) a v rfl rfl)
    obtain ⟨us', rfl, h5⟩ := strip_list_inv h4
    refine ⟨us', rfl, ?_, h5.symm⟩
    cases h2 _ (.head _) with | list _ h => exact h
  cases hD with
  | other h => simp [known] at h
  | callB _ _ _ _ hx' => rw [hx] at hx'; cases hx'; exact absurd rfl hne
  | call hl h1 h2 h3 hx' h =>
    rw [hx] at hx'; cases hx'
    obtain ⟨us', rfl, h4, h5⟩ := key _ hl h1 h2 h3
    exact ⟨us', h4, h5, _, _, h⟩

theorem lf_nil {m : Mixop} : LF m [] = [] := rfl

/-- The variable names of the clauses. -/
structure Names where
  p : Id
  xs : Id
  z : Id
  z' : Id
  e : Id
  ys : Id
  w : Id
  w' : Id

/-- The definition has the three clauses. -/
structure LfOk (S : Store) (f : Id) (ps : List Param) (τ τp τe : Typ) (y : Id) (m : Mixop) (n : Names) : Prop where
  hx : lookupFun S f = some ⟨ps, τ, [clA, clB f n.p n.xs n.z n.z' τp τe y m, clC f n.e n.ys n.w n.w' τe]⟩

theorem itS_xs {z : Id} (w : Exp) : itS (.var z) .star w = match w with | .list us => .list us | _ => junk := by
  unfold itS; cases w <;> simp [okI, okS]

theorem ish_xs {η : Id → Exp} {z xs : Id} {t : Typ} : ish η (xsP z xs t) = (match η xs with | .list us => .list us | _ => junk) := by
  simp only [xsP, ish, ishE, itS_xs]

/-- A pattern `[p] ++ xs*` that matches. -/
theorem cat_match {η : Id → Exp} {a : Exp} {z xs : Id} {t : Typ} {ws : List Exp} (h : ish η (.cat (.list [a]) (xsP z xs t)) = .list ws) :
    ∃ us, η xs = .list us ∧ ws = ish η a :: us := by
  simp only [ish, ishL] at h
  change catS (.list [ish η a]) (ish η (xsP z xs t)) = .list ws at h
  rw [ish_xs] at h
  cases hx : η xs with
  | list us => rw [hx] at h; simp only [catS, Exp.list.injEq] at h; exact ⟨us, rfl, by simpa using h.symm⟩
  | _ => rw [hx] at h; simp [catS, junk] at h

theorem cat_matches {η : Id → Exp} {a : Exp} {z xs : Id} {t : Typ} {us : List Exp} (h : η xs = .list us) :
    ish η (.cat (.list [a]) (xsP z xs t)) = .list (ish η a :: us) := by
  simp only [ish, ishL]
  change catS (.list [ish η a]) (ish η (xsP z xs t)) = _
  rw [ish_xs, h]; rfl

/-- **Every result is `LF m vs`.** -/
theorem lf_sound {f : Id} {ps : List Param} {τ τp τe : Typ} {y : Id} {m : Mixop} {n : Names} {tcs : List TypCase} (h : LfOk S f ps τ τp τe y m n)
    (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : ∀ t' qp, .mk m (.mk t' qp) ∈ tcs → qp = trueqpr) (h1 : n.p ≠ n.xs) (h2 : n.e ≠ n.ys) (h3 : n.z ≠ n.xs) :
    ∀ (k : ℕ) (vs : List Exp), vs.length ≤ k → (∀ v ∈ vs, IsVal v) → ∀ {L ρ w}, Den Fresh Bi S L ρ (.match_ [.exp (.list vs)] [clA, clB f n.p n.xs n.z n.z' τp τe y m, clC f n.e n.ys n.w n.w' τe]) w →
      w = .list (LF m (vs.map strip)) := by
  letI F : Flag := ⟨True⟩
  intro k
  induction k with
  | zero | succ k ih =>
    intro vs hl hv L ρ w hD
    have hd : IsVal (.list vs) := .list _ hv
    have hvd : ∀ w ∈ vs.map strip, isData w = true := by
      intro w hw; obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hw
      rw [← (data_ish shT (isVal_data (hv v hv'))).1]; exact ish_core sh_shT (core_of_data (isVal_data (hv v hv')))
    -- the call for the rest
    have hcall : ∀ {us : List Exp} {a : Exp} {L ρ w}, us.length < vs.length → (∀ w, Den Fresh Bi S L ρ a w → w = .list us) → Den Fresh Bi S L ρ (.call f [.exp a]) w → w = .list (LF m us) := by
      intro us a L ρ w hl' ha hD
      obtain ⟨vs', g1, rfl, _, _, g2⟩ := den_call1 h.hx (by simp) ha hD
      first
        | (exfalso; omega)
        | exact ih vs' (by simp at hl'; omega) g1 g2
    refine cs_sound (F := F) (ws := [.list (vs.map strip)]) (Q := fun w => w = .list (LF m (vs.map strip))) trivial (by simpa [isData, isDataL_iff] using hvd)
      (as := [.list vs]) ⟨by simpa using ⟨core_of_data (isVal_data hd), wn_val _ _ le_rfl hd, (data_ish shT (isVal_data hd)).2⟩, by simpa [strip, stripL_eq] using (data_ish shT (isVal_data hd)).1⟩ ?_ hD
    refine .cons (qs := []) ⟨by simp, by simp [nm], rfl, by simp [pt, ptL, wn, wnL], by simp [pvs, pvsL], by simp [pvs, pvsL], by simp [nom, nomL], by simp [IfE], .inr rfl⟩ (fun η _ hM L ρ _ _ w hD₁ => ?_) fun _ => ?_
    · have : vs = [] := by simpa [MtW, ish, ishL] using hM
      subst this; rw [hD₁.data_eq rfl]; rfl
    refine .cons ⟨by simp [isExpParam], by simpa [nm, Param.name] using h1, rfl, ?_, by simpa [xsP, pvs, pvsL, pvsE] using h1, by simp [xsP, pvs, pvsL, pvsE, nm, Param.name], by simp [xsP, nom, nomL, nomA, nomI, nomE], by simp [IfE], .inr rfl⟩ (fun η hη hM L ρ hr _ w hD => ?_) fun hS => ?_
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨by simp [xsP, pt, ptL, ptE, itP, idB, neI], ⟨⟨⟨⟨trivial, fun h => (by cases h), fun _ h => by cases h; exact qnf_true⟩, trivial⟩, trivial⟩, trivial, ⟨trivial, trivial⟩, trivial⟩⟩
    · have hM : ish η (.cat (.list [.inj (.var y []) m (.var n.p) (some trueqpr)]) (xsP n.z n.xs τe)) = .list (vs.map strip) := by simpa [MtW] using hM
      obtain ⟨us, k1, k2⟩ := cat_match hM
      have hlen : us.length < vs.length := by have := congrArg List.length k2; simp at this; omega
      cases hD with
      | other h => simp [known] at h
      | cat g1 g2 g3 =>
        have e2 := hcall hlen (fun w hD => den_xs (fun w hw => by rw [← k1]; exact hr n.xs (by simp [nm, Param.name]) w hw) hD) g2
        subst e2
        cases g1 with
        | other h => simp [known] at h
        | @list _ ws _ _ hl₁ g1 =>
          obtain ⟨w₁, rfl⟩ := List.length_eq_one_iff.mp hl₁.symm
          have g4 := g1 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at g4
          have e1 := hr n.p (by simp [nm, Param.name]) _ (den_var g4)
          simp only [CatW] at g3
          rw [g3, k2, e1]; simp [LF, payM, ish]
    refine .cons ⟨by simp [isExpParam], by simpa [nm, Param.name] using h2, rfl, ?_, by simpa [xsP, pvs, pvsL, pvsE] using h2, by simp [xsP, pvs, pvsL, pvsE, nm, Param.name], by simp [xsP, nom, nomA, nomI, nomE], by simp [IfE], .inl (by simp)⟩ (fun η hη hM L ρ hr _ w hD => ?_) fun _ => .nil
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨by simp [xsP, pt, ptL, ptE, itP, idB, neI], ⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩, trivial⟩⟩
    · have hM : ish η (.cat (.list [.var n.e]) (xsP n.w n.ys τe)) = .list (vs.map strip) := by simpa [MtW] using hM
      obtain ⟨us, k1, k2⟩ := cat_match hM
      have hlen : us.length < vs.length := by have := congrArg List.length k2; simp at this; omega
      have e2 := hcall hlen (fun w hD => den_xs (fun w hw => by rw [← k1]; exact hr n.ys (by simp [nm, Param.name]) w hw) hD) hD
      have hnone : payM m (η n.e) = none := by
        by_contra hne
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
        rcases hS with hS | ⟨_, _, _, _, _, _, _, hmem, _⟩
        · have h5 : η n.e = strip (vs.head (by rintro rfl; simp at hlen)) := by
            cases vs with
            | nil => simp at hlen
            | cons v vs => simp only [List.map_cons, List.cons.injEq] at k2; exact k2.1.symm
          have h6 : isData (η n.e) = true := hη _
          have h7 : η n.e = .inj dT m u none := by
            rw [h5] at hu ⊢
            generalize vs.head _ = v at hu
            cases v with
            | inj t m' e q => simp only [strip, payM] at hu ⊢; split at hu <;> simp_all
            | opt o => cases o <;> simp [strip, payM] at hu
            | _ => simp [strip, payM] at hu
          have h8 : ∀ w ∈ us, isData w = true := fun w hw => hvd w (by rw [k2]; exact .tail _ hw)
          refine hS (fun x => if x = n.p then u else if x = n.xs then .list us else .bool true) (fun x => ?_) ?_
          · dsimp only
            split
            · rw [h7] at h6; simpa [isData] using h6
            · split
              · simpa [isData, isDataL_iff] using h8
              · rfl
          · simp only [MtW, List.map_cons, List.map_nil, List.cons.injEq, and_true]
            rw [cat_matches (us := us) (by simp [Ne.symm h1]), k2]; simp [ish, h7]
        · simp at hmem
      rw [e2, k2]; simp [LF, ish, hnone]

end

end RuleTr
