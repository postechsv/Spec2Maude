import Spec2MaudeLean.Goal
import Spec2MaudeLean.Maude.Invariant

/-!
# `check` for the smallest fragment (step 7 of `PLAN.md`)

The first checker with a complete soundness proof (`check_sound : CheckSound check`, no
`sorry`). It covers one kind of IL definition:

* IL: a nullary definition with one clause and no premises whose body is a natural number,
  `def $x = n` (formal IL: `fun_ x [] t [CLAUSE [] [] (NUM n) []]`).
* Maude: an unconditional, non-`owise` equation `eq x = n` with `n` a natural number
  literal (`0`, `s_(0)`, `s_^k(0)`).

In Wasm 1.0/2.0/3.0 this is `$Ki = 1024`. Every other definition gets `defOp = none`
(rejected, with a reason from `reason`). The certificate encodes IL naturals as Maude
literals (`enc`); `relMode` is empty.

What makes the Maude side work for the whole module (`moduleOk`, decided by `Bool`
functions with soundness lemmas): every left-hand side has an operator on top, no equation,
rule or built-in starts at `0`, `s_`, `s_^k`, and no axiom can delete their occurrences
(`PosOk`) or change their `s_`-weight (`MeasureOk`). Then literals are canonical, no rule
applies to them, and different literals are different modulo `A`
(`Maude/Invariant.lean`). The IL side is an inversion of the formal semantics: from
`CALL x` only `MATCH [] WITH [CLAUSE [] [] n]` and then `n` are reachable.
-/

namespace Check

open Formal Maude Goal

/-! ## IL side: `$x = n` evaluates to `n` and nothing else -/

section IL
variable {Fresh : Id → Prop} {Bi : Builtins}

/-- The only clause of `def $x = n`. -/
def cl (n : Nat) : Clause := .mk [] [] (.mk (.num (.nat n)) [])

theorem no_stepExp_num {S : Store} {m : Num} {r} : ¬ Holds Fresh Bi (.stepExp S (.num m) r) := by
  intro h; cases h

theorem no_plain_nil {S l r} (h : Holds Fresh Bi (.stepArgmatchPlain S l r)) (hl : l = []) : False := by
  cases h <;> simp at hl

theorem no_stepArgmatch_nil {S qs l s qs' r} (h : Holds Fresh Bi (.stepArgmatch S qs l s qs' r))
    (hl : l = []) : False := by
  cases h <;> (try simp at hl) <;> exact no_plain_nil (by assumption) hl

theorem no_stepPrems_nil {S l s r} (h : Holds Fresh Bi (.stepPrems S l s r)) (hl : l = []) : False := by
  cases h <;> simp at hl

theorem no_stepClause {S n r} : ¬ Holds Fresh Bi (.stepClause S (cl n) r) := by
  intro h
  generalize hc : cl n = c at h
  cases h with
  | stepClause_CLAUSE_ctx1 hn _ | stepClause_CLAUSE_ctx_fail1 hn _ =>
    simp [cl] at hc; simp [hc.1] at hn
  | stepClause_CLAUSE_ctx2 hn _ | stepClause_CLAUSE_ctx_fail2 hn _ =>
    simp [cl] at hc; simp [hc.2.1] at hn
  | stepClause_CLAUSE_ctx3 h | stepClause_CLAUSE_ctx_fail3 h =>
    simp [cl] at hc; exact no_stepExp_num (hc.2.2.1 ▸ h)
  | stepClause_CLAUSE_ctx4 h _ | stepClause_CLAUSE_ctx_fail4 h =>
    simp [cl] at hc; exact no_stepPrems_nil h hc.2.2.2

theorem substR_expprems_num {s m epr'} (h : SubstR Fresh (.expprems s (.mk (.num m) []) epr')) :
    epr' = .mk (.num m) [] := by
  cases h with
  | expprems h₁ h₂ hl _ =>
    cases h₁
    cases h₂
    simp at hl
    rw [List.length_eq_zero_iff.mp hl.symm]

/-- `MATCH [] WITH [CLAUSE [] [] n]` steps to itself (`MATCH-guess` with no quantifiers) or
to `n` (`MATCH-true`). -/
theorem step_match {S n e'} (h : Holds Fresh Bi (.stepExp S (.match_ [] [cl n]) (some e'))) :
    e' = .match_ [] [cl n] ∨ e' = .num (.nat n) := by
  generalize he : Exp.match_ [] [cl n] = e at h
  cases h <;> simp [cl] at he
  case stepExp_MATCH_match =>
    obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := he
    exact (no_stepArgmatch_nil ‹Holds _ _ (J.stepArgmatch _ _ _ _ _ _)› (by simp)).elim
  case stepExp_MATCH_match_fail =>
    obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := he
    exact (no_stepArgmatch_nil ‹Holds _ _ (J.stepArgmatch _ _ _ _ _ _)› (by simp)).elim
  case stepExp_MATCH_guess hl _ h₃ _ =>
    obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := he
    rw [substR_expprems_num h₃, List.length_eq_zero_iff.mp hl.symm]
    simp
  case stepExp_MATCH_true =>
    obtain ⟨rfl, rfl⟩ := he; simp
  case stepExp_MATCH_ctx1 hn _ =>
    obtain ⟨rfl, rfl⟩ := he; simp at hn
  case stepExp_MATCH_ctx2 k hn h =>
    obtain ⟨rfl, rfl⟩ := he
    match k, hn with
    | 0, hn => cases hn; exact (no_stepClause h).elim

theorem step_call {S x t n e'} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩)
    (h : Holds Fresh Bi (.stepExp S (.call x []) (some e'))) : e' = .match_ [] [cl n] := by
  generalize he : Exp.call x [] = e at h
  cases h <;> simp at he
  case stepExp_CALL_apply h =>
    obtain ⟨rfl, rfl⟩ := he; rw [hl] at h; cases h; rfl
  case stepExp_CALL_builtin =>
    obtain ⟨rfl, rfl⟩ := he; simp_all
  case stepExp_CALL_ctx hn _ =>
    obtain ⟨rfl, rfl⟩ := he; simp at hn

/-- What `CALL x` can reach. -/
def Reach (x : Id) (n : Nat) (e : Exp) : Prop :=
  e = .call x [] ∨ e = .match_ [] [cl n] ∨ e = .num (.nat n)

theorem reach_step {S x t n e e'} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩)
    (h : Holds Fresh Bi (.stepExp S e (some e'))) (hr : Reach x n e) : Reach x n e' := by
  rcases hr with rfl | rfl | rfl
  · exact .inr (.inl (step_call hl h))
  · rcases step_match h with h | h <;> simp [Reach, h]
  · exact (no_stepExp_num h).elim

theorem reach_reduce' {S x t n} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩) {j}
    (h : Holds Fresh Bi j) : ∀ {e w}, j = .reduceExp S e (some w) → Reach x n e → Reach x n w := by
  induction h with
  | reduceExp_refl => intro e w hj hr; cases hj; exact hr
  | reduceExp_step h₁ _ _ ih₂ => intro e w hj hr; cases hj; exact ih₂ rfl (reach_step hl h₁ hr)
  | _ => intro e w hj; cases hj

/-- `$x` evaluates to `n` and only to `n`. -/
theorem callEval_const {S x t n v} (hl : lookupFun S x = some ⟨[], t, [cl n]⟩) :
    CallEval Fresh Bi S x [] v ↔ v = .num (.nat n) := by
  constructor
  · rintro ⟨h, hv⟩
    rcases reach_reduce' hl h rfl (.inl rfl) with rfl | rfl | rfl
    · cases hv
    · cases hv
    · rfl
  · rintro rfl
    exact ⟨.reduceExp_step (.stepExp_CALL_apply hl) (.reduceExp_step .stepExp_MATCH_true .reduceExp_refl),
      .num _⟩

end IL

/-! ## Decided conditions -/

def isOwiseB : Attr → Bool | .owise => true | _ => false
def isCtorB : Attr → Bool | .ctor => true | _ => false
def isSpecialB : Attr → Bool | .special _ => true | _ => false
def isAssocB : Attr → Bool | .assoc => true | _ => false
def isIterB : Attr → Bool | .iter => true | _ => false
def idElem? : Attr → Option Term
  | .id e | .leftId e | .rightId e => some e
  | _ => none

theorem idElem?_of {a : Attr} {e : Term} (h : a = .id e ∨ a = .leftId e ∨ a = .rightId e) :
    idElem? a = some e := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- `def $x = n`: the number `n`. -/
def constNat? : FunDef → Option Nat
  | ⟨[], _, [.mk [] [] (.mk (.num (.nat n)) [])]⟩ => some n
  | _ => none

theorem constNat?_sound {d : FunDef} {n : Nat} (h : constNat? d = some n) : ∃ t, d = ⟨[], t, [cl n]⟩ := by
  unfold constNat? at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

def constOf? : Term → Option (Name × Name)
  | .const c s => some (c, s)
  | _ => none

/-- The number a Maude literal stands for. -/
def natLitOf? : Term → Option Nat
  | .const c s => if c = "0" ∧ s = "Zero" then some 0 else none
  | .app f [.const c s] =>
    if c = "0" ∧ s = "Zero" then
      if f = "s_" then some 1
      else match (f.drop 3).toNat? with
        | some k => if 2 ≤ k ∧ f = iterName "s_" k then some k else none
        | none => none
    else none
  | _ => none

theorem natLitOf?_sound {t : Term} {n : Nat} (h : natLitOf? t = some n) : t = natLit n := by
  unfold natLitOf? at h
  split at h
  · split_ifs at h with hc
    cases h; obtain ⟨rfl, rfl⟩ := hc; rfl
  · split_ifs at h with hc hf
    · cases h; obtain ⟨rfl, rfl⟩ := hc; subst hf; rfl
    · split at h
      · split_ifs at h with hk
        cases h; obtain ⟨rfl, rfl⟩ := hc; obtain ⟨hk, rfl⟩ := hk
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rfl
      · cases h
  · cases h

/-- Neither `s_` nor `s_^k`. -/
def notS (g : Name) : Bool := g != "s_" && !iterPrefixed "s_" g

theorem sWeight_notS {g : Name} (h : notS g = true) : sWeight g = 0 := by
  simp [notS] at h
  exact sWeight_zero h.1 (by simpa using h.2)

/-- `PosOk M g`, decided. -/
def posOkB (M : Module) (g : Name) : Bool :=
  M.ops.all fun d =>
    (d.attrs.all fun a => match idElem? a with
      | some e => d.name != g && allNames (· != g) e
      | none => true) &&
    (!d.attrs.any isIterB || (d.name != g && !iterPrefixed d.name g))

theorem posOkB_sound {M : Module} {g : Name} (h : posOkB M g = true) : PosOk M g where
  idOp d hd e he := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, List.all_eq_true] at hd'
    obtain ⟨a, ha, hae⟩ : ∃ a ∈ d.attrs, idElem? a = some e := by
      rcases he with he | he | he
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
    have := hd'.1 a ha
    rw [hae] at this
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    refine ⟨this.1, cnt_zero (p := (· != g)) ?_ e this.2⟩
    intro x hx; simp at hx; simp [ind, hx]
  iter d hd hi := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd'
    have hany : d.attrs.any isIterB = true := List.any_eq_true.mpr ⟨_, hi, rfl⟩
    rcases hd'.2 with h' | h'
    · simp [hany] at h'
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h'
      exact ⟨h'.1, ne_iterName h'.2⟩

/-- `MeasureOk M sWeight`, decided: only `s_` is `iter`, and no `assoc` or identity operator
(or identity element) mentions `s_`, `s_^k`. -/
def measureOkB (M : Module) : Bool :=
  M.ops.all fun d =>
    (!d.attrs.any isAssocB || notS d.name) &&
    (d.attrs.all fun a => match idElem? a with
      | some e => notS d.name && allNames notS e
      | none => true) &&
    (!d.attrs.any isIterB || d.name == "s_")

theorem measureOkB_sound {M : Module} (h : measureOkB M = true) : MeasureOk M sWeight where
  assoc d hd ha := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd'
    have hany : d.attrs.any isAssocB = true := List.any_eq_true.mpr ⟨_, ha, rfl⟩
    rcases hd'.1.1 with h' | h'
    · simp [hany] at h'
    · exact sWeight_notS h'
  idOp d hd e he := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, List.all_eq_true] at hd'
    obtain ⟨a, ha, hae⟩ : ∃ a ∈ d.attrs, idElem? a = some e := by
      rcases he with he | he | he
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
    have := hd'.1.2 a ha
    rw [hae] at this
    simp only [Bool.and_eq_true] at this
    exact ⟨sWeight_notS this.1, cnt_zero (fun _ hx => sWeight_notS hx) e this.2⟩
  iter d hd hi := by
    have hd' := (List.all_eq_true.mp h) d hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd'
    have hany : d.attrs.any isIterB = true := List.any_eq_true.mpr ⟨_, hi, rfl⟩
    rcases hd'.2 with h' | h'
    · simp [hany] at h'
    · simp only [beq_iff_eq] at h'
      rw [h']
      refine ⟨?_, fun n => ?_⟩
      · rw [sWeight_iter, sWeight_s]
      · rw [sWeight_iter, sWeight_iter, sWeight_s]; omega

/-- Operators at which an equation or a built-in step can start. -/
def eqHeads (M : Module) : List Name :=
  M.eqs.filterMap (topOp ·.lhs) ++
    ((M.ops.filter fun d => d.attrs.any isSpecialB && !d.attrs.any isCtorB).map (·.name))

def rlHeads (M : Module) : List Name := M.rls.filterMap (topOp ·.lhs)

theorem eqHead_mem {M : Module} {g : Name} (h : EqHead M g) : g ∈ eqHeads M := by
  rcases h with ⟨st, hst, hg⟩ | ⟨d, hd, rfl, ⟨hs, hsp⟩, hc⟩
  · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨st, hst, hg⟩)
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩)
    have h1 : d.attrs.any isSpecialB = true := List.any_eq_true.mpr ⟨_, hsp, rfl⟩
    have h2 : d.attrs.any isCtorB = false := by
      cases h' : d.attrs.any isCtorB
      · rfl
      · obtain ⟨a, ha, hac⟩ := List.any_eq_true.mp h'
        cases a <;> simp [isCtorB] at hac
        exact absurd ha hc
    rw [h1, h2]; rfl

theorem rlHead_mem {M : Module} {g : Name} (h : RlHead M g) : g ∈ rlHeads M := by
  obtain ⟨r, hr, hg⟩ := h
  exact List.mem_filterMap.mpr ⟨r, hr, hg⟩

/-- The conditions on the whole module. -/
def moduleOk (M : Module) : Bool :=
  M.eqs.all (fun e => (topOp e.lhs).isSome) && M.rls.all (fun r => (topOp r.lhs).isSome) &&
    (eqHeads M ++ rlHeads M).all (fun g => notNatName g && posOkB M g) && measureOkB M

structure ModuleFacts (M : Module) : Prop where
  eqRooted : ∀ st ∈ M.eqs, topOp st.lhs ≠ none
  rlRooted : ∀ r ∈ M.rls, topOp r.lhs ≠ none
  eqPos : ∀ g, EqHead M g → PosOk M g
  rlPos : ∀ g, RlHead M g → PosOk M g
  eqNat : ∀ g, EqHead M g → notNatName g = true
  rlNat : ∀ g, RlHead M g → notNatName g = true
  measure : MeasureOk M sWeight

theorem moduleOk_sound {M : Module} (h : moduleOk M = true) : ModuleFacts M := by
  simp only [moduleOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨he, hr⟩, hh⟩, hm⟩ := h
  have hg : ∀ g ∈ eqHeads M ++ rlHeads M, notNatName g = true ∧ PosOk M g := fun g hg => by
    have := hh g hg
    exact ⟨this.1, posOkB_sound this.2⟩
  exact {
    eqRooted := fun st hst => by simpa [Option.isSome_iff_ne_none] using he st hst
    rlRooted := fun r hr' => by simpa [Option.isSome_iff_ne_none] using hr r hr'
    eqPos := fun g h => (hg g (List.mem_append_left _ (eqHead_mem h))).2
    rlPos := fun g h => (hg g (List.mem_append_right _ (rlHead_mem h))).2
    eqNat := fun g h => (hg g (List.mem_append_left _ (eqHead_mem h))).1
    rlNat := fun g h => (hg g (List.mem_append_right _ (rlHead_mem h))).1
    measure := measureOkB_sound hm }

/-! ## The checker -/

/-- The Maude equation for `def $x = n`: `eq x = n`, unconditional, not `owise`. -/
def eqForB (x : Id) (n : Nat) (e : Stmt) : Bool :=
  (match constOf? e.lhs with | some (c, _) => c == x | none => false) &&
    e.cond.isEmpty && !e.attrs.any isOwiseB && natLitOf? e.rhs == some n

/-- The Maude constant of an accepted definition. -/
def defEntry (st : Store) (M : Module) (x : Id) : Option (Name × Name) := do
  let d ← lookupFun st x
  let n ← constNat? d
  let e ← M.eqs.find? (eqForB x n)
  constOf? e.lhs

/-- Why a definition is not accepted (for the report; not part of the proof). -/
def reason (st : Store) (M : Module) (x : Id) : String :=
  match lookupFun st x with
  | none => "no definition"
  | some d => match constNat? d with
    | none => "not of the form `def $x = n` (step 7 covers only these)"
    | some n => match M.eqs.find? (eqForB x n) with
      | none => s!"no unconditional Maude equation `eq {x} = {n}`"
      | some _ => "accepted"

def enc (v : Exp) (t : Term) : Prop := ∃ n, v = .num (.nat n) ∧ t = natLit n

def cert (st : Store) (M : Module) : Cert where
  enc := enc
  defOp := defEntry st M
  relMode := fun _ => none
  inputTypes := []

def check (S : IL.Script) (M : Module) : Except String Cert :=
  match FromIL.script S with
  | .error e => .error s!"toFormal: {e}"
  | .ok F =>
    if moduleOk M then .ok (cert (FromIL.storeOf F) M)
    else .error "the Maude module violates the conditions of `moduleOk`"

/-! ## Soundness -/

theorem defEntry_sound {st : Store} {M : Module} {x : Id} {f : Name × Name}
    (h : defEntry st M x = some f) :
    ∃ t n e, lookupFun st x = some ⟨[], t, [cl n]⟩ ∧ e ∈ M.eqs ∧ e.lhs = .const f.1 f.2 ∧
      e.cond = [] ∧ ¬ IsOwise e ∧ e.rhs = natLit n := by
  simp only [defEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, n, hn, e, he, hf⟩ := h
  obtain ⟨t, rfl⟩ := constNat?_sound hn
  have hmem := List.mem_of_find?_eq_some he
  have hb := List.find?_some he
  simp only [eqForB, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨⟨⟨_, hc⟩, ho⟩, hr⟩ := hb
  refine ⟨t, n, e, hd, hmem, ?_, hc, ?_, natLitOf?_sound hr⟩
  · cases hl : e.lhs with
    | const c s => simp only [hl, constOf?, Option.some.injEq] at hf; subst hf; rfl
    | _ => simp [hl, constOf?] at hf
  · intro hio
    have : e.attrs.any isOwiseB = true := List.any_eq_true.mpr ⟨_, hio, rfl⟩
    simp [this] at ho

theorem natLit_subst (σ : Maude.Subst) (n : Nat) : (natLit n).subst σ = natLit n := by
  rcases n with _ | _ | n <;> simp [natLit, Term.subst, Term.substs]

/-- The Maude side of `def $x = n`: `x` has exactly the result `n`. -/
theorem maude_const {st : Store} {M : Module} {E : Engine} (hE : E.Sound M) (hM : ModuleFacts M)
    {e : Stmt} {c s : Name} {n : Nat} (he : e ∈ M.eqs) (hl : e.lhs = .const c s)
    (hc : e.cond = []) (ho : ¬ IsOwise e) (hr : e.rhs = natLit n) (v : Exp) :
    MaudeResults M E (cert st M) (.const c s) v ↔ v = .num (.nat n) := by
  have hcan := natLit_canonical hE hM.eqPos hM.eqRooted hM.eqNat
  have hstep : EqStep M E (.const c s) (natLit n) := by
    have := EqStep.top (E := E) (EqTop.ordinary (σ := []) (σ' := []) he ho
      ⟨fun _ _ _ h => by simp at h, by rw [hl]; exact .refl⟩ (by rw [hc]; exact .nil))
    rwa [hr, natLit_subst] at this
  obtain ⟨t₀, hred, hax⟩ := hE.red_complete (.step hstep (.ax .refl)) (hcan n)
  constructor
  · rintro ⟨t₁, w, tv, hred', hstar, ⟨m, rfl, rfl⟩, hw⟩
    rw [hred] at hred'; cases hred'
    have hw' := natLit_star hM.rlPos hM.rlRooted hM.rlNat (.symm hax) hstar
    subst hw'
    rw [natLit_inj hM.measure (.trans hax hw)]
  · rintro rfl
    exact ⟨t₀, t₀, natLit n, hred, .refl, ⟨n, rfl, rfl⟩, .symm hax⟩

theorem check_sound : CheckSound check := by
  intro S M c hc E O hE _ _
  unfold check at hc
  split at hc
  · cases hc
  · rename_i F hF
    split at hc
    · rename_i hok
      cases hc
      have hM := moduleOk_sound hok
      refine ⟨F, hF, ?_, ?_, ?_⟩
      · exact {
          val := by rintro v t ⟨n, rfl, rfl⟩; exact .num _
          fn := by rintro v t t' ⟨n, rfl, rfl⟩ ⟨m, hm, rfl⟩; cases hm; exact .refl
          inj := by
            rintro v v' t t' ⟨n, rfl, rfl⟩ ⟨m, rfl, rfl⟩ hax
            rw [natLit_inj hM.measure hax]
          canon := by rintro v t ⟨n, rfl, rfl⟩; exact natLit_canonical hE hM.eqPos hM.eqRooted hM.eqNat n
          total := by intro v τ hτ; simp [cert] at hτ }
      · intro x f hf _
        obtain ⟨t, n, e, hl, he, hlhs, hcond, ho, hr⟩ := defEntry_sound hf
        refine ⟨_, hl, by simp, ?_⟩
        rintro vs ts hlen ⟨hlen', _⟩ v
        have hvs : vs = [] := List.length_eq_zero_iff.mp hlen
        subst hvs
        have hts : ts = [] := List.length_eq_zero_iff.mp hlen'.symm
        subst hts
        obtain ⟨c', s'⟩ := f
        rw [show callTerm (c', s') [] = .const c' s' from rfl,
          maude_const hE hM he hlhs hcond ho hr v, List.map_nil, callEval_const hl]
      · intro x m hm; simp [cert] at hm
    · cases hc

end Check
