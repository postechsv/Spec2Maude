import Spec2MaudeLean.Exec
import Spec2MaudeLean.Maude.Obs

/-!
# Checking the driver on a real module

`driverB` tests the assumptions `DriverShape` of `exec_bisim` on a flattened Maude module;
`driverB_sound` proves that a passed test gives `DriverShape`. `lake exe driver-check` runs it.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

def Attr.isAssoc : Attr → Bool | .assoc => true | _ => false
def Attr.isComm : Attr → Bool | .comm => true | _ => false
def Attr.isIter : Attr → Bool | .iter => true | _ => false
def Attr.isId : Attr → Bool | .id _ | .leftId _ | .rightId _ => true | _ => false
def Attr.isSpecial : Attr → Bool | .special _ => true | _ => false

def noKindB (M : Module) (R : Name) : Bool := !isKind R && M.subsorts.all fun p => !isKind p.1 && !isKind p.2

theorem noKindB_sound {M : Module} {R : Name} (h : noKindB M R = true) : NoKindSub M ∧ isKind R = false := by
  simp only [noKindB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h; exact ⟨h.2, h.1⟩

def plainB (M : Module) (g R : Name) : Bool :=
  let K := kindSet M R 8
  R != "Universal" && kindClosedB M R K && noKindB M R &&
  M.ops.all (fun d =>
    (d.name != g || (d.range == R && !d.attrs.any fun a => a.isAssoc || a.isComm || a.isSpecial)) &&
    (!d.attrs.any Attr.isId || (d.name != g && !K.contains (baseSort (d.domain.headD "")))) &&
    (!d.attrs.any Attr.isIter || (d.name != g && !iterPrefixed d.name g))) &&
  (M.eqs.all fun e => topOp e.lhs != some g) && M.mbs.all (·.appB (· != g))

theorem plainB_sound {M : Module} {g R : Name} (h : plainB M g R = true) : PlainCtor M g R := by
  simp only [plainB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hU, hK⟩, hnk⟩, hop⟩, heq⟩, hmb⟩ := h
  obtain ⟨hnk, hrk⟩ := noKindB_sound hnk
  have own : ∀ d ∈ M.ops, d.name = g → d.range = R ∧
      ∀ a ∈ d.attrs, a.isAssoc = false ∧ a.isComm = false ∧ a.isSpecial = false := by
    intro d hd hn
    have := (hop d hd).1.1
    simp [hn] at this
    exact ⟨this.1, fun a ha => by have := this.2 a ha; tauto⟩
  refine ⟨fun d hd hn => (own d hd hn).1, hU, ?_, ?_, ?_, ?_, ?_, heq, hnk, hrk, fun q hq => ?_⟩
  · intro d hd hn ha; have := ((own d hd hn).2 _ ha).1; simp [Attr.isAssoc] at this
  · intro d hd hn ha; have := ((own d hd hn).2 _ ha).2.1; simp [Attr.isComm] at this
  · rintro d hd hn ⟨hs, ha⟩; have := ((own d hd hn).2 _ ha).2.2; simp [Attr.isSpecial] at this
  · intro d hd e ha
    have h₁ := (hop d hd).1.2
    have hany : d.attrs.any Attr.isId = true := by
      rw [List.any_eq_true]
      rcases ha with ha | ha | ha <;> exact ⟨_, ha, rfl⟩
    simp only [hany, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h₁
    exact ⟨h₁.1, fun hs => h₁.2 (kindClosedB_sound hK hs)⟩
  · intro d hd ha
    have h₁ := (hop d hd).2
    have hany : d.attrs.any Attr.isIter = true := List.any_eq_true.mpr ⟨_, ha, rfl⟩
    simp only [hany, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at h₁
    exact ⟨h₁.1, ne_iterName h₁.2⟩
  · obtain ⟨f, as, ht, hf⟩ := Mb.appB_sound (hmb q hq); exact ⟨f, as, ht, by simpa using hf⟩

end Maude

namespace Goal

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
open Maude

def stepRuleB (exec stepOp rs : Name) (r : Stmt) : Bool :=
  match r.lhs, r.rhs, r.cond with
  | .app e [.var C s], .app e' [.var C2 s'], [.rw (.app f [.var D q]) (.var D2 q')] =>
    decide (C ≠ C2 ∧ e = exec ∧ e' = exec ∧ s = rs ∧ s' = rs ∧ f = stepOp ∧ D = C ∧ q = rs ∧ D2 = C2 ∧ q' = rs)
  | _, _, _ => false

theorem stepRuleB_sound {exec stepOp rs : Name} {r : Stmt} (h : stepRuleB exec stepOp rs r = true) :
    IsStepRule exec stepOp rs r := by
  unfold stepRuleB at h
  split at h
  · rename_i hl hr hc
    obtain ⟨hne, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h
    exact ⟨_, _, hne, hl, hr, hc⟩
  · cases h

/-- The rule leaves the `exec` states: its right-hand side is another plain constructor. -/
def leavesB (M : Module) (exec : Name) (r : Stmt) : Bool :=
  match r.rhs with
  | .app g _ => g != exec && M.ops.any fun d => d.name == g && plainB M g d.range
  | .const g s => g != exec && plainB M g s
  | .var .. => false

theorem leavesB_sound {M : Module} {exec : Name} {r : Stmt} (h : leavesB M exec r = true) :
    ∃ g R' as, g ≠ exec ∧ PlainCtor M g R' ∧ Hd g R' r.rhs as := by
  unfold leavesB at h
  split at h
  · rename_i g as hr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at h
    obtain ⟨hne, d, -, -, hp⟩ := h
    exact ⟨g, d.range, as, hne, plainB_sound hp, .inl hr⟩
  · rename_i g s hr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨g, s, [], h.1, plainB_sound h.2, .inr ⟨hr, rfl⟩⟩
  · cases h

def frozen0 : Attr → Bool | .frozen ns => ns.contains 1 | _ => false

def driverB (M : Module) (exec R stepOp rs : Name) : Bool :=
  plainB M exec R && (M.ops.any fun d => d.name == exec && d.attrs.any frozen0) &&
  (!isKind rs && rs != "Universal") && M.rls.any (stepRuleB exec stepOp rs) &&
  (M.rls.all fun r => topOp r.lhs != some exec || stepRuleB exec stepOp rs r || leavesB M exec r) &&
  (M.rls.all fun r => (topOp r.lhs).isSome) && M.eqs.all fun e => (topOp e.lhs).isSome

theorem driverB_sound {M : Module} {exec R stepOp rs : Name} (h : driverB M exec R stepOp rs = true) :
    DriverShape M exec R stepOp rs := by
  simp only [driverB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hf⟩, hs⟩, hr⟩, ho⟩, hrr⟩, her⟩ := h
  refine ⟨plainB_sound hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hn, a, ha, h₀⟩ := hf
    cases a with
    | frozen ns => exact ⟨ns, ⟨d, hd, by simpa using hn, ha⟩, by simpa [frozen0] using h₀⟩
    | _ => simp [frozen0] at h₀
  · simpa using hs
  · obtain ⟨r, hr, h⟩ := hr; exact ⟨r, hr, stepRuleB_sound h⟩
  · intro r hr ht
    have := ho r hr
    simp only [ht, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at this
    exact this.imp stepRuleB_sound leavesB_sound
  · intro r hr h; have := hrr r hr; simp [h] at this
  · intro e he h; have := her e he; simp [h] at this

end Goal
