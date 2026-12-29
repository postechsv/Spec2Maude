import Spec2MaudeLean.RelRules
import Spec2MaudeLean.ExecCheck
import Spec2MaudeLean.DefMaude

/-!
# Checking the request operators of a real module

`reqB` tests the assumptions of `relCorrect_of_rules` about the operator `g` of a relation
(`ReqOp`, `UpSet`, frozen, rooted left-hand sides); `reqB_sound` proves the test correct.
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
open DefMaude

/-! ## Members of `kindSet` are in the kind -/

theorem growKind_same {M : Module} {R : Name} {K : List Name} (h : ∀ s ∈ K, SameKind M R s) :
    ∀ s ∈ growKind M K, SameKind M R s := by
  have key : ∀ (ps : List (Name × Name)), (∀ p ∈ ps, p ∈ M.subsorts) → ∀ K : List Name,
      (∀ s ∈ K, SameKind M R s) → ∀ s ∈ ps.foldl (fun K p =>
        let K := if K.contains p.1 && !K.contains p.2 then p.2 :: K else K
        if K.contains p.2 && !K.contains p.1 then p.1 :: K else K) K, SameKind M R s := by
    intro ps
    induction ps with
    | nil => intro _ K h; exact h
    | cons p ps ih =>
      intro hp K h
      have hpm : (p.1, p.2) ∈ M.subsorts := hp p (by simp)
      simp only [List.foldl_cons]
      refine ih (fun q hq => hp q (by simp [hq])) _ ?_
      have h1 : ∀ s ∈ (if K.contains p.1 && !K.contains p.2 then p.2 :: K else K), SameKind M R s := by
        split
        · rename_i hc
          simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact (h _ hc.1).trans' (.up hpm .refl)
          · exact h s hs
        · exact h
      revert h1
      generalize (if K.contains p.1 && !K.contains p.2 then p.2 :: K else K) = K'
      intro h1
      split
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (h1 _ hc.1).trans' (.down hpm .refl)
        · exact h1 s hs
      · exact h1
  exact key _ (fun _ h => h) K h

theorem kindSet_same {M : Module} {R : Name} : ∀ n, ∀ s ∈ kindSet M R n, SameKind M R s
  | 0 => by intro s hs; simp [kindSet] at hs; subst hs; exact .refl
  | n + 1 => growKind_same (kindSet_same n)

/-! ## The up-closed set of the request sort -/

def growUp (M : Module) (h : Name) (U : List Name) : List Name :=
  let U := M.subsorts.foldl (fun U p => if U.contains p.1 && !U.contains p.2 then p.2 :: U else U) U
  M.ops.foldl (fun U d =>
    if d.name == h && d.domain.any U.contains && !U.contains d.range then d.range :: U else U) U

def upSet (M : Module) (R h : Name) : Nat → List Name
  | 0 => [R]
  | n + 1 => growUp M h (upSet M R h n)

def upSetB (M : Module) (R h : Name) (U : List Name) : Bool :=
  U.contains R && (M.subsorts.all fun p => !U.contains p.1 || U.contains p.2) &&
  M.ops.all fun d => d.name != h || !d.domain.any U.contains || U.contains d.range

theorem upSetB_sound {M : Module} {R h : Name} {U : List Name} (hb : upSetB M R h U = true) :
    UpSet M R h (· ∈ U) := by
  simp only [upSetB, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine ⟨by simpa using h1, fun s s' hs hu => ?_, fun d hd hn s hs hu => ?_⟩
  · have := h2 _ hs; simpa [hu] using this
  · have := h3 d hd
    have hany : d.domain.any U.contains = true := List.any_eq_true.mpr ⟨s, hs, by simpa using hu⟩
    simpa [hn, hany] using this

/-! ## The test -/

def isIdOf (e : Term) : Attr → Bool | .id e' => tEq e' e | _ => false
def idElemsOk (e : Term) : Attr → Bool | .id e' | .leftId e' | .rightId e' => tEq e' e | _ => true

/-- The tests of `reqB` one by one. -/
def reqTests (M : Module) (g R h : Name) (e : Term) (rs : Name) : List (String × Bool) :=
  let K := kindSet M R 8
  let U := upSet M R h 4
  let kindOf := fun (d : OpDecl) => baseSort (d.domain.headD "")
  [("request sort", R != "Universal" && (baseSort R == R && M.subsorts.all fun p => !isKind p.1 && !isKind p.2) && kindClosedB M R K && g != h),
   ("declarations of g", M.ops.all fun d => d.name != g ||
      (d.range == R && d.attrs.all fun a => !(a.isAssoc || a.isComm || a.isSpecial || a.isId))),
   ("iter operators", M.ops.all fun d => !d.attrs.any Attr.isIter ||
      (d.name != g && d.name != h && !iterPrefixed d.name g && !iterPrefixed d.name h)),
   ("no equations", M.eqs.all fun q => topOp q.lhs != some g && topOp q.lhs != some h),
   ("identity", match e with
      | .const c s => K.contains s && (M.eqs.all fun q => topOp q.lhs != some c) &&
          (M.rls.all fun r => topOp r.lhs != some c) &&
          M.ops.all fun d => d.name != c || !d.attrs.any Attr.isSpecial
      | _ => false),
   ("identities of the kind", M.ops.all fun d => !d.attrs.any Attr.isId ||
      !(d.name == h || K.contains (kindOf d)) || (d.name == h && d.attrs.all (idElemsOk e))),
   ("declarations of h", M.ops.all fun d => d.name != h || (d.range != "Universal" &&
      !d.attrs.any Attr.isSpecial && K.contains d.range &&
      d.domain.all fun s => !isKind s && s != "Universal" && K.contains s)),
   ("h is a concatenation", M.ops.any fun d => d.name == h && d.attrs.any Attr.isAssoc &&
      d.attrs.any (isIdOf e) && K.contains (kindOf d)),
   ("rules", M.rls.all fun r => topOp r.lhs != some h && (topOp r.lhs).isSome),
   ("equations rooted", M.eqs.all fun q => (topOp q.lhs).isSome),
   ("memberships", M.mbs.all (·.appB fun f => f != g && f != h)),
   ("frozen", M.ops.any fun d => d.name == g && d.attrs.any Goal.frozen0),
   ("result sort", upSetB M R h U && !U.contains rs && K.contains rs)]

def reqB (M : Module) (g R h : Name) (e : Term) (rs : Name) : Bool := (reqTests M g R h e rs).all (·.2)

theorem isSpecial_any {d : OpDecl} (h : IsSpecial d) : d.attrs.any Attr.isSpecial = true := by
  obtain ⟨_, ha⟩ := h; exact List.any_eq_true.mpr ⟨_, ha, rfl⟩

theorem reqB_sound {M : Module} {g R h : Name} {e : Term} {rs : Name} (hb : reqB M g R h e rs = true) :
    ReqOp M g R h e ∧ Frozen M g 0 ∧ (∀ r ∈ M.rls, topOp r.lhs ≠ none) ∧
      (∀ q ∈ M.eqs, topOp q.lhs ≠ none) ∧ SameKind M rs R ∧
      ∃ U : Name → Prop, UpSet M R h U ∧ ¬ U rs := by
  simp only [reqB, reqTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hU, hbase⟩, hK⟩, hgh⟩, hg, hit, heq, he, hid, hh, hcat, hrl, heqr, hmb, hfr, ⟨hup, hrsU⟩, hrsK⟩ := hb
  simp only [Bool.and_eq_true, List.all_eq_true] at hbase
  simp only [List.all_eq_true] at hg hit heq hid hh hrl heqr hmb
  have same : ∀ s, (kindSet M R 8).contains s = true → SameKind M R s := fun s hs =>
    kindSet_same 8 s (by simpa using hs)
  have anyId : ∀ {d : OpDecl} {e'}, Attr.id e' ∈ d.attrs ∨ Attr.leftId e' ∈ d.attrs ∨ Attr.rightId e' ∈ d.attrs →
      d.attrs.any Attr.isId = true := by
    intro d e' ha; rw [List.any_eq_true]; rcases ha with ha | ha | ha <;> exact ⟨_, ha, rfl⟩
  have gd : ∀ d ∈ M.ops, d.name = g → d.range = R ∧ ∀ a ∈ d.attrs,
      a.isAssoc = false ∧ a.isComm = false ∧ a.isSpecial = false ∧ a.isId = false := by
    intro d hd hn
    have := hg d hd
    simp [hn] at this
    exact ⟨this.1, fun a ha => by have := this.2 a ha; tauto⟩
  have hd' : ∀ d ∈ M.ops, d.name = h → d.range ≠ "Universal" ∧ d.attrs.any Attr.isSpecial = false ∧
      SameKind M R d.range ∧ ∀ s ∈ d.domain, isKind s = false ∧ s ≠ "Universal" ∧ SameKind M R s := by
    intro d hd hn
    have := hh d hd
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true', List.all_eq_true] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    exact ⟨h1, h2, same _ h3, fun s hs => ⟨(h4 s hs).1.1, (h4 s hs).1.2, same _ (h4 s hs).2⟩⟩
  refine ⟨⟨fun d hd hn => (gd d hd hn).1, by simpa using hU, by simpa using hbase.1, fun p hp => by simpa using hbase.2 p hp, ?_, ?_, by simpa using hgh,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hn
    have ha := (gd d hd hn).2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun e' => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · have := (ha _ h).1; simp [Attr.isAssoc] at this
    · have := (ha _ h).2.1; simp [Attr.isComm] at this
    · obtain ⟨_, h⟩ := h; have := (ha _ h).2.2.1; simp [Attr.isSpecial] at this
    all_goals have := (ha _ h).2.2.2; simp [Attr.isId] at this
  · intro d hd ha
    have hany : d.attrs.any Attr.isIter = true := List.any_eq_true.mpr ⟨_, ha, rfl⟩
    have := hit d hd
    simp only [hany, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, this.1.1.2, fun n => ⟨ne_iterName this.1.2 n, ne_iterName this.2 n⟩⟩
  · intro q hq; have := heq q hq; simpa using this
  · intro d hd hn hs; have := (hd' d hd hn).2.1; rw [isSpecial_any hs] at this; cases this
  · split at he
    · rename_i c s
      simp only [Bool.and_eq_true, List.all_eq_true] at he
      refine ⟨c, s, rfl, same _ he.1.1.1, ?_, ?_, ?_⟩
      · intro q hq; simpa using he.1.1.2 q hq
      · intro r hr; simpa using he.1.2 r hr
      · intro d hd hn hs
        have := he.2 d hd
        simp [hn, isSpecial_any hs] at this
    · cases he
  · intro d hd e' ha hor
    have := hid d hd
    have hc : (d.name == h || (kindSet M R 8).contains (baseSort (d.domain.headD ""))) = true := by
      rcases hor with h1 | h1
      · simp [h1]
      · have := kindClosedB_sound hK h1; simp only [List.contains_eq_mem, this, decide_true, Bool.or_true]
    simp only [anyId ha, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    refine ⟨this.1, ?_⟩
    rcases ha with ha | ha | ha <;> exact (tEq_iff _ _).mp (by simpa [idElemsOk] using this.2 _ ha)
  · intro d hd hn
    obtain ⟨h1, -, h2, h3⟩ := hd' d hd hn
    exact ⟨h1, fun s hs => ⟨(h3 s hs).1, (h3 s hs).2.1, (h3 s hs).2.2.symm'.trans' h2⟩⟩
  · rw [List.any_eq_true] at hcat
    obtain ⟨d, hd, hc⟩ := hcat
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
    obtain ⟨⟨⟨hn, a, ha, h1⟩, b, hb', h2⟩, h3⟩ := hc
    refine ⟨d, hd, hn, ?_, ?_, same _ h3⟩
    · cases a <;> simp [Attr.isAssoc] at h1; exact ha
    · cases b <;> simp [isIdOf] at h2
      obtain rfl := (tEq_iff _ _).mp h2; exact hb'
  · intro r hr; have := hrl r hr; simp at this; exact this.1
  · intro q hq; obtain ⟨f, as, ht, hf⟩ := Mb.appB_sound (hmb q hq); exact ⟨f, as, ht, by simpa using hf⟩
  · rw [List.any_eq_true] at hfr
    obtain ⟨d, hd, hc⟩ := hfr
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
    obtain ⟨hn, a, ha, h₀⟩ := hc
    cases a with
    | frozen ns => exact ⟨ns, ⟨d, hd, hn, ha⟩, by simpa [Goal.frozen0] using h₀⟩
    | _ => simp [Goal.frozen0] at h₀
  · intro r hr h0; have := hrl r hr; simp [h0] at this
  · intro q hq h0; have := heqr q hq; simp [h0] at this
  · exact (same _ hrsK).symm'
  · exact ⟨_, upSetB_sound hup, by simpa using hrsU⟩

/-- The concatenation operator and identity of the kind of `R`. -/
def concatOf (M : Module) (R : Name) : Option (Name × Term) :=
  let K := kindSet M R 8
  M.ops.findSome? fun d =>
    if d.attrs.any Attr.isAssoc && K.contains (baseSort (d.domain.headD "")) then
      d.attrs.findSome? fun | .id e => some (d.name, e) | _ => none
    else none

end Maude
