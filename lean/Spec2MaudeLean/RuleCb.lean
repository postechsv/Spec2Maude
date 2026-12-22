import Spec2MaudeLean.RuleCk

/-!
# The checker for the conditions of a rule (step 13 of `PLAN.md`)

`ckCond`: what a Maude condition says; `pureB`, `succB`, `idxB`: the tests for `CondS` and `CondC`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

deriving instance DecidableEq for VK

/-! ## Occurrences -/

def veEq (v w : VE) : Bool := v.y == w.y && tyB v.τ w.τ && v.X == w.X && v.s == w.s && v.k == w.k
theorem veEq_eq {v w : VE} (h : veEq v w = true) : v = w := by
  obtain ⟨⟩ := v; obtain ⟨⟩ := w
  simp only [veEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl, h⟩, rfl⟩, rfl⟩, rfl⟩ := h; rw [tyB_eq h]

def hasVar (O : List Occ) (v : VE) : Bool := O.any fun | .var w => veEq v w | _ => false
theorem hasVar_mem {O : List Occ} {v : VE} (h : hasVar O v = true) : .var v ∈ O := by
  obtain ⟨o, h1, h2⟩ := List.any_eq_true.mp h
  cases o <;> simp at h2
  rw [veEq_eq h2]; exact h1

def varsOf (O : List Occ) : List VE := O.filterMap fun | .var v => some v | _ => none
theorem varsOf_mem {O : List Occ} {v : VE} : v ∈ varsOf O ↔ .var v ∈ O := by
  simp only [varsOf, List.mem_filterMap]
  constructor
  · rintro ⟨o, h1, h2⟩; cases o <;> simp at h2; subst h2; exact h1
  · intro h; exact ⟨_, h, rfl⟩

def findV (O : List Occ) (X s : Name) : Option VE := (varsOf O).find? fun v => v.X == X && v.s == s
theorem findV_mem {O : List Occ} {v : VE} (h : findV O X s = some v) : .var v ∈ O ∧ v.X = X ∧ v.s = s := by
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨varsOf_mem.mp (List.mem_of_find?_eq_some h), h1⟩

def starOf : Typ → Option Typ | .iter t .star => some t | _ => none
theorem starOf_eq (h : starOf τ = some t) : τ = .iter t .star := by unfold starOf at h; split at h <;> simp_all
def isQuest : Typ → Bool | .iter _ .quest => true | _ => false
theorem isQuest_eq (h : isQuest τ = true) : ∃ t, τ = .iter t .quest := by unfold isQuest at h; split at h <;> simp_all

/-! ## Numbers -/

def alNatB (R : Rep) : ℕ → Typ → Bool
  | _, .op (.num .nat) => true
  | n + 1, .var x _ => match shapeS R x with | some t => alNatB R n t | none => false
  | _, _ => false

theorem enc_syn {R : Rep} (hx : R.shape x = some (.syn t)) (h : Enc R .own (.var x as) v u) : Enc R .own t v u := by
  cases h with
  | syn hx' h => rw [hx] at hx'; cases hx'; exact h
  | ctor _ hx' | transp _ hx' | whole _ hx' | natw _ _ hx' | str _ hx' => rw [hx] at hx'; cases hx'

theorem alNatB_sound {R : Rep} : ∀ {n τ}, alNatB R n τ = true → AlNat R τ := by
  intro n
  induction n with
  | zero =>
    intro τ h v t he
    unfold alNatB at h; split at h
    · cases he; exact ⟨_, rfl, rfl⟩
    · rename_i h'; cases h'
    · cases h
  | succ n ih =>
    intro τ h v t he
    unfold alNatB at h; split at h
    · cases he; exact ⟨_, rfl, rfl⟩
    · rename_i h'; cases h'
      split at h
      · rename_i h1; exact ih h _ _ (enc_syn (shapeS_eq h1) he)
      · cases h
    · cases h

/-- The mixop `m` of the numbers of the type `y`. -/
def natTyB (R : Rep) : ℕ → Id → Option Mixop
  | 0, _ => none
  | n + 1, y => match R.shape y with
    | some (.syn (.var y' _)) => natTyB R n y'
    | some (.variant [.transp m (.op (.num .nat))]) => some m
    | _ => none

theorem natTyB_sound {R : Rep} : ∀ {n y m}, natTyB R n y = some m → NatTy R y m := by
  intro n
  induction n with
  | zero => intro y m h; cases h
  | succ n ih =>
    intro y m h as v t
    unfold natTyB at h; split at h
    · rename_i h1
      exact ⟨fun he => (ih h _ _ _).mp (enc_syn h1 he), fun he => .syn h1 ((ih h _ _ _).mpr he)⟩
    · rename_i h1; cases h
      constructor
      · intro he
        cases he with
        | syn hx' | str _ hx' => rw [h1] at hx'; cases hx'
        | ctor _ hx' hc | whole _ hx' hc | natw _ _ hx' hc => rw [h1] at hx'; cases hx'; simp at hc
        | transp _ hx' hc he =>
          rw [h1] at hx'; cases hx'; simp at hc; obtain ⟨rfl, rfl⟩ := hc
          cases he; exact ⟨_, _, rfl, rfl⟩
      · rintro ⟨t₀, n, rfl, rfl⟩
        exact .transp t₀ h1 (.head _) (.nat n)
    · cases h

/-! ## Conditions and premises -/

section
variable {S : Store} {M : Module} {E : Engine} {fr : Id → Prop} {bi : Builtins} {R : Rep} {F : Name → Prop} {T : SrtT}

def ntB (O : List Occ) (L : List Id) (p : Term) (e : Exp) : Bool :=
  match e with
  | .num (.nat n) => tEq p (natLit n)
  | .sel (.acc (.var y) (.proj .root m)) 0 => match p with
    | .var X s => match findV O X s with | some v => v.y == y && v.k == .raw m | none => false
    | _ => false
  | .len (.iter (.var z) .star [.mk z' _ (.var y)]) => match p with
    | .app "size" [.var X s] => match findV O X s with
      | some v => v.y == y && v.k == .own && (starOf v.τ).isSome && z == z' && !L.contains z
      | none => false
    | _ => false
  | _ => false

theorem ntB_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) (hT : srtB M R T = true) {O : List Occ} {L : List Id} {p : Term} {e : Exp}
    (h : ntB O L p e = true) : NT fr bi S M E R O L p e := by
  unfold ntB at h
  split at h
  · rw [(tEq_iff _ _).mp h]; exact .lit O L _
  · split at h
    · split at h
      · rename_i h1
        obtain ⟨h2, rfl, rfl⟩ := findV_mem h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        exact .raw O L h2 h
      · cases h
    · cases h
  · split at h
    · split at h
      · rename_i h1
        obtain ⟨h2, rfl, rfl⟩ := findV_mem h1
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
        obtain ⟨⟨⟨⟨rfl, h3⟩, h4⟩, rfl⟩, h5⟩ := h
        obtain ⟨t, h4⟩ := Option.isSome_iff_exists.mp h4
        exact .len hF hN hT O L h2 h3 (starOf_eq h4) h5
      · cases h
    · cases h
  · cases h

def nnB (nilT : Term) (O : List Occ) (L : List Id) (p : Term) (e : Exp) : Bool :=
  match p, e with
  | .app "_=/=_" [.var X s, q], .cmp (.poly .ne) (.iter (.var z) .star [.mk z' _ (.var y)]) (.list []) =>
    tEq q nilT && match findV O X s with
      | some v => v.y == y && v.k == .own && (starOf v.τ).isSome && z == z' && !L.contains z
      | none => false
  | _, _ => false

def bt1 (nilT : Term) (O : List Occ) (L : List Id) (p : Term) (e : Exp) : Bool :=
  nnB nilT O L p e || match p, e with
  | .app f [a, b], .cmp op c d => ntB O L a c && ntB O L b d &&
    ((f == "_==_" && op == .poly .eq) || (f == "_=/=_" && op == .poly .ne) || (f == "_<_" && op == .num .lt) || (f == "_>=_" && op == .num .ge))
  | _, _ => false

theorem bt1_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) (hT : srtB M R T = true) (hen : EncP M E R) {O : List Occ} {L : List Id} {p : Term} {e : Exp}
    (h : bt1 R.nilT O L p e = true) : BT fr bi S M E R O L p e := by
  unfold bt1 at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · unfold nnB at h; split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h0, h⟩ := h
      obtain rfl := (tEq_iff _ _).mp h0
      split at h
      · rename_i h1
        obtain ⟨h2, rfl, rfl⟩ := findV_mem h1
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
        obtain ⟨⟨⟨⟨rfl, h3⟩, h4⟩, rfl⟩, h5⟩ := h
        obtain ⟨t, h4⟩ := Option.isSome_iff_exists.mp h4
        exact .neNil hF hN O L hen h2 h3 (starOf_eq h4) h5
      · cases h
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h1 := ntB_sound (S := S) (bi := bi) hF hN hT h1
      have h2 := ntB_sound (S := S) (bi := bi) hF hN hT h2
      rcases h3 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact .eqN hN O L h1 h2
      · exact .neN hN O L h1 h2
      · exact .lt hN O L h1 h2
      · exact .ge hN O L h1 h2
    · cases h

def btB (nilT : Term) (O : List Occ) (L : List Id) (p : Term) (e : Exp) : Bool :=
  bt1 nilT O L p e || match p, e with
  | .app "_or_" [a, b], .bin (.bool .or) c d => bt1 nilT O L a c && bt1 nilT O L b d
  | _, _ => false

theorem btB_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) (hT : srtB M R T = true) (hen : EncP M E R) {O : List Occ} {L : List Id} {p : Term} {e : Exp}
    (h : btB R.nilT O L p e = true) : BT fr bi S M E R O L p e := by
  unfold btB at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact bt1_sound hF hN hT hen h
  · split at h
    · rw [Bool.and_eq_true] at h
      exact .or hN O L (bt1_sound hF hN hT hen h.1) (bt1_sound hF hN hT hen h.2)
    · cases h

/-! ## One condition -/

def szC (R : Rep) (O : List Occ) : Cond → Option CK
  | .eq (.app "size" [.var X s]) (.var X' s') => match findV O X s, findV O X' s' with
    | some v, some w => if v.k == .own && (starOf v.τ).isSome && w.k == .own && alNatB R 8 w.τ then some (.sz v.y w.y) else none
    | _, _ => none
  | _ => none

def tcC (O : List Occ) : Cond → Option (Typ × Name)
  | .eq (.app "typecheck" [.var X s, .const ty srt]) t => match findV O X s with
    | some v => if srt == "SpectecType" && tEq t trueT && v.k == .own then some (v.τ, ty) else none
    | none => none
  | _ => none

def optC (O : List Occ) : Cond → Bool
  | .eq (.app "_<=_" [.app "size" [.var X s], u]) t => match findV O X s with
    | some v => tEq u (natLit 1) && tEq t trueT && v.k == .own && isQuest v.τ
    | none => false
  | _ => false

def prC (nilT : Term) (O : List Occ) (L : List Id) (cs : List Exp) : Cond → Option Exp
  | .eq p t => if tEq t trueT then cs.find? (btB nilT O L p) else none
  | _ => none

/-- What a condition says, and the type for which `typecheck` has to be evaluated. -/
def ckCond (R : Rep) (O : List Occ) (L : List Id) (cs : List Exp) (c : Cond) : Option (CK × List (Typ × Name)) :=
  match szC R O c with
  | some k => some (k, [])
  | none => match tcC O c with
    | some p => some (.one, [p])
    | none => if optC O c then some (.one, []) else (prC R.nilT O L cs c).map fun e => (.prem e, [])

theorem ckCond_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) (hT : srtB M R T = true) (hen : EncP M E R) {O : List Occ} {L : List Id} {cs : List Exp}
    {c : Cond} {k : CK} {ts tcs : List (Typ × Name)} (h : ckCond R O L cs c = some (k, ts)) (hs : ∀ p ∈ ts, p ∈ tcs) :
    CdOk fr bi S M E R O L tcs c k ∧ ∀ e, k = .prem e → e ∈ cs := by
  unfold ckCond at h
  split at h
  · rename_i h1; cases h
    unfold szC at h1; split at h1
    · split at h1
      · rename_i h2 h3
        obtain ⟨g1, rfl, rfl⟩ := findV_mem h2
        obtain ⟨g2, rfl, rfl⟩ := findV_mem h3
        split at h1
        · rename_i h4; cases h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h4
          obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h4
          obtain ⟨t, h5⟩ := Option.isSome_iff_exists.mp h5
          exact ⟨.sz hN hT g1 h4 (starOf_eq h5) g2 h6 (alNatB_sound h7), fun _ h => by cases h⟩
        · cases h1
      · cases h1
    · cases h1
  · split at h
    · rename_i h1; cases h
      unfold tcC at h1; split at h1
      · split at h1
        · rename_i h2
          obtain ⟨g1, rfl, rfl⟩ := findV_mem h2
          split at h1
          · rename_i h4; cases h1
            simp only [Bool.and_eq_true, beq_iff_eq] at h4
            obtain ⟨⟨rfl, h5⟩, h6⟩ := h4
            obtain rfl := (tEq_iff _ _).mp h5
            exact ⟨.tc hN g1 h6 (hs _ (.head _)), fun _ h => by cases h⟩
          · cases h1
        · cases h1
      · cases h1
    · split at h
      · rename_i h1; cases h
        unfold optC at h1; split at h1
        · split at h1
          · rename_i h2
            obtain ⟨g1, rfl, rfl⟩ := findV_mem h2
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h1
            obtain rfl := (tEq_iff _ _).mp h3; obtain rfl := (tEq_iff _ _).mp h4
            obtain ⟨t, h6⟩ := isQuest_eq h6
            exact ⟨.opt hN hT g1 h5 h6, fun _ h => by cases h⟩
          · cases h1
        · cases h1
      · obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2
        unfold prC at h1; split at h1
        · split at h1
          · rename_i h2
            obtain rfl := (tEq_iff _ _).mp h2
            exact ⟨.prem hN (btB_sound hF hN hT hen (List.find?_some h1)), fun _ h => by cases h; exact List.mem_of_find?_eq_some h1⟩
          · cases h1
        · cases h1

def ckConds (R : Rep) (O : List Occ) (L : List Id) (cs : List Exp) : List Cond → Option (List CK × List (Typ × Name))
  | [] => some ([], [])
  | c :: cds => match ckCond R O L cs c, ckConds R O L cs cds with
    | some (k, ts), some (ks, us) => some (k :: ks, ts ++ us)
    | _, _ => none

theorem ckConds_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hN : Na M E R F) (hT : srtB M R T = true) (hen : EncP M E R) {O : List Occ} {L : List Id} {cs : List Exp}
    {tcs : List (Typ × Name)} : ∀ {cds : List Cond} {ks : List CK} {ts : List (Typ × Name)}, ckConds R O L cs cds = some (ks, ts) → (∀ p ∈ ts, p ∈ tcs) →
    List.Forall₂ (CdOk fr bi S M E R O L tcs) cds ks ∧ ∀ e, .prem e ∈ ks → e ∈ cs
  | [], _, _, h, _ => by cases h; exact ⟨.nil, by simp⟩
  | c :: cds, _, _, h, hs => by
    unfold ckConds at h; split at h
    · rename_i h1 h2; cases h
      obtain ⟨g1, g2⟩ := ckCond_sound (S := S) (bi := bi) hF hN hT hen h1 fun p hp => hs p (List.mem_append_left _ hp)
      obtain ⟨g3, g4⟩ := ckConds_sound hF hN hT hen h2 fun p hp => hs p (List.mem_append_right _ hp)
      refine ⟨.cons g1 g3, fun e he => ?_⟩
      rcases List.mem_cons.mp he with h | h
      · exact g2 e h.symm
      · exact g4 e h
    · cases h

end

/-! ## The tests on the occurrences -/

/-- The checked environment: the specification, the module, the table of sorts, the kind of the
sequences, the types whose terms are elements, without records, and followed by coercions. -/
structure Ev where
  S : Store
  M : Module
  R : Rep
  T : SrtT
  K : List Name
  A : List Id
  F : List Id
  N : List Id

def Ev.B (v : Ev) : List Id := semis v.M v.R v.K v.A

def Ev.q (v : Ev) : Term → Bool
  | .app f _ => freeB v.M v.K "__" f
  | .const c s => v.K.contains s && !tEq (.const c s) v.R.nilT
  | .var .. => false

def evTests (v : Ev) : List (String × Bool) :=
  [("maOk", maOkB v.M v.R v.T v.K v.A), ("STs", v.K.contains STs), ("nat", natB v.M), ("na", naB v.M v.R.nilT), ("up", subB v.M 8 ST STs),
   ("uniq", uniqB v.S), ("fr", v.F.all (frEntry v.R v.F)), ("co", v.N.all (coEntry v.S v.R v.F v.N))]

def evB (v : Ev) : Bool := (evTests v).all (·.2)

def subOkB (v : Ev) (O₁ : List Occ) (w : VE) (x₁ x₂ : Id) : Bool := hasVar O₁ w && v.N.contains x₂ && subTyB v.S v.R x₁ x₂

def occSB (v : Ev) (qv : List (Id × Typ)) (O₁ O₂ : List Occ) : Bool :=
  decide (O₁.flatMap Occ.iv).Nodup &&
  (qv.all fun q => (varsOf O₁).any fun w => w.y == q.1 && tyB w.τ q.2) &&
  (O₁.all fun | .sub w x₁ x₂ => subOkB v O₁ w x₁ x₂ | .aux _ | .comp .. => false | _ => true) &&
  O₂.all fun | .sub w x₁ x₂ => subOkB v O₁ w x₁ x₂ | .var w => hasVar O₁ w | .aux _ | .comp .. | .wrap .. => false | _ => true

def srtVB (v : Ev) (w : VE) : Bool :=
  !isKind w.s && w.s != "Universal" && subB v.M 8 (match w.k with | .own => v.T.own v.R w.τ | .raw _ => "Nat") w.s

def eqSet (as bs : List (Name × Name)) : Bool := as.all bs.contains && bs.all as.contains
theorem eqSet_iff (h : eqSet as bs = true) (x : Name × Name) : x ∈ as ↔ x ∈ bs := by
  simp only [eqSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact ⟨h.1 x, h.2 x⟩

def rawPB (R : Rep) (cs : List Exp) (w : VE) : Bool :=
  match w.k with
  | .own => true
  | .raw m => match w.τ with
    | .var x _ => (match shapeV R x with | some cs' => cs'.any (fun | .natw k => k == m | _ => false) | none => false) &&
      cs.any fun | .cmp _ (.sel (.acc (.var y) (.proj .root k)) 0) _ => y == w.y && k == m | _ => false
    | _ => false

section
variable {E : Engine} {fr : Id → Prop} {bi : Builtins} {v : Ev} {F : Name → Prop}

theorem ev_sound (h : evB v = true) : maOkB v.M v.R v.T v.K v.A = true ∧ STs ∈ v.K ∧ natB v.M = true ∧ naB v.M v.R.nilT = true ∧
    SubsortStar v.M ST STs ∧ UniqS v.S ∧ FrOk v.R v.F ∧ ImOk v.S v.N (fun τ => frB v.F τ = true) ∧ TabOk v.S v.R v.N := by
  simp only [evB, evTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, subB_sound h5, uniqB_sound h6, frOkB_sound h7, coB_sound h8⟩

theorem subOk_sound (hv : evB v = true) {O₁ : List Occ} {w : VE} (h : subOkB v O₁ w x₁ x₂ = true) :
    .var w ∈ O₁ ∧ CoOk fr bi v.S v.R x₁ x₂ := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := ev_sound hv
  simp only [subOkB, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact ⟨hasVar_mem h.1.1, coOk h1 h2 h3 h.1.2 (subTyB_sound h.2)⟩

theorem occSB_sound (hv : evB v = true) {qv : List (Id × Typ)} {O₁ O₂ : List Occ} (h : occSB v qv O₁ O₂ = true) :
    OccS fr bi v.S v.R qv O₁ O₂ := by
  simp only [occSB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun q hq => ?_, fun w x₁ x₂ hs => ?_, fun o ho => ?_, fun o ho => ?_⟩
  · obtain ⟨w, h5, h6⟩ := List.any_eq_true.mp (h2 q hq)
    simp only [Bool.and_eq_true, beq_iff_eq] at h6
    exact ⟨w, varsOf_mem.mp h5, h6.1, tyB_eq h6.2⟩
  · rcases hs with hs | hs
    · exact subOk_sound hv (h3 _ hs)
    · exact subOk_sound hv (h4 _ hs)
  · have := h3 o ho; cases o <;> simp at this ⊢
  · have := h4 o ho; cases o <;> simp at this ⊢; exact hasVar_mem this

theorem srtVB_sound {w : VE} (h : srtVB v w = true) : SrtV v.M v.R v.T w := by
  simp only [srtVB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, subB_sound h.2⟩

theorem rawPB_sound {R : Rep} {cs : List Exp} {w : VE} (h : rawPB R cs w = true) : RawP R cs w := by
  intro m hk
  simp only [rawPB, hk] at h
  split at h
  · rename_i h1
    rw [Bool.and_eq_true] at h
    obtain ⟨h2, h3⟩ := h
    split at h2
    · rename_i h4
      obtain ⟨c, h5, h6⟩ := List.any_eq_true.mp h2
      obtain ⟨e, h7, h8⟩ := List.any_eq_true.mp h3
      cases c <;> simp at h6
      subst h6
      split at h8
      · simp at h8; obtain ⟨rfl, rfl⟩ := h8
        exact ⟨_, _, _, h1, shapeV_eq h4, h5, _, _, h7⟩
      · cases h8
    · cases h2
  · cases h

/-! ## Rules whose conditions bind no variables -/

def szOf (y n : Id) : CK → Bool | .sz a b => a == y && b == n | _ => false
theorem szOf_mem {ks : List CK} (h : ks.any (szOf y n) = true) : .sz y n ∈ ks := by
  obtain ⟨k, h1, h2⟩ := List.any_eq_true.mp h
  cases k <;> simp [szOf] at h2
  obtain ⟨rfl, rfl⟩ := h2; exact h1
def lenOf (y n : Id) : Occ → Bool | .len a b => a == y && b == n | _ => false
theorem lenOf_mem {O : List Occ} (h : O.any (lenOf y n) = true) : .len y n ∈ O := by
  obtain ⟨k, h1, h2⟩ := List.any_eq_true.mp h
  cases k <;> simp [lenOf] at h2
  obtain ⟨rfl, rfl⟩ := h2; exact h1

/-- The tests shared by the three kinds of rules. -/
def sigB (v : Ev) (cs : List Exp) (O₁ : List Occ) (lt : Term) : Bool :=
  decide (O₁.flatMap Occ.mv).Nodup && eqSet (O₁.flatMap Occ.mv) lt.vars && ((varsOf O₁).all (rawPB v.R cs)) && (varsOf O₁).all (srtVB v)

def pureB (v : Ev) (qv : List (Id × Typ)) (cs : List Exp) (O₁ O₂ : List Occ) (lt : Term) (cond : List Cond) : Option (List (Typ × Name)) :=
  match ckConds v.R O₁ (qv.map (·.1)) cs cond with
  | some (ks, ts) =>
    if occSB v qv O₁ O₂ && sigB v cs O₁ lt && ((O₁ ++ O₂).all fun | .len y n => ks.any (szOf y n) | _ => true) &&
      (cs.all fun e => ks.any fun | .prem e' => exB e' e | _ => false) && (ks.all fun | .sz y n => O₁.any (lenOf y n) | _ => true)
    then some ts else none
  | none => none

theorem pureB_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hv : evB v = true) (hR : RepWF v.R) (hN : Na v.M E v.R F) (hT : srtB v.M v.R v.T = true) (hen : EncP v.M E v.R)
    {qv : List (Id × Typ)} {cs : List Exp} {O₁ O₂ : List Occ} {lt P' : Term} {cond : List Cond} {ts : List (Typ × Name)}
    (h : pureB v qv cs O₁ O₂ lt cond = some ts) :
    CondS v.S v.M E fr bi v.R qv cs lt P' P' O₁ O₂ cond ∧
      ((∀ p ∈ ts, TcOk fr bi v.S v.M E v.R p.1 p.2) → CondC v.S v.M E fr bi v.R (qv.map (·.1)) cs lt P' P' O₁ O₂ [] cond) := by
  unfold pureB at h; split at h
  · rename_i ks ts' h1
    split at h
    · rename_i h2; cases h
      simp only [Bool.and_eq_true, sigB, decide_eq_true_eq, List.all_eq_true] at h2
      obtain ⟨⟨⟨⟨h2, ⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h2
      obtain ⟨g1, g2⟩ := ckConds_sound (S := v.S) (bi := bi) hF hN hT hen h1 fun p hp => hp
      have g3 := occSB_sound (fr := fr) (bi := bi) hv h2
      refine ⟨pure_sound g3 g1 (fun y n hl => szOf_mem (h7 _ (List.mem_append.mpr hl))) (fun e he => ?_), fun htc => ?_⟩
      · obtain ⟨k, k1, k2⟩ := List.any_eq_true.mp (h8 e he)
        cases k <;> simp at k2
        rw [← exB_eq k2]; exact k1
      · exact pure_complete hR hN hT g3 g1 h3 (eqSet_iff h4) (fun y n hs => lenOf_mem (h9 _ hs)) g2
          (fun w hw => rawPB_sound (h5 _ (varsOf_mem.mpr hw))) (fun w hw => srtVB_sound (h6 _ (varsOf_mem.mpr hw))) htc
    · cases h
  · cases h

/-! ## `l + 1` -/

def succB (v : Ev) (qv : List (Id × Typ)) (cs : List Exp) (O₁ O₂ : List Occ) (lt : Term) (cond : List Cond) : Bool :=
  match cond with
  | [.match_ (.var X s) (.app f [.var Xa sa, u]), .eq (.app g [.var X' s', u']) (.var Xa' sa')] =>
    match findV O₂ X s, O₁.findSome? (fun | .aux a => some a | _ => none) with
    | some l, some a => match l.τ, a.e with
      | .var y [], .bin _ (.sel (.acc _ (.proj _ m)) _) _ =>
        f == "sd" && g == "_+_" && X == X' && s == s' && Xa == a.X && sa == a.s && Xa' == a.X && sa' == a.s && tEq u (natLit 1) && tEq u' (natLit 1) &&
        cs.isEmpty && decide (O₁.flatMap Occ.iv).Nodup && !(O₁.flatMap Occ.iv).contains l.y &&
        (qv.all fun q => (l.y == q.1 && tyB l.τ q.2) || (varsOf O₁).any fun w => w.y == q.1 && tyB w.τ q.2) && l.k == .own &&
        natTyB v.R 8 y == some m && exB a.e (succE l.y m) && (O₁.any fun | .wrap y' m' P => y' == y && m' == m && tEq P (.var a.X a.s) | _ => false) &&
        !lt.vars.contains (l.X, l.s) && l.s == "Nat" &&
        (O₁.all fun
          | .var w => w.k == .own | .aux b => b.X == a.X && b.s == a.s && exB b.e a.e | .wrap .. => true | .sub w x₁ x₂ => subOkB v O₁ w x₁ x₂ | _ => false) &&
        (O₂.all fun | .var w => veEq w l || hasVar O₁ w | .sub w x₁ x₂ => subOkB v O₁ w x₁ x₂ | _ => false) &&
        sigB v cs O₁ lt && !isKind a.s && a.s != "Universal" && subB v.M 8 "Nat" a.s
      | _, _ => false
    | _, _ => false
  | _ => false

theorem succB_sound (hv : evB v = true) (hN : Na v.M E v.R F) (hT : srtB v.M v.R v.T = true)
    {qv : List (Id × Typ)} {cs : List Exp} {O₁ O₂ : List Occ} {lt P' : Term} {cond : List Cond}
    (h : succB v qv cs O₁ O₂ lt cond = true) :
    CondS v.S v.M E fr bi v.R qv cs lt P' P' O₁ O₂ cond ∧ CondC v.S v.M E fr bi v.R (qv.map (·.1)) cs lt P' P' O₁ O₂ O₂ cond := by
  unfold succB at h
  split at h
  · split at h
    · rename_i l a hl ha
      split at h
      · rename_i y _ _ _ m _ _ hτ he
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, sigB, bne_iff_ne] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, k1⟩, k2⟩, rfl⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩,
          k13⟩, ⟨⟨k14, k15⟩, k16⟩, k17⟩, k18⟩, k19⟩, k20⟩ := h
        obtain ⟨hl', rfl, rfl⟩ := findV_mem hl
        obtain rfl := (tEq_iff _ _).mp k1; obtain rfl := (tEq_iff _ _).mp k2
        have ha' : .aux a ∈ O₁ := by
          obtain ⟨o, h1, h2⟩ := List.exists_of_findSome?_eq_some ha
          cases o <;> simp at h2; subst h2; exact h1
        have hS : SuccS fr bi v.S v.M v.R qv lt O₁ O₂ l y m a := by
          refine ⟨k3, k4, fun q hq => ?_, k6, hτ, natTyB_sound k7, exB_eq k8, ?_, ha', eqSet_iff k15, k10, k11, fun o ho => ?_, fun o ho => ?_⟩
          · have := List.all_eq_true.mp k5 q hq
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at this
            rcases this with ⟨h1, h2⟩ | ⟨w, h1, h2, h3⟩
            · exact .inl (Prod.ext h1.symm (tyB_eq h2).symm)
            · exact .inr ⟨w, varsOf_mem.mp h1, h2, tyB_eq h3⟩
          · obtain ⟨o, h1, h2⟩ := List.any_eq_true.mp k9
            cases o <;> simp at h2
            obtain ⟨⟨rfl, rfl⟩, h3⟩ := h2; rw [(tEq_iff _ _).mp h3] at h1; exact h1
          · have := List.all_eq_true.mp k12 o ho
            cases o with
            | var => simpa using this
            | aux b =>
              simp only [Bool.and_eq_true, beq_iff_eq] at this
              obtain ⟨⟨h1, h2⟩, h3⟩ := this
              have h3 := exB_eq h3
              cases a; cases b; simp_all
            | wrap => trivial
            | sub w => exact subOk_sound hv this
            | len | comp => cases this
          · have := List.all_eq_true.mp k13 o ho
            cases o with
            | var => simp only [Bool.or_eq_true] at this; exact this.imp veEq_eq hasVar_mem
            | sub w => exact subOk_sound hv this
            | aux | wrap | len | comp => cases this
        exact ⟨succ_sound hN hS, succ_complete hN hT hS hl' k14 (fun w hw => srtVB_sound (List.all_eq_true.mp k17 _ (varsOf_mem.mpr hw))) ⟨k18, k19, subB_sound k20⟩⟩
      · cases h
    · cases h
  · cases h

/-! ## `f(l*[i])` -/

/-- The case `f(t)` of the type `x`. -/
def oneCase (f : Name) (t : Typ) : Case → Bool | .ctor _ g _ [u] false => g == f && tyB u t | _ => false

theorem oneCase_enc {R : Rep} {cs : List Case} (hx : R.shape x = some (.variant cs)) (h : cs.any (oneCase f t) = true) :
    ∃ m, ∀ v u, Enc R .own t v u → Enc R .own (.var x []) (.inj (.var x []) m v (some trueqpr)) (.app f [u]) := by
  obtain ⟨c, h1, h2⟩ := List.any_eq_true.mp h
  unfold oneCase at h2; split at h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨rfl, h2⟩ := h2; obtain rfl := tyB_eq h2
    refine ⟨_, fun v u he => .ctor (es := [v]) (ts := [u]) _ hx h1 (.inr ⟨rfl, rfl⟩) rfl rfl fun i a b c => ?_⟩
    obtain rfl : i = 0 := by simp at a; exact a
    exact he
  · cases h2

/-- The premise and the result of the IL rule. -/
def ltParts : List Exp → Option (Id × Typ)
  | [.cmp _ _ (.len (.iter (.var z) _ [.mk _ t _]))] => some (z, t)
  | _ => none
def compParts : List Occ → Option (Typ × Exp × Name × Name × Id × Typ)
  | [.comp τ e X s] => match e with
    | .acc (.iter (.var z) _ [.mk _ t _]) _ => some (τ, e, X, s, z, t)
    | _ => none
  | _ => none
theorem compParts_eq (h : compParts O = some (τ, e, X, s, z, t)) : O = [.comp τ e X s] := by
  unfold compParts at h; split at h
  · split at h <;> cases h; rfl
  · cases h

def idxB (v : Ev) (τ' : Typ) (qv : List (Id × Typ)) (cs : List Exp) (O₁ O₂ : List Occ) (lt rt P' : Term) (cond : List Cond) : Bool :=
  match cond with
  | [.eq (.app lo [.var Xi si, .app sz [.var Xl sl]]) tt, .match_ (.var X s) (.app f [.app rat [.app ix [.var Xl' sl', .var Xi' si']]])] =>
    match findV O₁ Xl sl, findV O₁ Xi si, ltParts cs, compParts O₂, τ' with
    | some l, some i, some (z, t₁), some (τc, e, K, sK, z', t₂), .iter (.var xr []) .star => match starOf l.τ, i.k, shapeV v.R xr, cs with
      | some t, .raw m, some cs', [c] =>
        lo == "_<_" && sz == "size" && rat == "#rat" && ix == "_[_]" && tEq tt trueT && Xl' == l.X && sl' == l.s && Xi' == i.X && si' == i.s &&
        tEq rt (.var X s) && tEq P' (.app f [.var K sK]) && exB c (ltE z t₁ l.y i.y m) && exB e (idxE z' t₂ l.y i.y m) && tyB τc t &&
        occSB v qv O₁ [] && (O₁.all fun | .len .. | .wrap .. => false | _ => true) && l.k == .own &&
        !(qv.map (·.1)).contains z && !(qv.map (·.1)).contains z' && v.R.clsOf t == .native &&
        (match t with | .var y _ => (natTyB v.R 8 y).isSome | _ => false) && cs'.any (oneCase f t) && !lt.vars.contains (X, s) &&
        sigB v cs O₁ lt && !isKind s && s != "Universal" && subB v.M 8 (v.T.own v.R (.var xr [])) s
      | _, _, _, _ => false
    | _, _, _, _, _ => false
  | _ => false

theorem idxB_sound (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) (hv : evB v = true) (hR : RepWF v.R) (hN : Na v.M E v.R F) (hT : srtB v.M v.R v.T = true) (hen : EncP v.M E v.R)
    {qv : List (Id × Typ)} {cs : List Exp} {O₁ O₂ : List Occ} {lt rt P' : Term} {cond : List Cond}
    (h : idxB v τ' qv cs O₁ O₂ lt rt P' cond = true) :
    CondS v.S v.M E fr bi v.R qv cs lt rt P' O₁ O₂ cond ∧ CondC v.S v.M E fr bi v.R (qv.map (·.1)) cs lt rt P' O₁ O₂ [] cond := by
  unfold idxB at h
  split at h
  on_goal 1 => rename_i lo Xi si sz Xl sl tt X s f rat ix Xl' sl' Xi' si'
  · split at h
    · rename_i l i z t₁ τc e K sK z' t₂ xr hl hi _ hc
      split at h
      · rename_i t m cs' c ht hk hx _
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, bne_iff_ne] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, k1⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩, k15⟩,
          k16⟩, k17⟩, k18⟩, k19⟩ := h
        obtain ⟨hl', rfl, rfl⟩ := findV_mem hl
        obtain ⟨hi', rfl, rfl⟩ := findV_mem hi
        obtain rfl := (tEq_iff _ _).mp k1; obtain rfl := (tEq_iff _ _).mp k2; obtain rfl := (tEq_iff _ _).mp k3
        obtain rfl := exB_eq k4; obtain rfl := exB_eq k5; obtain rfl := tyB_eq k6
        obtain rfl := compParts_eq hc
        obtain ⟨m', hen'⟩ := oneCase_enc (shapeV_eq hx) k14
        have g3 := occSB_sound (fr := fr) (bi := bi) hv k7
        have hS : IdxS fr bi v.S v.M E v.R qv lt O₁ l i m τc z z' X s f := by
          refine ⟨g3, fun y n h => ?_, fun y n P h => ?_, hl', hi', k9, hk, starOf_eq ht, k10, k11, k12, fun w u he => ?_, fun w u he => hen.canon (hen' _ _ he),
            ?_, k15⟩
          · have := List.all_eq_true.mp k8 _ h; cases this
          · have := List.all_eq_true.mp k8 _ h; cases this
          · split at k13
            · obtain ⟨m, h1⟩ := Option.isSome_iff_exists.mp k13
              obtain ⟨_, k, -, h2⟩ := (natTyB_sound h1 _ _ _).mp he; exact ⟨k, h2⟩
            · cases k13
          · simp only [sigB, Bool.and_eq_true] at k16; exact eqSet_iff k16.1.1.2
        simp only [sigB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at k16
        obtain ⟨⟨⟨k16, k20⟩, k21⟩, k22⟩ := k16
        exact ⟨idx_sound hF hN hT hS, idx_complete hF hR hN hT hS k16 (fun w hw => rawPB_sound (k21 _ (varsOf_mem.mpr hw)))
          (fun w hw => srtVB_sound (k22 _ (varsOf_mem.mpr hw))) ⟨k17, k18⟩ fun w u he => .up (enc_sort hT (hen' _ _ he)).1 (subB_sound k19)⟩
      · cases h
    · cases h
  · cases h

end

end RuleTr
