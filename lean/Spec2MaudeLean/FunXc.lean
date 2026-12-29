import Spec2MaudeLean.FunXt

/-!
# The test for bodies (step H7 of `PLAN.md`)

`xtC` computes the translation that `XT` allows and compares it with the term of the equation.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

def isNative (R : Rep) (τ : Typ) : Bool := match R.clsOf τ with | .native => true | _ => false
theorem isNative_iff : isNative R τ = true ↔ R.clsOf τ = .native := by unfold isNative; split <;> simp_all
def isOther (R : Rep) (τ : Typ) : Bool := match R.clsOf τ with | .other => true | _ => false
theorem isOther_eq (h : isOther R τ = true) : R.clsOf τ = .other := by unfold isOther at h; split at h <;> simp_all

def findO (O : List VE) (y : Id) (X s : Name) : Option VE := O.find? fun v => v.y == y && v.X == X && v.s == s
theorem findO_mem (h : findO O y X s = some v) : v ∈ O ∧ v.y = y ∧ v.X = X ∧ v.s = s := by
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨List.mem_of_find?_eq_some h, h1.1.1, h1.1.2, h1.2⟩

def structS (R : Rep) (x : Id) : Option (List (Formal.Atom × Typ)) := match R.shape x with | some (.struct fs) => some fs | _ => none
theorem structS_eq (h : structS R x = some fs) : R.shape x = some (.struct fs) := by unfold structS at h; split at h <;> simp_all

/-- The type of the field `a` of a record type. -/
def fieldS (R : Rep) (a : Formal.Atom) : Typ → Option Typ
  | .var x _ => (structS R x).bind fun fs => (fs.find? fun p => decide (p.1 = a)).bind fun p => if isNative R p.2 then none else some p.2
  | _ => none

theorem fieldS_eq (h : fieldS R a τ₀ = some τ) : ∃ (x : Id) (as : List Arg) (fs : List (Formal.Atom × Typ)) (i : ℕ), τ₀ = .var x as ∧ R.shape x = some (.struct fs) ∧ fs[i]? = some (a, τ) ∧ R.clsOf τ ≠ .native := by
  unfold fieldS at h; split at h
  · rename_i x as
    obtain ⟨fs, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    split_ifs at h4 with h5
    cases h4
    obtain ⟨i, hi, h6⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some h3)
    have h7 := List.find?_some h3
    simp only [decide_eq_true_eq] at h7; subst h7
    exact ⟨x, as, fs, i, rfl, structS_eq h1, by rw [List.getElem?_eq_getElem hi, h6], fun h => h5 (isNative_iff.mpr h)⟩
  · cases h
def accC (R : Rep) (O : List VE) : Exp → Term → Option Typ
  | .var y, .var X s => (findO O y X s).map (·.τ)
  | .acc e (.dot .root a), .app "_._" [P, K] => match accC R O e P with
    | some (.var x _) => match structS R x with
      | some fs => match fs.find? fun p => decide (p.1 = a) with
        | some p => if tEq K (qid a) && !isNative R p.2 then some p.2 else none
        | none => none
      | none => none
    | _ => none
  | _, _ => none

theorem accC_sound : ∀ {e P τ}, accC R O e P = some τ → AccT R O τ e P := by
  intro e P
  fun_induction accC R O e P with
  | case1 y X s =>
    intro τ h
    obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h2, rfl, rfl, rfl⟩ := findO_mem h1
    exact .var h2
  | case2 e a P K x as h1 fs h2 p h3 h4 ih =>
    intro τ h; cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
    obtain rfl := (tEq_iff _ _).mp h4.1
    obtain ⟨i, hi, h5⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some h3)
    have h6 := List.find?_some h3
    simp only [decide_eq_true_eq] at h6; subst h6
    refine .dot (i := i) (ih h1) (structS_eq h2) (by rw [List.getElem?_eq_getElem hi, h5]) fun hn => ?_
    rw [isNative_iff.mpr hn] at h4; cases h4.2
  | _ => intro τ h; cases h

/-- The variable of an index. -/
def ixV (R : Rep) (O : List VE) : Exp → Term → Bool
  | .sel (.acc (.var y) (.proj .root m)) 0, .var X s => match findO O y X s with
    | some v => match v.τ with | .var z _ => (match natTyB R 8 z with | some m' => decide (m' = m) | none => false) | _ => false
    | none => false
  | _, _ => false

theorem ixV_sound (h : ixV R O e P = true) : ∃ v ∈ O, ∃ m, IxV R v.τ m ∧ e = .sel (.acc (.var v.y) (.proj .root m)) 0 ∧ P = .var v.X v.s := by
  unfold ixV at h; split at h
  · split at h
    · rename_i v h1
      obtain ⟨h2, rfl, rfl, rfl⟩ := findO_mem h1
      split at h
      · rename_i z as h3
        split at h
        · rename_i m' h4
          simp only [decide_eq_true_eq] at h; subst h
          refine ⟨v, h2, _, fun w t he => ?_, rfl, rfl⟩
          rw [h3] at he
          obtain ⟨t₀, n, h5, h6⟩ := (natTyB_sound h4 _ _ _).mp he
          exact ⟨n, t₀, h5, h6⟩
        · cases h
      · cases h
    · cases h
  · cases h

def ixC (R : Rep) (O : List VE) (i : Exp) (I : Term) : Bool :=
  ixV R O i I || match i, I with
  | .var y, .var X s => (match findO O y X s with | some v => tyB v.τ natT | none => false)
  | .acc e (.idx .root j), .app "#rat" [.app "_[_]" [P, J]] => ixV R O j J && match accC R O e P with
    | some (.iter τ .star) => isNative R τ && alNatB R 8 τ
    | _ => false
  | _, _ => false

theorem ixC_sound (h : ixC R O i I = true) : IxT R O i I := by
  unfold ixC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨v, h1, m, h2, rfl, rfl⟩ := ixV_sound h; exact .var h1 h2
  · split at h
    · split at h
      · rename_i v h1
        obtain ⟨h2, rfl, rfl, rfl⟩ := findO_mem h1
        exact .nat h2 (tyB_eq h)
      · cases h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h0, m, h3, rfl, rfl⟩ := ixV_sound h1
      split at h2
      · rename_i h4
        rw [Bool.and_eq_true] at h2
        exact .rat h0 h3 (accC_sound h4) (isNative_iff.mp h2.1) (alNatB_sound h2.2)
      · cases h2
    · cases h

def bdC (R : Rep) (A : List Id) (O : List VE) (τ : Typ) (e : Exp) (P : Term) : Bool :=
  (match accC R O e P with | some τ' => tyB τ' τ | none => false) || match e, P with
  | .acc e (.idx .root i), .app "_[_]" [P, I] => ixC R O i I && isOther R τ && (match τ with | .var x _ => A.contains x | _ => false) &&
    match accC R O e P with | some (.iter τ' .star) => tyB τ' τ | _ => false
  | _, _ => false

theorem bdC_sound (h : bdC R A O τ e P = true) : BdT R A O τ e P := by
  unfold bdC at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · rename_i h1; rw [tyB_eq h] at h1; exact .acc (accC_sound h1)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      split at h4
      · rename_i h5
        obtain rfl := tyB_eq h4
        refine .idx (accC_sound h5) (isOther_eq h2) ?_ (ixC_sound h1)
        split at h3
        · exact ⟨_, _, rfl, by simpa using h3⟩
        · cases h3
      · cases h4
    · cases h

/-! ## Paths -/

def atSB (v : Ev) (τ : Typ) : Bool := match v.R.clsOf τ with
  | .seq => freeB v.M v.K "__" "seq"
  | .native => freeB v.M v.K "__" "#_"
  | .other => match τ with | .var x _ => v.A.contains x | _ => false

theorem atSB_sound {v : Ev} (hel : ∀ x as w t, x ∈ v.A → Enc v.R .elem (.var x as) w t → Maude.Atom v.M STs v.R.nilT (freeB v.M v.K "__" · = true) t)
    (h : atSB v τ = true) : AtS v.M v.R v.K τ := by
  intro w t he
  unfold atSB at h; split at h
  · rename_i hc
    cases he with
    | elemSeq => exact .app h
    | elemNat h' => rw [hc] at h'; cases h'
    | elemOther h' => rw [hc] at h'; cases h'
  · rename_i hc
    cases he with
    | elemSeq h' => rw [hc] at h'; cases h'
    | elemNat => exact .app h
    | elemOther h' => rw [hc] at h'; cases h'
  · split at h
    · exact hel _ _ _ _ (by simpa using h) he
    · cases h

/-- The Maude term of an index. -/
def ixM (R : Rep) (O : List VE) (i : Exp) : Option Term :=
  let one (j : Exp) : Option Term := match j with
    | .var y | .sel (.acc (.var y) (.proj .root _)) 0 => (O.find? (·.y == y)).map fun v => .var v.X v.s
    | _ => none
  let rec rd : Exp → Option Term
    | .var y => (O.find? (·.y == y)).map fun v => .var v.X v.s
    | .acc e (.dot .root a) => (rd e).map fun P => .app "_._" [P, qid a]
    | _ => none
  (match i with
    | .acc e (.idx .root j) => (rd e).bind fun P => (one j).map fun J => Term.app "#rat" [.app "_[_]" [P, J]]
    | _ => one i).bind fun I => if ixC R O i I then some I else none

theorem ixM_sound (h : ixM R O i = some I) : IxT R O i I := by
  unfold ixM at h
  obtain ⟨J, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with h1
  cases h; exact ixC_sound h1

/-- The type and the Maude term of the part at a path. -/
def rdM (v : Ev) (O : List VE) (Y : Term) (τ₀ : Typ) : Path → Option (Typ × Term)
  | .root => some (τ₀, Y)
  | .dot p a => (rdM v O Y τ₀ p).bind fun q => (fieldS v.R a q.1).map fun τ => (τ, Term.app "_._" [q.2, qid a])
  | .idx p i => (rdM v O Y τ₀ p).bind fun q => match q.1 with
    | .iter τ .star => (ixM v.R O i).bind fun I => if isOther v.R τ && atSB v τ then some (τ, Term.app "_[_]" [q.2, I]) else none
    | _ => none
  | _ => none

section
variable {v : Ev} (hel : ∀ x as w t, x ∈ v.A → Enc v.R .elem (.var x as) w t → Maude.Atom v.M STs v.R.nilT (freeB v.M v.K "__" · = true) t)
include hel

theorem rdM_sound : ∀ {p : Path} {τ : Typ} {P : Term}, rdM v O Y τ₀ p = some (τ, P) → RdT v.M v.R v.K O Y τ₀ p τ P
  | .root, _, _, h => by simp only [rdM, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .root
  | .dot p a, _, _, h => by
    simp only [rdM] at h
    obtain ⟨⟨τ₁, P₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨τ, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    cases h4
    obtain ⟨x, as, fs, i, rfl, h5, h6, h7⟩ := fieldS_eq h3
    exact .dot (rdM_sound h1) h5 h6 h7
  | .idx p i, _, _, h => by
    simp only [rdM] at h
    obtain ⟨⟨τ₁, P₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    split at h2
    · rename_i h0
      simp only at h0; subst h0
      obtain ⟨I, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
      split_ifs at h4 with h5
      cases h4
      rw [Bool.and_eq_true] at h5
      exact .idx (rdM_sound h1) (isOther_eq h5.1) (atSB_sound hel h5.2) (ixM_sound h3)
    · cases h2
  | .the _, _, _, h | .proj .., _, _, h | .slice .., _, _, h => by simp [rdM] at h

/-- The type at the path and the Maude term of the update. -/
def upM (v : Ev) (O : List VE) (Y : Term) (τ₀ : Typ) (b : Bool) : Path → Term → Option (Typ × Term)
  | .root, C => some (τ₀, C)
  | .dot p a, C => (rdM v O Y τ₀ p).bind fun q => (fieldS v.R a q.1).bind fun τ => (upM v O Y τ₀ false p (.app "_[._=_]" [q.2, qid a, C])).bind fun r =>
      if isOther v.R q.1 && atSB v q.1 && tyB r.1 q.1 then some (τ, r.2) else none
  | .idx p i, C => (rdM v O Y τ₀ p).bind fun q => match q.1 with
    | .iter τ .star => (ixM v.R O i).bind fun I => (upM v O Y τ₀ false p (.app "_[_=_]" [q.2, I, elemT v.R τ C])).bind fun r =>
        if atSB v τ && (b || isOther v.R τ) && tyB r.1 q.1 then some (τ, r.2) else none
    | _ => none
  | _, _ => none

theorem upM_sound : ∀ {p : Path} {b : Bool} {C : Term} {τ : Typ} {W : Term}, upM v O Y τ₀ b p C = some (τ, W) → UpT v.M v.R v.K O Y τ₀ b p τ C W
  | .root, _, _, _, _, h => by simp only [upM, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .root
  | .dot p a, _, _, _, _, h => by
    simp only [upM] at h
    obtain ⟨⟨τ₁, P₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨τ, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨⟨τ₂, W₂⟩, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
    split_ifs at h6 with h7
    cases h6
    simp only [Bool.and_eq_true] at h7
    obtain ⟨x, as, fs, i, rfl, g5, g6, g7⟩ := fieldS_eq h3
    obtain rfl := tyB_eq h7.2
    exact .dot (rdM_sound hel h1) g5 g6 g7 (atSB_sound hel h7.1.2) (isOther_eq h7.1.1) (upM_sound h5)
  | .idx p i, _, _, _, _, h => by
    simp only [upM] at h
    obtain ⟨⟨τ₁, P₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    split at h2
    · rename_i h0
      simp only at h0; subst h0
      obtain ⟨I, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨⟨τ₂, W₂⟩, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
      split_ifs at h6 with h7
      cases h6
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h7
      obtain rfl := tyB_eq h7.2
      exact .idx (rdM_sound hel h1) (atSB_sound hel h7.1.1) (h7.1.2.imp id isOther_eq) (ixM_sound h3) (upM_sound h5)
    · cases h2
  | .the _, _, _, _, _, h | .proj .., _, _, _, _, h | .slice .., _, _, _, _, h => by simp [upM] at h

/-! ## Bodies -/

def smB (v : Ev) (x : Id) (op : Name) : Bool :=
  v.B.contains x && v.M.eqs.all (fun q => topOp q.lhs != some op) && v.M.ops.all fun d => d.name != op || !d.attrs.any Attr.isSpecial

def sameCls (R : Rep) (a b : Typ) : Bool := match R.clsOf a, R.clsOf b with | .seq, .seq | .native, .native | .other, .other => true | _, _ => false

def leC (R : Rep) : ℕ → Typ → Typ → Bool
  | 0, a, b => tyB a b
  | n + 1, a, b => tyB a b || match b with
    | .var x _ => (match R.shape x with | some (.syn t) => leC R n a t | _ => false)
    | .iter b .quest => (match a with | .iter a .quest => sameCls R a b && leC R n a b | _ => false)
    | _ => false

omit hel in
theorem leC_sound {R : Rep} : ∀ {n : ℕ} {a b : Typ}, leC R n a b = true → EncLe R a b
  | 0, _, _, h => by rw [leC] at h; obtain rfl := tyB_eq h; exact fun _ _ h => h
  | n + 1, a, b, h => by
    unfold leC at h; rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain rfl := tyB_eq h; exact fun _ _ h => h
    · split at h
      · split at h
        · rename_i hx; exact fun v t he => .syn hx (leC_sound h v t he)
        · cases h
      · split at h
        · rename_i b _ a
          rw [Bool.and_eq_true] at h
          have ih := leC_sound h.2
          have hc := h.1
          intro v t he
          cases he with
          | none => exact .none
          | some he =>
            refine .some ?_
            unfold sameCls at hc
            cases he with
            | elemSeq h1 h2 => rw [h1] at hc; split at hc <;> simp_all; exact .elemSeq ‹_› (ih _ _ h2)
            | elemNat h1 h2 => rw [h1] at hc; split at hc <;> simp_all; exact .elemNat ‹_› (ih _ _ h2)
            | elemOther h1 h2 => rw [h1] at hc; split at hc <;> simp_all; exact .elemOther ‹_› (ih _ _ h2)
        · cases h
      · cases h

/-- The type and the Maude term of a new value. -/
def cvM (R : Rep) (O : List VE) : Exp → Option (Typ × Term)
  | .var y => (O.find? (·.y == y)).bind fun u => (accC R O (.var y) (.var u.X u.s)).map fun τ => (τ, Term.var u.X u.s)
  | .opt (some (.var y)) => (O.find? (·.y == y)).bind fun u => (accC R O (.var y) (.var u.X u.s)).map fun τ => (.iter τ .quest, Term.app "_?" [elemT R τ (.var u.X u.s)])
  | _ => none

omit hel in
theorem cvM_sound {e : Exp} (h : cvM R O e = some (τ, P)) : CvT R O τ e P := by
  unfold cvM at h; split at h
  · obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨τ, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2; exact .acc (accC_sound h1)
  · obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨τ, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2; exact .some (accC_sound h1)
  · cases h

def xtC (v : Ev) (O : List VE) : ℕ → Typ → Exp → Term → Bool
  | 0, _, _, _ => false
  | n + 1, τ, e, P => bdC v.R v.A O τ e P || match e with
    | .upd (.var y) p e₂ => match O.find? (·.y == y) with
      | some w => tyB w.τ τ && match cvM v.R O e₂ with
        | some (τ'', C) => (match upM v O (.var w.X w.s) w.τ true p C with | some (τ', W) => tEq W P && leC v.R 8 τ'' τ' | none => false)
        | none => false
      | none => false
    | .inj (.var z []) m (.tup es) none => match τ, P with
      | .var x [], .app op Ps => match shapeV v.R x, declV v.S x with
        | some cs, some tcs => x == z && smB v x op && tcs.any (fun tc => match tc with | .mk m' (.mk _ (.mk [] [])) => decide (m' = m) | _ => false) &&
          cs.any fun
            | .ctor m' op' _ args true => decide (m' = m) && op' == op && !args.isEmpty && es.length == args.length && es.length == Ps.length &&
              (args.zip (es.zip Ps)).all fun q => xtC v O n q.1 q.2.1 q.2.2
            | _ => false
        | _, _ => false
      | _, _ => false
    | _ => false

theorem xtC_sound (hsem : ∀ x cs, x ∈ v.B → v.R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → SemiOp v.M STs "__" op ∧
      ∀ a ∈ args, ∀ w t, Enc v.R .own a w t → OnlyK v.M STs t) : ∀ {n : ℕ} {τ : Typ} {e : Exp} {P : Term}, xtC v O n τ e P = true → XT v.S v.M v.R v.K v.A O τ e P
  | 0, _, _, _, h => by cases h
  | n + 1, τ, e, P, h => by
    unfold xtC at h; rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact .bd (bdC_sound h)
    · split at h
      · rename_i y p e₂
        split at h
        · rename_i w hw
          have hw1 := List.mem_of_find?_eq_some hw
          have hw2 := List.find?_some hw
          simp only [beq_iff_eq] at hw2; subst hw2
          rw [Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          obtain rfl := tyB_eq h1
          split at h2
          · rename_i τ'' C h3
            split at h2
            · rename_i τ' W h4
              rw [Bool.and_eq_true] at h2
              obtain rfl := (tEq_iff _ _).mp h2.1
              exact .upd hw1 (cvM_sound h3) (leC_sound h2.2) (upM_sound hel h4)
            · cases h2
          · cases h2
        · cases h
      · rename_i z m es
        split at h
        · rename_i x op Ps
          split at h
          · rename_i cs tcs h1 h2
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h
            obtain ⟨tc, h6, h7⟩ := List.any_eq_true.mp h4
            split at h7
            case h_2 => cases h7
            rename_i m' t'
            simp only [decide_eq_true_eq] at h7
            subst h7
            obtain ⟨c, h8, h9⟩ := List.any_eq_true.mp h5
            split at h9
            · rename_i m'' op' srt args
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h9
              obtain ⟨⟨⟨⟨⟨h9, rfl⟩, g1⟩, g2⟩, g3⟩, g4⟩ := h9
              subst h9
              have hsh := shapeV_eq h1
              simp only [smB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h3
              obtain ⟨g5, g6⟩ := hsem _ _ h3.1.1 hsh _ _ _ _ _ h8
              refine .semi hsh h8 h2 h6 ⟨g5, g6, h3.1.2, fun d hd hn => notSpecial ((h3.2 d hd).resolve_left fun h => h hn)⟩ g1 g2 g3 fun i a₁ a₂ a₃ => ?_
              exact xtC_sound hsem (g4 (_, _, _) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))
            · cases h9
          · cases h
        · cases h
      · cases h

end

end RuleTr
