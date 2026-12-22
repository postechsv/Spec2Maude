import Spec2MaudeLean.RuleEq

/-!
# The checker for `Tr` (step 13 of `PLAN.md`)

`ckT`, `ckS` compare an IL expression with the Maude term that the translator produced, and
return what occurs in them; `ck_sound`: then `Tr` holds.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- What the checker knows: the specification, the table, the IL variables of the rule, and the
tests for the elements of sequences. -/
structure CkE where
  S : Store
  R : Rep
  /-- The IL variables of the rule and their types. -/
  qv : List (Id × Typ)
  L : List Id
  q : Term → Bool
  a : Id → Bool
  b : Id → Bool

def CkE.Q (c : CkE) : TrP := ⟨fun P => c.q P = true, fun x => c.a x = true, fun x => c.b x = true⟩

/-! ## Single cases -/

def natwOf : List Case → Option Mixop
  | [] => none
  | .natw m :: _ => some m
  | _ :: cs => natwOf cs

theorem natwOf_mem : ∀ {cs m}, natwOf cs = some m → Case.natw m ∈ cs
  | .natw _ :: _, _, h => by simp [natwOf] at h; simp [h]
  | .ctor .. :: cs, _, h | .transp .. :: cs, _, h | .whole .. :: cs, _, h => by
    simp only [natwOf] at h; exact .tail _ (natwOf_mem h)

def rawOk (m : Mixop) : Case → Bool
  | .natw k => k == m
  | .ctor _ op _ _ _ => op != "#_"
  | _ => false

/-- A variable, at the type that the rule declares (an alias of it is unfolded by `ckT`). -/
def ckVar (c : CkE) (τ : Typ) : Exp → Term → Option (List Occ)
  | .var y, .var X s => if c.qv.any fun q => q.1 == y && tyB τ q.2 then some [.var ⟨y, τ, X, s, .own⟩] else none
  | _, _ => none

def ckRaw (c : CkE) (τ : Typ) (e : Exp) (P : Term) : Option (List Occ) :=
  match τ, e, P with
  | .var x as, .var y, .app "#_" [.var X s] => match shapeV c.R x with
    | some cs => match natwOf cs with
      | some m => if c.a x && cs.all (rawOk m) then some [.var ⟨y, .var x as, X, s, .raw m⟩] else none
      | none => none
    | none => none
  | _, _, _ => none

def ckNat (τ : Typ) (e : Exp) (P : Term) : Option (List Occ) :=
  match τ, e with
  | .op (.num .nat), .num (.nat n) => if tEq P (natLit n) then some [] else none
  | .op (.num .nat), .bin o a b => match P with | .var X s => some [.aux ⟨.bin o a b, X, s⟩] | _ => none
  | _, _ => none

def ckAcc (τ : Typ) (e : Exp) (P : Term) : Option (List Occ) :=
  match e, P with
  | .acc e₁ p, .var X s => some [.comp τ (.acc e₁ p) X s]
  | _, _ => none

def ckOpt (c : CkE) (τ : Typ) (e : Exp) (P : Term) : Option (List Occ) :=
  match τ, e, P with
  | .iter t .quest, .iter (.var z) .quest [.mk z' _ (.var y)], .var X s =>
    if z == z' && !c.L.contains z then some [.var ⟨y, .iter t .quest, X, s, .own⟩] else none
  | _, _, _ => none

/-! ## Components of a case -/

def bindEq (b : Id) : TypBind → Bool | .mk x _ => x == b

/-- The type of the component `i`. -/
def compTy (S : Store) (tbs : List TypBind) (es : List Exp) (i : ℕ) : Option Typ :=
  match tbs[i]? with
  | some (.mk _ τ) => if tyOkB S 8 τ then some τ else match i, τ with
    | j + 1, .var x [.exp (.var b)] => match tbs[j]?, es[j]?, lookupTyp S x with
      | some (.mk b' (.var y [])), some (.inj (.var y' []) m (.tup []) none), some ⟨[.exp _ (.var y'' [])], _⟩ =>
        match declV S y with
        | some tcs => if b == b' && y == y' && y == y'' && !(tbs.take j).any (bindEq b) && tcs.any (nulCase m) then
            some (.var x [.exp (.inj (.var y []) m (.tup []) none)]) else none
        | none => none
      | _, _, _ => none
    | _, _ => none
  | none => none

theorem compTy_sound {tbs : List TypBind} {es : List Exp} (h : compTy S tbs es i = some τ) : Comp S tbs es i τ := by
  unfold compTy at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2; cases h; exact .ind h1 (tyOkB_sound h2)
    split at h
    · split at h
      · rename_i h2 h3 h4
        split at h
        · rename_i h5
          split at h
          · rename_i h6
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h6
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h6⟩, h7⟩ := h6
            cases h
            refine .dep h1 h2 (fun k hk tb htb hx => ?_) h3 h4 (declV_eq h5) (nulCase_mem h7)
            rw [List.any_eq_false] at h6
            refine h6 tb (List.mem_of_getElem? (i := k) (by rw [List.getElem?_take]; simp [hk, htb])) ?_
            obtain ⟨x, t⟩ := tb; simpa [bindEq, TypBind.x] using hx
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- `f` on the components. -/
def ckArgs (f : Typ → Exp → Term → Option (List Occ)) : List Typ → List Exp → List Term → Option (List (List Occ))
  | [], [], [] => some []
  | t :: ts, e :: es, P :: Ps => match f t e P, ckArgs f ts es Ps with
    | some O, some Os => some (O :: Os)
    | _, _ => none
  | _, _, _ => none

theorem ckArgs_sound {f : Typ → Exp → Term → Option (List Occ)} : ∀ {ts es Ps Os}, ckArgs f ts es Ps = some Os →
    es.length = ts.length ∧ es.length = Ps.length ∧ es.length = Os.length ∧
      ∀ i (h₁ : i < es.length) (h₂ : i < ts.length) (h₃ : i < Ps.length) (h₄ : i < Os.length), f ts[i] es[i] Ps[i] = some Os[i]
  | [], [], [], _, h => by cases h; simp
  | t :: ts, e :: es, P :: Ps, _, h => by
    simp only [ckArgs] at h
    split at h
    · rename_i h1 h2
      cases h
      obtain ⟨h3, h4, h5, h6⟩ := ckArgs_sound h2
      refine ⟨by simp [h3], by simp [h4], by simp [h5], fun i h₁ h₂ h₃ h₄ => ?_⟩
      cases i with
      | zero => exact h1
      | succ i => exact h6 i (by simpa using h₁) _ _ _
    · cases h
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [ckArgs] at h

def tyEqB (a b : Typ) : Bool := tyB a b || match a, b with | .var x _, .var y _ => x == y | _, _ => false
theorem tyEqB_sound (h : tyEqB a b = true) : TyEq a b := by
  unfold tyEqB at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (tyB_eq h)
  · split at h
    · simp at h; subst h; exact .inr ⟨_, _, _, rfl, rfl⟩
    · cases h

/-- The payload type of the case `m`, if it has no conditions. -/
def payTy (m : Mixop) : List TypCase → Option Typ
  | [] => none
  | .mk k (.mk t (.mk [] [])) :: tcs => if k == m then some t else payTy m tcs
  | _ :: tcs => payTy m tcs

theorem payTy_mem : ∀ {tcs t}, payTy m tcs = some t → .mk m (.mk t trueqpr) ∈ tcs
  | [], _, h => by cases h
  | tc :: tcs, t, h => by
    unfold payTy at h
    split at h
    · rename_i h'; cases h'
    · rename_i h'; cases h'
      split at h
      · rename_i h1; simp at h1; subst h1; cases h; exact .head _
      · exact .tail _ (payTy_mem h)
    · rename_i h'; cases h'; exact .tail _ (payTy_mem h)

def isCtorOf (m : Mixop) : Case → Bool | .ctor k .. => k == m | _ => false

/-- The arguments of `op` in `P`. -/
def argsOf (op : Name) : Term → List Term
  | .app f as => if f == op then as else []
  | _ => []

def ckCtor (c : CkE) (f : Typ → Exp → Term → Option (List Occ)) (x : Id) (cs : List Case) (e : Exp) (P : Term) : Option (List Occ) :=
  match e with
  | .inj (.var y []) m pay none => match cs.find? (isCtorOf m), declV c.S x with
    | some (.ctor k op srt args tupled), some tcs => match payTy m tcs with
      | some t' =>
        let r : Option (List Exp × List Typ) := match tupled, pay, t' with
          | true, .tup es, .tup tbs => ((List.range es.length).mapM (compTy c.S tbs es)).map (es, ·)
          | false, _, _ => if tyOkB c.S 8 t' then some ([pay], [t']) else none
          | _, _, _ => none
        match r with
        | some (es, ts) => let Ps := argsOf op P
          match ckArgs f ts es Ps with
          | some Os => if k == m && y == x && (c.a x || c.b x) && lsEq tyEqB ts args && tEq P (ctorT op srt Ps) then some Os.flatten else none
          | none => none
        | none => none
      | none => none
    | _, _ => none
  | _ => none

theorem lsEq_rel {f : α → α → Bool} : ∀ {as bs : List α}, lsEq f as bs = true →
    as.length = bs.length ∧ ∀ i (h₁ : i < as.length) (h₂ : i < bs.length), f as[i] bs[i] = true
  | [], [], _ => by simp
  | a :: as, b :: bs, h => by
    simp only [lsEq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := lsEq_rel h.2
    refine ⟨by simp [h1], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => exact h2 i (by simpa using h₁) _
  | [], _ :: _, h | _ :: _, [], h => by simp [lsEq] at h

theorem mapM_range {f : ℕ → Option β} {n : ℕ} {ys : List β} (h : (List.range n).mapM f = some ys) :
    ys.length = n ∧ ∀ i (hi : i < ys.length), f i = some ys[i] := by
  have key : ∀ (xs : List ℕ) (ys : List β), xs.mapM f = some ys → xs.length = ys.length ∧
      ∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), f xs[i] = some ys[i] := by
    intro xs
    induction xs with
    | nil => intro ys h; simp at h; subst h; simp
    | cons x xs ih =>
      intro ys h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨y, h1, ys', h2, rfl⟩ := h
      obtain ⟨h3, h4⟩ := ih _ h2
      refine ⟨by simp [h3], fun i h₁ h₂ => ?_⟩
      cases i with
      | zero => exact h1
      | succ i => exact h4 i (by simpa using h₁) (by simpa using h₂)
  obtain ⟨h1, h2⟩ := key _ _ h
  simp only [List.length_range] at h1
  exact ⟨h1.symm, fun i hi => by have := h2 i (by simp; omega) hi; rwa [List.getElem_range] at this⟩

theorem ckCtor_sound {c : CkE} {f : Typ → Exp → Term → Option (List Occ)} {x : Id} {cs : List Case} {e : Exp} {P : Term} {O : List Occ}
    (hf : ∀ t e P O, f t e P = some O → Tr c.S c.R c.L c.Q false t e [P] O) (hx : c.R.shape x = some (.variant cs))
    (h : ckCtor c f x cs e P = some O) : Tr c.S c.R c.L c.Q false (.var x []) e [P] O := by
  unfold ckCtor at h
  split at h
  · split at h
    · rename_i h1 h2
      split at h
      · rename_i t' h3
        dsimp only at h
        split at h
        · rename_i es ts h4
          split at h
          · rename_i Os h5
            split at h
            · rename_i h6
              simp only [Bool.and_eq_true, beq_iff_eq] at h6
              obtain ⟨⟨⟨⟨rfl, rfl⟩, h7⟩, h8⟩, h9⟩ := h6
              cases h
              obtain ⟨g1, g2, g3, g4⟩ := ckArgs_sound h5
              obtain ⟨g5, g6⟩ := lsEq_rel h8
              rw [(tEq_iff _ _).mp h9]
              refine .ctor (es := es) (ts := ts) (by simpa [CkE.Q] using h7) hx (List.mem_of_find?_eq_some h1) (declV_eq h2) (payTy_mem h3) ?_ g1 (by omega) g2 g3
                (fun i a b => tyEqB_sound (g6 i a b)) fun i a b c d => hf _ _ _ _ (g4 i a b c d)
              split at h4
              · obtain ⟨ts', h10, h11⟩ := Option.map_eq_some_iff.mp h4
                cases h11
                refine .inl ⟨rfl, rfl, _, rfl, fun i τ hi => ?_⟩
                obtain ⟨hl, h12⟩ := mapM_range h10
                obtain ⟨h13, rfl⟩ := List.getElem?_eq_some_iff.mp hi
                exact compTy_sound (h12 i h13)
              · split at h4
                · cases h4; exact .inr ⟨rfl, rfl, rfl, tyOkB_sound ‹_›⟩
                · cases h4
              · cases h4
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

def transpOf (m : Mixop) : Case → Bool
  | .transp k (.op (.num .nat)) => k == m
  | _ => false

theorem transpOf_mem {cs : List Case} (h : cs.any (transpOf m) = true) : Case.transp m natT ∈ cs := by
  obtain ⟨c, h1, h2⟩ := List.any_eq_true.mp h
  unfold transpOf at h2; split at h2
  · simp at h2; subst h2; exact h1
  · cases h2

/-- `%(e)`. -/
def ckWrap (c : CkE) (f : Typ → Exp → Term → Option (List Occ)) (x : Id) (as : List Arg) (cs : List Case) (e : Exp) (P : Term) : Option (List Occ) :=
  match e with
  | .inj (.var y []) m (.tup [e]) none =>
    if cs.any (transpOf m) && alToB c.S 8 (.var y []) (.var x as) then (f natT e P).map (.wrap y m P :: ·) else none
  | _ => none

theorem ckWrap_sound {c : CkE} {f : Typ → Exp → Term → Option (List Occ)} {x : Id} {as : List Arg} {cs : List Case} {e : Exp} {P : Term} {O : List Occ}
    (hf : ∀ t e P O, f t e P = some O → Tr c.S c.R c.L c.Q false t e [P] O) (hx : c.R.shape x = some (.variant cs))
    (h : ckWrap c f x as cs e P = some O) : Tr c.S c.R c.L c.Q false (.var x as) e [P] O := by
  unfold ckWrap at h
  split at h
  · split at h
    · rename_i h1
      simp only [Bool.and_eq_true] at h1
      obtain ⟨O', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .wrap hx (transpOf_mem h1.1) (alToB_sound h1.2) (hf _ _ _ _ h2)
    · cases h
  · cases h

/-! ## Sequences -/

/-- The number of written parts of a list expression. -/
def cntE : Exp → ℕ
  | .list es => es.length
  | .cat a b => cntE a + cntE b
  | _ => 1

def partsOf (nilT : Term) (n : ℕ) (P : Term) : List Term :=
  match n with
  | 0 => []
  | 1 => [P]
  | _ => argsOf "__" P

/-- An iteration `y*` or `y^n`. -/
def ckIter (z y : Id) : Iter → Option (List Occ)
  | .star => some []
  | .sup i (.var n) => if i != z then some [.len y n] else none
  | _ => none

theorem ckIter_sound (h : ckIter z y it = some O) : ItOk y z it O := by
  unfold ckIter at h; split at h
  · cases h; rfl
  · split at h
    · rename_i h1; cases h; exact ⟨by simpa using h1, rfl⟩
    · cases h
  · cases h

def ckIt (c : CkE) (t : Typ) (e : Exp) (Ps : List Term) : Option (List Occ) :=
  match e, Ps with
  | .iter (.var z) it [.mk z' _ (.var y)], [.var X s] =>
    if z == z' && !c.L.contains z then (ckIter z y it).map (.var ⟨y, .iter t .star, X, s, .own⟩ :: ·) else none
  | .iter (.sub (.var z) (.var x₁ []) (.var x₂ [])) it [.mk z' _ (.var y)], [.var X s] =>
    if z == z' && !c.L.contains z && tyB t (.var x₂ []) && subTyB c.S c.R x₁ x₂ && c.R.clsOf (.var x₁ []) == .other && c.R.clsOf (.var x₂ []) == .other then
      (ckIter z y it).map fun O => .var ⟨y, .iter (.var x₁ []) .star, X, s, .own⟩ :: .sub ⟨y, .iter (.var x₁ []) .star, X, s, .own⟩ x₁ x₂ :: O
    else none
  | _, _ => none

theorem ckIt_sound {c : CkE} (h : ckIt c t e Ps = some O) : Tr c.S c.R c.L c.Q true t e Ps O := by
  unfold ckIt at h
  split at h
  · split at h
    · rename_i h1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨O', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .it (v := ⟨_, .iter t .star, _, _, .own⟩) rfl rfl h1 (ckIter_sound h2)
    · cases h
  · split at h
    · rename_i h1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
      obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h1
      obtain ⟨O', h2, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [tyB_eq h3]
      exact .itSub (v := ⟨_, .iter (.var _ []) .star, _, _, .own⟩) rfl rfl (subTyB_sound h4) h5 h6 h1 (ckIter_sound h2)
    · cases h
  · cases h

/-- A coerced variable as an element. -/
def ckSub (c : CkE) (t : Typ) (e : Exp) (P : Term) : Option (List Occ) :=
  match e, P with
  | .sub (.var y) (.var x₁ []) (.var x₂ []), .var X s =>
    if tyB t (.var x₂ []) && subTyB c.S c.R x₁ x₂ && c.R.clsOf (.var x₂ []) == .other then
      some [.var ⟨y, .var x₁ [], X, s, .own⟩, .sub ⟨y, .var x₁ [], X, s, .own⟩ x₁ x₂] else none
  | _, _ => none

theorem ckSub_sound {c : CkE} (h : ckSub c t e P = some O) (h' : Tr c.S c.R c.L c.Q true t (.list es) Ps O') :
    Tr c.S c.R c.L c.Q true t (.list (e :: es)) (P :: Ps) (O ++ O') := by
  unfold ckSub at h
  split at h
  · split at h
    · rename_i h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      cases h
      obtain rfl := tyB_eq h1.1.1
      exact .consSub (v := ⟨_, .var _ [], _, _, .own⟩) rfl rfl (subTyB_sound h1.1.2) h1.2 h'
    · cases h
  · cases h

mutual
/-- A value of its own. -/
def ckT (c : CkE) : ℕ → Typ → Exp → Term → Option (List Occ)
  | 0, _, _, _ => none
  | n + 1, τ, e, P =>
    (ckVar c τ e P).orElse fun _ => (ckRaw c τ e P).orElse fun _ => (ckNat τ e P).orElse fun _ => (ckAcc τ e P).orElse fun _ =>
    (ckOpt c τ e P).orElse fun _ =>
    match τ with
    | .iter (.var x as) .star => let Ps := partsOf c.R.nilT (cntE e) P
      if c.a x && tEq P (seqT c.R Ps) then ckS c n (.var x as) e Ps else none
    | .var x as => match c.R.shape x with
      | some (.syn t) => match as, decl c.S x with
        | [], some (.alias_ u) => if tyB t u && tyOkB c.S 8 t then ckT c n t e P else none
        | _, _ => none
      | some (.variant cs) => (ckWrap c (ckT c n) x as cs e P).orElse fun _ => match as with
        | [] => ckCtor c (ckT c n) x cs e P
        | _ => none
      | _ => none
    | _ => none
/-- The parts of a sequence. -/
def ckS (c : CkE) : ℕ → Typ → Exp → List Term → Option (List Occ)
  | 0, _, _, _ => none
  | n + 1, t, e, Ps =>
    (ckIt c t e Ps).orElse fun _ =>
    match e with
    | .cat a b => match ckS c n t a (Ps.take (cntE a)), ckS c n t b (Ps.drop (cntE a)) with
      | some O, some O' => some (O ++ O')
      | _, _ => none
    | .list [] => match Ps with | [] => some [] | _ => none
    | .list (e :: es) => match Ps with
      | [] => none
      | P :: Ps' =>
        if Ps'.isEmpty && !es.isEmpty then
          let Qs := argsOf "__" P
          if tEq P (seqT c.R Qs) then ckS c n t (.list (e :: es)) Qs else none
        else match ckS c n t (.list es) Ps' with
          | some O' => match ckSub c t e P with
            | some O => some (O ++ O')
            | none => if c.R.clsOf t == .other && c.q P then (ckT c n t e P).map (· ++ O') else none
          | none => none
    | _ => none
end

theorem orElse_some {a : Option α} {b : Unit → Option α} (h : a.orElse b = some x) : a = some x ∨ b () = some x := by
  cases a with
  | none => exact .inr h
  | some y => exact .inl h

theorem ck_sound (c : CkE) : ∀ n, (∀ τ e P O, ckT c n τ e P = some O → Tr c.S c.R c.L c.Q false τ e [P] O) ∧
    ∀ t e Ps O, ckS c n t e Ps = some O → Tr c.S c.R c.L c.Q true t e Ps O := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ h => by simp [ckT] at h, fun _ _ _ _ h => by simp [ckS] at h⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    refine ⟨fun τ e P O h => ?_, fun t e Ps O h => ?_⟩
    · unfold ckT at h
      replace h := orElse_some h; rcases h with h | h
      · unfold ckVar at h; split at h
        · split at h
          · cases h; exact .var (v := ⟨_, τ, _, _, .own⟩) rfl
          · cases h
        · cases h
      replace h := orElse_some h; rcases h with h | h
      · unfold ckRaw at h; split at h
        · split at h
          · rename_i cs h1
            split at h
            · rename_i m h2
              split at h
              · rename_i h3
                cases h
                simp only [Bool.and_eq_true, List.all_eq_true] at h3
                refine .raw (v := ⟨_, .var _ _, _, _, .raw m⟩) rfl rfl (shapeV_eq h1) (fun k hk => ?_) h3.1
                have := h3.2 k hk
                cases k <;> simp [rawOk] at this ⊢
                · exact this
                · exact this
              · cases h
            · cases h
          · cases h
        · cases h
      replace h := orElse_some h; rcases h with h | h
      · unfold ckNat at h; split at h
        · split at h
          · rename_i h1; cases h; rw [(tEq_iff _ _).mp h1]; exact .nat _
          · cases h
        · split at h
          · cases h; exact .aux (a := ⟨.bin _ _ _, _, _⟩) ⟨_, _, _, rfl⟩
          · cases h
        · cases h
      replace h := orElse_some h; rcases h with h | h
      · unfold ckAcc at h; split at h
        · cases h; exact .comp ⟨_, _, rfl⟩
        · cases h
      replace h := orElse_some h; rcases h with h | h
      · unfold ckOpt at h; split at h
        · split at h
          · rename_i h1
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
            obtain ⟨rfl, h1⟩ := h1
            cases h; exact .opt (v := ⟨_, .iter _ .quest, _, _, .own⟩) rfl rfl h1
          · cases h
        · cases h
      split at h
      · dsimp only at h
        split at h
        · rename_i h1
          simp only [Bool.and_eq_true] at h1
          have := Tr.seq (Q := c.Q) h1.1 (ih₂ _ _ _ _ h)
          rwa [← (tEq_iff _ _).mp h1.2] at this
        · cases h
      · split at h
        · rename_i h1
          split at h
          · rename_i h2
            split at h
            · rename_i h3
              simp only [Bool.and_eq_true] at h3
              obtain rfl := tyB_eq h3.1
              exact .syn h1 (decl_eq h2) (tyOkB_sound h3.2) (ih₁ _ _ _ _ h)
            · cases h
          · cases h
        · rename_i h1
          replace h := orElse_some h; rcases h with h | h
          · exact ckWrap_sound ih₁ h1 h
          · split at h
            · exact ckCtor_sound ih₁ h1 h
            · cases h
        · cases h
      · cases h
    · unfold ckS at h
      replace h := orElse_some h; rcases h with h | h
      · exact ckIt_sound h
      split at h
      · rename_i a b
        split at h
        · rename_i h1 h2
          cases h
          have := Tr.cat (ih₂ _ _ _ _ h1) (ih₂ _ _ _ _ h2)
          rwa [List.take_append_drop] at this
        · cases h
      · split at h
        · cases h; exact .nil
        · cases h
      · split at h
        · cases h
        · split at h
          · rename_i h0
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h0
            obtain ⟨rfl, -⟩ := h0
            dsimp only at h
            split at h
            · rename_i h1
              have := Tr.nest (ih₂ _ _ _ _ h)
              rwa [← (tEq_iff _ _).mp h1] at this
            · cases h
          · split at h
            · rename_i h1
              split at h
              · rename_i h2; cases h; exact ckSub_sound h2 (ih₂ _ _ _ _ h1)
              · split at h
                · rename_i h3
                  simp only [Bool.and_eq_true, beq_iff_eq] at h3
                  obtain ⟨O', h4, rfl⟩ := Option.map_eq_some_iff.mp h
                  exact .cons h3.1 h3.2 (ih₁ _ _ _ _ h4) (ih₂ _ _ _ _ h1)
                · cases h
            · cases h
      · cases h

end RuleTr
