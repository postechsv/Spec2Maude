import Spec2MaudeLean.Encode
import Spec2MaudeLean.DefIL

/-!
# Closed definitions on the Maude side (step 9 of `PLAN.md`)

A definition whose clauses have no variables, `def $f(p₁*) = r₁ … def $f(pₖ*) = rₖ`, is
translated to the equations `eq f(P₁*) = R₁ . … eq f(Pₖ*) = Rₖ .`, where `Pᵢ`, `Rᵢ` are the
representations (`Encode.Enc`) of the checked patterns and results (`DefIL.chk`).

* `enc_sameVal`: the representation ignores annotations, so `Enc` is closed under `SameVal`.
* `encOwn`: a computable encoder; `encOwn_sound` shows it computes `Enc`. `check` uses it to
  compare the Maude equations with the IL clauses.
* `maude_closed`: on represented arguments, Maude's results are the representation of the
  result of the clause whose patterns match, and there is none if no clause matches. For the
  second part, `f(ts)` is shown to be canonical: every term equal to it modulo `A` has no
  equation step (`no_step`), by two properties that the axioms preserve: no other equation
  head occurs (`NoOther`), and every application of `f` has the arguments `ts` modulo `A`
  (`OnlyArgs`).
-/

namespace DefMaude

open Formal Maude Goal Encode DefIL

/-! ## Equality of terms is decidable -/

mutual
def tEq : Term → Term → Bool
  | .var x s, .var y r => x == y && s == r
  | .const c s, .const d r => c == d && s == r
  | .app f as, .app g bs => f == g && tEqL as bs
  | _, _ => false
def tEqL : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => tEq a b && tEqL as bs
  | _, _ => false
end

mutual
theorem tEq_iff : ∀ a b : Term, tEq a b = true ↔ a = b
  | .var x s, .var y r => by simp [tEq]
  | .const c s, .const d r => by simp [tEq]
  | .app f as, .app g bs => by simp [tEq, tEqL_iff as bs]
  | .var .., .const .. | .var .., .app .. | .const .., .var .. | .const .., .app ..
  | .app .., .var .. | .app .., .const .. => by simp [tEq]
theorem tEqL_iff : ∀ as bs : List Term, tEqL as bs = true ↔ as = bs
  | [], [] => by simp [tEqL]
  | a :: as, b :: bs => by simp [tEqL, tEq_iff a b, tEqL_iff as bs]
  | [], _ :: _ => by simp [tEqL]
  | _ :: _, [] => by simp [tEqL]
end

instance : DecidableEq Term := fun a b => decidable_of_iff _ (tEq_iff a b)

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

/-! ## The representation ignores annotations -/

theorem enc_sameVal {R : Rep} {mo τ v t} (h : Enc R mo τ v t) : ∀ {v'}, SameVal v v' → Enc R mo τ v' t := by
  induction h with
  | nat n => intro v' hs; cases hs; exact .nat n
  | int n => intro v' hs; cases hs; exact .int n
  | bool b => intro v' hs; cases hs; exact .bool b
  | list hl _ ih =>
    intro v' hs
    cases hs with
    | list hl' hs => exact .list (by omega) fun i h₁ h₂ => ih i (by omega) h₂ (hs i (by omega) h₁)
  | plus hn hl _ ih =>
    intro v' hs
    cases hs with
    | list hl' hs =>
      refine .plus (fun h => hn (List.length_eq_zero_iff.mp (by rw [hl', h]; rfl))) (by omega)
        fun i h₁ h₂ => ih i (by omega) h₂ (hs i (by omega) h₁)
  | none => intro v' hs; cases hs; exact .none
  | some _ ih => intro v' hs; cases hs with | some hs => exact .some (ih hs)
  | tup hl₁ hl₂ _ ih =>
    intro v' hs
    cases hs with
    | tup hl' hs =>
      exact .tup (by omega) (by omega) fun i h₁ h₂ h₃ => ih i (by omega) h₂ h₃ (hs i (by omega) h₁)
  | syn hx _ ih => intro v' hs; exact .syn hx (ih hs)
  | ctor t hx hc he hl₁ hl₂ _ ih =>
    intro v' hs
    cases hs with
    | inj _ t' _ _ hs =>
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hs with
        | tup hl hs =>
          exact .ctor t' hx hc (.inl ⟨rfl, rfl⟩) (by omega) (by omega)
            fun i h₁ h₂ h₃ => ih i (by omega) h₂ h₃ (hs i (by omega) h₁)
      · refine .ctor t' hx hc (.inr ⟨rfl, rfl⟩) hl₁ hl₂ fun i h₁ h₂ h₃ => ?_
        simp at h₁; subst h₁
        exact ih 0 (by simp) h₂ h₃ (by simpa using hs)
  | transp t hx hc _ ih =>
    intro v' hs
    cases hs with
    | inj _ t' _ _ hs =>
      cases hs with
      | tup hl hs =>
        rename_i ws
        match ws, hl, hs with
        | [w], _, hs => exact .transp t' hx hc (ih (by simpa using hs 0 (by simp) (by simp)))
  | whole t hx hc _ ih =>
    intro v' hs
    cases hs with
    | inj _ t' _ _ hs => exact .whole t' hx hc (ih hs)
  | natw t n hx hc =>
    intro v' hs
    cases hs with
    | inj _ t' _ _ hs =>
      cases hs with
      | tup hl hs =>
        rename_i ws
        match ws, hl, hs with
        | [w], _, hs =>
          have := hs 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at this
          cases this
          exact .natw t' n hx hc
  | str t hx hl₁ hl₂ ha _ ih =>
    intro v' hs
    cases hs with
    | str _ t' hl hsa hs =>
      refine .str t' hx (by omega) (by omega) (fun i h₁ h₂ => ?_)
        fun i h₁ h₂ h₃ => ih i (by omega) h₂ h₃ (hs i (by omega) h₁)
      have := ha i (by omega) h₂
      have := hsa i (by omega) h₁
      exact ⟨by simp_all, by simp_all⟩
  | elemSeq hc _ ih => intro v' hs; exact .elemSeq hc (ih hs)
  | elemNat hc _ ih => intro v' hs; exact .elemNat hc (ih hs)
  | elemOther hc _ ih => intro v' hs; exact .elemOther hc (ih hs)
  | fieldNat hc _ ih => intro v' hs; exact .fieldNat hc (ih hs)
  | fieldOther hc _ ih => intro v' hs; exact .fieldOther hc (ih hs)

/-! ## A computable encoder -/

/-- Wrapping of a sequence element. -/
def elemW (R : Rep) (t : Typ) (o : Option Term) : Option Term :=
  match R.clsOf t with
  | .seq => o.map fun u => .app "seq" [u]
  | .native => o.map fun u => .app "#_" [u]
  | .other => o

def tupArgs : Exp → Option (List Exp)
  | .tup es => some es
  | _ => none

/-- The representation of a value of type `τ` in its own sort (`none` if it has none, or if
`k` is too small). Records are not encoded. -/
def encOwn (R : Rep) : Nat → Typ → Exp → Option Term
  | 0, _, _ => none
  | k + 1, τ, v =>
    match τ, v with
    | .op (.num .nat), .num (.nat n) => some (natLit n)
    | .op (.num .int), .num (.int i) => some (intLit i)
    | .op .bool, .bool b => some (boolTerm b)
    | .iter t .star, .list vs => (vs.mapM fun v => elemW R t (encOwn R k t v)).map (seqT R)
    | .iter t .plus, .list (v :: vs) => ((v :: vs).mapM fun v => elemW R t (encOwn R k t v)).map (seqT R)
    | .iter _ .quest, .opt none => some R.nilT
    | .iter t .quest, .opt (some v) => (elemW R t (encOwn R k t v)).map fun u => .app "_?" [u]
    | .tup tbs, .tup vs =>
      if vs.length = tbs.length then
        ((vs.zip tbs).mapM fun p => elemW R p.2.t (encOwn R k p.2.t p.1)).map fun ts => .app "tuple" [seqT R ts]
      else none
    | .var x [], v =>
      match R.shape x with
      | some (.syn t) => encOwn R k t v
      | some (.variant cs) =>
        match v with
        | .inj _ m e (some (.mk [] [])) =>
          match cs.find? (fun c => decide (c.m = m)) with
          | some (.ctor _ op srt args tupled) =>
            match (if tupled then tupArgs e else some [e]) with
            | some es =>
              if es.length = args.length then
                ((es.zip args).mapM fun p => encOwn R k p.2 p.1).map (ctorT op srt)
              else none
            | none => none
          | some (.transp _ t') =>
            match e with
            | .tup [w] => encOwn R k t' w
            | _ => none
          | some (.whole _ t') => encOwn R k t' e
          | some (.natw _) =>
            match e with
            | .tup [.num (.nat n)] => some (.app "#_" [natLit n])
            | _ => none
          | none => none
        | _ => none
      | _ => none
    | _, _ => none

theorem mapM_idx {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      xs.length = ys.length ∧ ∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), f xs[i] = some ys[i]
  | [], ys, h => by simp at h; subst h; simp
  | a :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hl, hi⟩ := mapM_idx hbs
    refine ⟨by simp [hl], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hi i (by simpa using h₁) (by simpa using h₂)

theorem elemW_some {R : Rep} {t : Typ} {o : Option Term} {u : Term} (h : elemW R t o = some u) :
    ∃ u', o = some u' ∧ ∀ {v}, Enc R .own t v u' → Enc R .elem t v u := by
  unfold elemW at h
  split at h
  · rename_i hc
    obtain ⟨u', rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨u', rfl, fun he => .elemSeq hc he⟩
  · rename_i hc
    obtain ⟨u', rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨u', rfl, fun he => .elemNat hc he⟩
  · rename_i hc
    exact ⟨u, h, fun he => .elemOther hc he⟩

theorem find_mixop {cs : List Case} {m : Mixop} {c : Case}
    (h : cs.find? (fun c => decide (c.m = m)) = some c) : c ∈ cs ∧ c.m = m :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem encOwn_sound {R : Rep} : ∀ (k : Nat) {τ : Typ} {v : Exp} {t : Term},
    encOwn R k τ v = some t → Enc R .own τ v t
  | 0, _, _, _, h => by simp [encOwn] at h
  | k + 1, τ, v, t, h => by
    have elems : ∀ {t' : Typ} {vs : List Exp} {ts : List Term},
        vs.mapM (fun v => elemW R t' (encOwn R k t' v)) = some ts →
        vs.length = ts.length ∧ ∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem t' vs[i] ts[i] := by
      intro t' vs ts hm
      obtain ⟨hl, hi⟩ := mapM_idx hm
      refine ⟨hl, fun i h₁ h₂ => ?_⟩
      obtain ⟨u', hu, hw⟩ := elemW_some (hi i h₁ h₂)
      exact hw (encOwn_sound k hu)
    unfold encOwn at h
    split at h
    · cases h; exact .nat _
    · cases h; exact .int _
    · cases h; exact .bool _
    · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl, hi⟩ := elems hts
      exact .list hl hi
    · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl, hi⟩ := elems hts
      exact .plus (by simp) hl hi
    · cases h; exact .none
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨u', hu', hw⟩ := elemW_some hu
      exact .some (hw (encOwn_sound k hu'))
    · rename_i tbs vs
      split at h
      · rename_i hlen
        obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hl, hi⟩ := mapM_idx hts
        simp only [List.length_zip, hlen, Nat.min_self] at hl
        refine .tup hlen (by omega) fun i h₁ h₂ h₃ => ?_
        have := hi i (by simp [hlen]; omega) h₃
        simp only [List.getElem_zip] at this
        obtain ⟨u', hu, hw⟩ := elemW_some this
        exact hw (encOwn_sound k hu)
      · cases h
    · rename_i x v
      split at h
      · rename_i t' hx
        exact .syn hx (encOwn_sound k h)
      · rename_i cs hx
        split at h
        · rename_i ann m e
          split at h
          · rename_i m' op srt args tupled hf
            obtain ⟨hc, hm⟩ := find_mixop hf
            simp only [Case.m] at hm; subst hm
            split at h
            · rename_i es hes
              split at h
              · rename_i hlen
                obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨hl, hi⟩ := mapM_idx hts
                simp only [List.length_zip, hlen, Nat.min_self] at hl
                have he : (tupled = true ∧ e = .tup es) ∨ (tupled = false ∧ es = [e]) := by
                  cases tupled with
                  | true =>
                    simp only [ite_true] at hes
                    cases e <;> simp [tupArgs] at hes
                    exact .inl ⟨rfl, by rw [hes]⟩
                  | false => simp at hes; exact .inr ⟨rfl, hes.symm⟩
                refine .ctor ann hx hc he hlen (by omega) fun i h₁ h₂ h₃ => ?_
                have := hi i (by simp [hlen]; omega) h₃
                simp only [List.getElem_zip] at this
                exact encOwn_sound k this
              · cases h
            · cases h
          · rename_i m' t' hf
            obtain ⟨hc, hm⟩ := find_mixop hf
            simp only [Case.m] at hm; subst hm
            split at h
            · exact .transp ann hx hc (encOwn_sound k h)
            · cases h
          · rename_i m' t' hf
            obtain ⟨hc, hm⟩ := find_mixop hf
            simp only [Case.m] at hm; subst hm
            exact .whole ann hx hc (encOwn_sound k h)
          · rename_i m' hf
            obtain ⟨hc, hm⟩ := find_mixop hf
            simp only [Case.m] at hm; subst hm
            split at h
            · cases h; exact .natw ann _ hx hc
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-! ## Terms without variables -/

mutual
def noVars : Term → Bool
  | .var .. => false
  | .const .. => true
  | .app _ as => noVarsL as
def noVarsL : List Term → Bool
  | [] => true
  | t :: ts => noVars t && noVarsL ts
end

mutual
theorem subst_noVars (σ : Maude.Subst) : ∀ t, noVars t = true → t.subst σ = t
  | .var .., h => by simp [noVars] at h
  | .const .., _ => rfl
  | .app f as, h => by rw [Term.subst, substs_noVars σ as (by simpa [noVars] using h)]
theorem substs_noVars (σ : Maude.Subst) : ∀ ts, noVarsL ts = true → Term.substs σ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noVarsL, Bool.and_eq_true] at h
    rw [Term.substs, subst_noVars σ t h.1, substs_noVars σ ts h.2]
end

mutual
theorem subst_nil : ∀ t : Term, t.subst [] = t
  | .var x s => by simp [Term.subst, Subst.lookup]
  | .const .. => rfl
  | .app f as => by rw [Term.subst, substs_nil as]
theorem substs_nil : ∀ ts : List Term, Term.substs [] ts = ts
  | [] => rfl
  | t :: ts => by rw [Term.substs, subst_nil t, substs_nil ts]
end

/-! ## Two properties preserved by the axioms -/

section
variable (M : Module) (f : Name) (os : List Obs)

mutual
/-- Every application of `f` has arguments with the observations `os`. -/
def OnlyArgs : Term → Prop
  | .var .. => True
  | .const .. => True
  | .app g as => (g = f → as.map (obs M) = os) ∧ OnlyArgsL as
def OnlyArgsL : List Term → Prop
  | [] => True
  | a :: as => OnlyArgs a ∧ OnlyArgsL as
end

/-- No equation head other than `f` occurs, except `-_` as the sign of a literal. -/
def NoOther (t : Term) : Prop := (∀ g, EqHead M g → g ≠ f → g ≠ "-_" → cnt (ind g) t = 0) ∧ NegOk M t

end

theorem onlyArgsL_iff {M : Module} {f : Name} {os : List Obs} :
    ∀ {as : List Term}, OnlyArgsL M f os as ↔ ∀ a ∈ as, OnlyArgs M f os a
  | [] => by simp [OnlyArgsL]
  | a :: as => by simp [OnlyArgsL, onlyArgsL_iff]

theorem onlyArgs_app {M : Module} {f g : Name} {os : List Obs} {as : List Term} :
    OnlyArgs M f os (.app g as) ↔ (g = f → as.map (obs M) = os) ∧ ∀ a ∈ as, OnlyArgs M f os a := by
  simp [OnlyArgs, onlyArgsL_iff]

theorem onlyArgs_app_ne {M : Module} {f g : Name} {os : List Obs} {as : List Term} (h : g ≠ f) :
    OnlyArgs M f os (.app g as) ↔ ∀ a ∈ as, OnlyArgs M f os a := by
  simp [onlyArgs_app, h]

mutual
theorem onlyArgs_of_cnt {M : Module} {f : Name} {os : List Obs} :
    ∀ t, cnt (ind f) t = 0 → OnlyArgs M f os t
  | .var .., _ => trivial
  | .const .., _ => trivial
  | .app g as, h => by
    simp only [cnt] at h
    have hg : g ≠ f := by intro hg; subst hg; simp [ind] at h
    exact ⟨fun h' => absurd h' hg, onlyArgsL_of_cnt as (by omega)⟩
theorem onlyArgsL_of_cnt {M : Module} {f : Name} {os : List Obs} :
    ∀ ts, cntL (ind f) ts = 0 → OnlyArgsL M f os ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [cntL] at h
    exact ⟨onlyArgs_of_cnt t (by omega), onlyArgsL_of_cnt ts (by omega)⟩
end

theorem axEq_onlyArgs {M : Module} {f : Name} {os : List Obs} (hO : ObsOk M) (hf : Plain M f)
    (hp : PosOk M f) {t u : Term} : AxEq M t u → (OnlyArgs M f os t ↔ OnlyArgs M f os u)
  | .refl => .rfl
  | .symm h' => (axEq_onlyArgs hO hf hp h').symm
  | .trans h₁ h₂ => (axEq_onlyArgs hO hf hp h₁).trans (axEq_onlyArgs hO hf hp h₂)
  | .cong (f := g) (xs := xs) (ys := ys) (a := a) (b := b) h' => by
    have ih := axEq_onlyArgs hO hf hp (os := os) h'
    have ho := axEq_obs hO h'
    simp only [onlyArgs_app, List.map_append, List.map_cons, ho, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun c hc => ?_⟩
      rcases hc with hc | rfl | hc
      · exact h2 c (.inl hc)
      · exact ih.mp (h2 a (.inr (.inl rfl)))
      · exact h2 c (.inr (.inr hc))
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun c hc => ?_⟩
      rcases hc with hc | rfl | hc
      · exact h2 c (.inl hc)
      · exact ih.mpr (h2 b (.inr (.inl rfl)))
      · exact h2 c (.inr (.inr hc))
  | .assoc (d := d) hd hn ha .. => by
    have hg : d.name ≠ f := fun h => by have := assocN_of hd h ha; simp [hf.a] at this
    subst hn
    simp only [onlyArgs_app_ne hg, List.mem_append, List.mem_cons]
    constructor
    · intro h c hc
      rcases hc with (hc | hc) | hc
      · exact h c (.inl hc)
      · exact (onlyArgs_app_ne hg).mp (h _ (.inr (.inl rfl))) c hc
      · exact h c (.inr (.inr hc))
    · intro h c hc
      rcases hc with hc | rfl | hc
      · exact h c (.inl (.inl hc))
      · exact (onlyArgs_app_ne hg).mpr fun c hc => h c (.inl (.inr hc))
      · exact h c (.inr hc)
  | .comm (d := d) hd hn ha .. => by
    have hg : d.name ≠ f := fun h => by have := commN_of hd h ha; simp [hf.c] at this
    subst hn
    simp only [onlyArgs_app_ne hg, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> intro h c hc <;> rcases hc with rfl | rfl
    all_goals first | exact h _ (.inl rfl) | exact h _ (.inr rfl)
  | .leftId (d := d) (e := e) hd hn he _ => by
    have hg : d.name ≠ f := fun h => by
      have := idN_of hd h (he.elim .inl (.inr ∘ .inl)); simp [hf.i] at this
    obtain ⟨_, h₂⟩ := hp.idOp _ hd _ (he.elim .inl (.inr ∘ .inl))
    subst hn
    simp only [onlyArgs_app_ne hg, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h; exact h _ (.inr rfl)
    · intro h c hc; rcases hc with rfl | rfl
      · exact onlyArgs_of_cnt _ h₂
      · exact h
  | .rightId (d := d) (e := e) hd hn he _ => by
    have hg : d.name ≠ f := fun h => by
      have := idN_of hd h (he.elim .inl (.inr ∘ .inr)); simp [hf.i] at this
    obtain ⟨_, h₂⟩ := hp.idOp _ hd _ (he.elim .inl (.inr ∘ .inr))
    subst hn
    simp only [onlyArgs_app_ne hg, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h; exact h _ (.inl rfl)
    · intro h c hc; rcases hc with rfl | rfl
      · exact h
      · exact onlyArgs_of_cnt _ h₂
  | .iter1 (d := d) hd hn ha _ => by
    obtain ⟨h₁, h₂⟩ := hp.iter _ hd ha
    subst hn
    simp [onlyArgs_app_ne h₁, onlyArgs_app_ne (h₂ 1)]
  | .iterSucc (d := d) (n := n) hd hn ha _ => by
    obtain ⟨h₁, h₂⟩ := hp.iter _ hd ha
    subst hn
    simp [onlyArgs_app_ne h₁, onlyArgs_app_ne (h₂ _)]

theorem axEq_noOther {M : Module} {f : Name} (hN : NegMod M) (hp : ∀ g, EqHead M g → PosOk M g) {t u : Term}
    (h : AxEq M t u) (ht : NoOther M f t) : NoOther M f u := by
  refine ⟨fun g hg hne hn => ?_, (axEq_negOk hN h).mp ht.2⟩
  have := axEq_pos (hp g hg) h
  have := ht.1 g hg hne hn
  omega

theorem eqTop_cases {M : Module} {E : Engine} {t u : Term} (h : EqTop M E t u) :
    ∃ st ∈ M.eqs, (¬ IsOwise st ∧ ∃ σ, Match M st.lhs t σ) ∨
      (IsOwise st ∧ ∃ g as, topOp st.lhs = some g ∧ t = .app g as) := by
  cases h with
  | ordinary he ho hm _ => exact ⟨_, he, .inl ⟨ho, _, hm⟩⟩
  | owise he ho htop _ _ _ _ _ => exact ⟨_, he, .inr ⟨ho, _, _, htop, rfl⟩⟩

/-- No term equal modulo `A` to an application of `f` to `ts` steps, if the equations for `f`
are ordinary, their left-hand sides `f(Ps)` have no variables and other arguments than `ts`
modulo `A`, and `f` is not a built-in operator. -/
theorem no_step {M : Module} {E : Engine} {f : Name} {os : List Obs} (hE : E.Sound M)
    (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none) (hO : ObsOk M)
    (hN : NegMod M) (hfn : f ≠ "-_") (hf : Plain M f) (hpf : PosOk M f)
    (heq : ∀ st ∈ M.eqs, topOp st.lhs = some f → ¬ IsOwise st ∧
      ∃ Ps, st.lhs = .app f Ps ∧ noVarsL Ps = true ∧ Ps.map (obs M) ≠ os)
    (hs : ∀ d ∈ M.ops, d.name = f → ¬ IsSpecial d) {t u : Term} (h : EqStep M E t u) :
    OnlyArgs M f os t → NoOther M f t → False := by
  induction h with
  | top h =>
    intro ho hn
    obtain ⟨st, he, ⟨hor, σ, hm⟩ | ⟨hor, g, as, htop, rfl⟩⟩ := eqTop_cases h
    · obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp (hr st he)
      have hEq : EqHead M g := .inl ⟨st, he, hg⟩
      have hpos := (axEq_pos (hp g hEq) hm.2).mp
        (lt_of_lt_of_le (by simp [ind]) (cnt_subst_head (ind g) σ hg))
      by_cases hgf : g = f
      · subst hgf
        obtain ⟨_, Ps, hl, hv, hne⟩ := heq st he hg
        have := (axEq_onlyArgs (os := os) hO hf hpf hm.2).mpr ho
        rw [hl, subst_noVars σ (.app g Ps) (by simpa [noVars] using hv)] at this
        exact hne ((onlyArgs_app.mp this).1 rfl)
      · by_cases hneg : g = "-_"
        · subst hneg
          obtain ⟨_, g', as, hl, ⟨d, hd, hdn, hsp, hct⟩, hne⟩ := hN.eqBelow _ he hg
          have hEq' : EqHead M g' := .inr ⟨d, hd, hdn, hsp, hct⟩
          have hgf' : g' ≠ f := fun h => hs d hd (hdn.trans h) hsp
          have h1 := hn.1 g' hEq' hgf' hne
          have h2 := (axEq_pos (hp g' hEq') hm.2).mp (by
            rw [hl]; simp [Term.subst, Term.substs, cnt, cntL, ind])
          omega
        · have := hn.1 g hEq hgf hneg; omega
    · have hEq : EqHead M g := .inl ⟨st, he, htop⟩
      by_cases hgf : g = f
      · subst hgf; exact (heq st he htop).1 hor
      · by_cases hneg : g = "-_"
        · subst hneg; exact (hN.eqBelow _ he htop).1 hor
        · have := hn.1 g hEq hgf hneg; have := pos_app_self g as; omega
  | builtin h =>
    intro _ hn
    obtain ⟨g, as, d, rfl, hd, hdn, hsp, hc⟩ := hE.builtin_special h
    have hEq : EqHead M g := .inr ⟨d, hd, hdn, hsp, hc⟩
    by_cases hgf : g = f
    · subst hgf; exact hs d hd hdn hsp
    · by_cases hneg : g = "-_"
      · subst hneg
        have h2 := hn.2
        simp only [NegOk, forall_const] at h2
        obtain ⟨⟨a, n, rfl, ha⟩, _⟩ := h2
        exact hE.neg_literal n ha h
      · have := hn.1 g hEq hgf hneg; have := pos_app_self g as; omega
  | cong _ ih =>
    rename_i a _ g xs ys _
    intro ho hn
    have hna := hn.2
    simp only [NegOk, negOkL_append, NegOkL] at hna
    refine ih ((onlyArgs_app.mp ho).2 a (by simp)) ⟨fun g' hg' hne hneg => ?_, hna.2.2.1⟩
    have := hn.1 g' hg' hne hneg
    have := cnt_le_cong (ind g') g xs ys a
    omega
  | ax hax _ ih =>
    intro ho hn
    exact ih ((axEq_onlyArgs hO hf hpf hax).mp ho) (axEq_noOther hN hp hax hn)

/-! ## Rules do not apply to representations -/

theorem enc_cnt {M : Module} {R : Rep} (hM : ModOk M R) {mo τ v t} (h : Enc R mo τ v t) {g : Name}
    (hg : R.encName g = false) : cnt (ind g) t = 0 :=
  cnt_zero (μ := ind g) (p := R.encName) (fun x hx => by
    simp only [ind]; split_ifs with hxg
    · subst hxg; simp [hg] at hx
    · rfl) t (enc_names hM h)

/-- A term in which no rule head occurs does not rewrite. -/
theorem star_stuck {M : Module} {E : Engine} (hp : ∀ g, RlHead M g → PosOk M g)
    (hr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) {t w : Term} (h : RJ M E (.star t w))
    (hc : ∀ g, RlHead M g → cnt (ind g) t = 0) : w = t := by
  cases h with
  | refl => rfl
  | trans h₁ _ =>
    cases h₁ with
    | step h₁ _ =>
      obtain ⟨g, hg, hpos⟩ := rjOne_head hp hr h₁
      have := hc g hg
      omega

/-! ## Values up to annotations -/

theorem sameVal_isVal : ∀ {v w : Exp}, SameVal v w → IsVal w → IsVal v
  | _, _, .num _, _ => .num _
  | _, _, .bool _, _ => .bool _
  | _, _, .text _, _ => .text _
  | _, _, .tup hl hs, hw => by
    cases hw with
    | tup _ hw =>
      refine .tup _ fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact sameVal_isVal (hs i hi (by omega)) (hw _ (List.getElem_mem _))
  | _, _, .inj _ _ _ _ hs, hw => by
    cases hw with
    | inj _ _ _ hw => exact .inj _ _ _ (sameVal_isVal hs hw)
  | _, _, .none, _ => .opt _ (by simp)
  | _, _, .some hs, hw => by
    cases hw with
    | opt _ hw => exact .opt _ (by simpa using sameVal_isVal hs (hw _ rfl))
  | _, _, .list hl hs, hw => by
    cases hw with
    | list _ hw =>
      refine .list _ fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact sameVal_isVal (hs i hi (by omega)) (hw _ (List.getElem_mem _))
  | _, _, .str _ _ hl ha hs, hw => by
    cases hw with
    | str _ _ hq hw =>
      refine .str _ _ (fun f hf => ?_) fun f hf => ?_
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        rw [(ha i hi (by omega)).2]; exact hq _ (List.getElem_mem _)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        exact sameVal_isVal (hs i hi (by omega)) (hw _ (List.getElem_mem _))

/-! ## Correctness of a closed definition -/

/-- A clause `CLAUSE [] p* => r` with its representations: `Ps` of the checked patterns and
`Rt` of the checked result. -/
structure Ent where
  ps : List Exp
  r : Exp
  Ps : List Term
  Rt : Term

def Ent.clause (e : Ent) : Clause := .mk [] (e.ps.map .exp) (.mk e.r [])

mutual
theorem vars_nil : ∀ t : Term, noVars t = true → t.vars = []
  | .var .., h => by simp [noVars] at h
  | .const .., _ => rfl
  | .app _ as, h => by rw [Term.vars]; exact varsL_nil as (by simpa [noVars] using h)
theorem varsL_nil : ∀ ts : List Term, noVarsL ts = true → Term.varsL ts = []
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noVarsL, Bool.and_eq_true] at h
    rw [Term.varsL, vars_nil t h.1, varsL_nil ts h.2]; rfl
end

theorem callTerm_vars (f : Name × Name) (ts : List Term) (h : noVarsL ts = true) :
    (callTerm f ts).vars = [] := by
  obtain ⟨f, s⟩ := f
  cases ts with
  | nil => rfl
  | cons t ts => exact varsL_nil _ h

/-- What `check` establishes for a definition `$x` made of closed clauses, translated to the
operator `f`. -/
structure ClosedOk (st : Store) (M : Module) (R : Rep) (inputs : List Typ) (x : Id)
    (f : Name × Name) (ps : List Param) (t : Typ) (ents : List Ent) : Prop where
  hl : lookupFun st x = some ⟨ps, t, ents.map Ent.clause⟩
  hne : ents ≠ []
  hexp : ∀ p ∈ ps, isExpParam p = true
  hin : ∀ y τ, Param.exp y τ ∈ ps → τ ∈ inputs
  hent : ∀ e ∈ ents, e.ps.length = (paramTypes ps).length ∧ (∀ p ∈ e.ps, Ck st p) ∧ Ck st e.r ∧
    e.Ps.length = e.ps.length ∧
    (∀ i (h₁ : i < (paramTypes ps).length) (h₂ : i < e.ps.length) (h₃ : i < e.Ps.length),
      Enc R .own (paramTypes ps)[i] (chk e.ps[i]) e.Ps[i]) ∧
    Enc R .own t (chk e.r) e.Rt ∧ noVarsL e.Ps = true ∧
    ∃ q ∈ M.eqs, q.lhs = callTerm f e.Ps ∧ q.rhs = e.Rt ∧ q.cond = [] ∧ ¬ IsOwise q
  hnodup : (ents.map (·.Ps)).Nodup
  hfeq : ∀ q ∈ M.eqs, topOp q.lhs = some f.1 → ¬ IsOwise q ∧ ∃ e ∈ ents, q.lhs = callTerm f e.Ps
  hplain : Plain M f.1
  hneg : f.1 ≠ "-_"
  hspec : ∀ d ∈ M.ops, d.name = f.1 → ¬ IsSpecial d
  hrl : ¬ RlHead M f.1
  hrlenc : ∀ g, RlHead M g → R.encName g = false

section
variable {st : Store} {M : Module} {E : Engine} {R : Rep} {c : Cert} {x : Id} {f : Name × Name}
  (hE : E.Sound M) (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none)
  (hrp : ∀ g, RlHead M g → PosOk M g) (hrr : ∀ r ∈ M.rls, topOp r.lhs ≠ none) (hR : RepWF R)
  (hMo : ModOk M R)
  (hh : ∀ g, EqHead M g → g ≠ "-_" → R.encName g = false) (hc : c.enc = Enc R .own)
  {ps : List Param} {t : Typ} {ents : List Ent} (h : ClosedOk st M R c.inputTypes x f ps t ents)

theorem nodup_map_inj {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, hn, a, ha, b, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd he.symm (hn.1 b hb')
    · subst hb'; exact absurd he (hn.1 a ha')
    · exact nodup_map_inj hn.2 a ha' b hb' he

include hE hp hr hrp hrr hR hMo hh hc h in
/-- **Step 9.** A closed definition is translated correctly. -/
theorem closed_correct (fr : Id → Prop) (bi : Builtins) : DefCorrect st M E fr bi c x f := by
  obtain ⟨hl, hne, hexp, hin, hent, hnodup, hfeq, hplain, hneg, hspec, hrl, hrlenc⟩ := h
  refine ⟨_, hl, hexp, hin, ?_⟩
  intro vs ts hlen ⟨hτ, hvt, hall⟩ _ v
  simp only at hlen hτ hall
  have henc : ∀ i (h₁ : i < (paramTypes ps).length) (h₂ : i < vs.length) (h₃ : i < ts.length),
      Enc R .own (paramTypes ps)[i] vs[i] ts[i] := fun i h₁ h₂ h₃ => hc ▸ hall i h₁ h₂ h₃
  have hv : ∀ w ∈ vs, IsVal w := by
    intro w hw; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact enc_val (henc i (by omega) hi (by omega))
  let Match' (e : Ent) : Prop := vs.map strip = e.ps.map strip
  -- a matching clause has the arguments' representations as patterns
  have L1 : ∀ e ∈ ents, Match' e → ts = e.Ps := by
    intro e he hm
    obtain ⟨hl₁, hps, _, hl₂, hP, _⟩ := hent e he
    obtain ⟨_, hi⟩ := map_getElem_eq hm
    refine List.ext_getElem (by omega) fun i h₁ h₂ => ?_
    have hs : SameVal vs[i] (chk e.ps[i]) :=
      strip_sameVal (hv _ (List.getElem_mem _)) (ck_val (hps _ (List.getElem_mem _)))
        (by rw [ck_strip (hps _ (List.getElem_mem _))]; exact hi i (by omega) (by omega))
    exact enc_det hR (henc i (by omega) (by omega) h₁) hs (hP i (by omega) (by omega) h₂)
  have L2 : ∀ e ∈ ents, ts.map (obs M) = e.Ps.map (obs M) → Match' e := by
    intro e he ho
    obtain ⟨hl₁, hps, _, hl₂, hP, _⟩ := hent e he
    obtain ⟨_, hi⟩ := map_getElem_eq ho
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    simp only [List.getElem_map]
    have hs := enc_inj hR hMo (henc i (by simp at h₁; omega) (by simpa using h₁) (by simp at h₁; omega))
      (hP i (by simp at h₁; omega) (by simpa using h₂) (by simp at h₂; omega))
      (hi i (by simp at h₁; omega) (by simp at h₂; omega))
    rw [sameVal_strip hs, ck_strip (hps _ (List.getElem_mem _))]
  -- Maude: a matching clause gives its result
  have L3 : ∀ e ∈ ents, Match' e → ∃ t₀, E.red (callTerm f ts) = some t₀ ∧ AxEq M e.Rt t₀ ∧
      ∀ w, RJ M E (.star t₀ w) → w = t₀ := by
    intro e he hm
    obtain ⟨_, _, _, _, _, hRt, hnv, q, hq, hql, hqr, hqc, hqo⟩ := hent e he
    have hstep : EqStep M E (callTerm f ts) e.Rt := by
      have := EqStep.top (E := E) (EqTop.ordinary (t := callTerm f ts) (σ := []) (σ' := []) hq hqo
        ⟨⟨fun _ _ _ h => by simp at h, fun x => by simp [hql, callTerm_vars f e.Ps hnv]⟩, by rw [subst_nil, hql, L1 e he hm]; exact .refl⟩
        (by rw [hqc]; exact .nil))
      rwa [subst_nil, hqr] at this
    have hcan := enc_canonical hMo hE hp hr hh hRt
    obtain ⟨t₀, hred, hax⟩ := hE.red_complete (.step hstep (.ax .refl)) hcan
    refine ⟨t₀, hred, hax, fun w hw => star_stuck hrp hrr hw fun g hg => ?_⟩
    have h0 := enc_cnt hMo hRt (hrlenc g hg)
    have := axEq_pos (hrp g hg) hax
    omega
  have hclause : ∀ e ∈ ents, e.clause ∈ ents.map Ent.clause := fun e he => List.mem_map_of_mem he
  have hmemE : ∀ {ps' : List Exp} {r' : Exp}, Clause.mk [] (ps'.map .exp) (.mk r' []) ∈ ents.map Ent.clause →
      ∃ e ∈ ents, e.ps = ps' ∧ e.r = r' := by
    intro ps' r' hm
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    simp only [Ent.clause, Clause.mk.injEq, ExpPrems.mk.injEq, true_and, and_true] at heq
    exact ⟨e, he, map_exp_inj heq.1, heq.2⟩
  -- IL: a matching clause gives its checked result
  have L4 : ∀ e ∈ ents, Match' e → CallEval fr bi st x (vs.map .exp) (chk e.r) := by
    intro e he hm
    refine callEval_complete hl (fun c' hc' => ?_) (fun ps' r' hm' hmatch => ?_) hv (hclause e he) hm
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc'
      obtain ⟨hl₁, hps, hr, _⟩ := hent e' he'
      exact ⟨e'.ps, e'.r, rfl, by omega, hps, hr⟩
    · obtain ⟨e', he', rfl, rfl⟩ := hmemE hm'
      have := nodup_map_inj hnodup e' he' e he ((L1 e' he' hmatch).symm.trans (L1 e he hm))
      rw [this]
  have L5 : ∀ v', CallEval fr bi st x (vs.map .exp) v' → ∃ e ∈ ents, Match' e ∧ strip v' = strip e.r := by
    intro v' hce
    have := callEval_sound hl (by simpa using hne) (fun c' hc' => ?_)
      (fun w hw => isVal_data (hv w hw)) hce
    · obtain ⟨ps', r', hm', hmatch, hs⟩ := this
      obtain ⟨e, he, rfl, rfl⟩ := hmemE hm'
      exact ⟨e, he, hmatch, hs⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc'
      obtain ⟨hl₁, hps, hr, _⟩ := hent e' he'
      exact ⟨e'.ps, e'.r, rfl, by omega, fun p hp => ck_patE (hps p hp), (ck_patE hr).1⟩
  constructor
  · rintro ⟨t₁, w, tv, hred, hstar, henc', hw⟩
    rw [hc] at henc'
    by_cases hex : ∃ e ∈ ents, Match' e
    · obtain ⟨e, he, hm⟩ := hex
      obtain ⟨t₀, hred₀, hax, hst⟩ := L3 e he hm
      rw [hred₀] at hred; cases hred
      obtain rfl := hst w hstar
      have hRt := (hent e he).2.2.2.2.2.1
      have hs := enc_inj hR hMo hRt henc' (axEq_obs hMo.obsOk (hax.trans hw))
      exact ⟨chk e.r, L4 e he hm,
        strip_sameVal (enc_val henc') (ck_val (hent e he).2.2.1) (sameVal_strip hs).symm⟩
    · exfalso
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
      -- some argument: with none, every clause matches
      have hpos : ts ≠ [] := by
        intro hts
        subst hts
        have hvs : vs = [] := List.length_eq_zero_iff.mp (by omega)
        subst hvs
        have : e₀.ps = [] := List.length_eq_zero_iff.mp (by have := (hent e₀ he₀).1; simp only [List.length_nil] at hτ; omega)
        exact hex ⟨e₀, he₀, by simp [Match', this]⟩
      have hcall : callTerm f ts = .app f.1 ts := by
        obtain ⟨f₁, f₂⟩ := f; cases ts with
        | nil => exact absurd rfl hpos
        | cons => rfl
      obtain ⟨_, _, _, _, _, _, _, q₀, hq₀, hql₀, _⟩ := hent e₀ he₀
      have hfEq : EqHead M f.1 := by
        refine .inl ⟨q₀, hq₀, ?_⟩
        rw [hql₀]
        obtain ⟨f₁, f₂⟩ := f
        cases hP : e₀.Ps with
        | nil => rfl
        | cons => rfl
      have hfpos := hp _ hfEq
      have hts0 : ∀ g, R.encName g = false → cntL (ind g) ts = 0 := by
        intro g hg
        have : ∀ u ∈ ts, cnt (ind g) u = 0 := by
          intro u hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact enc_cnt hMo (henc i (by omega) (by omega) hi) hg
        clear * - this
        induction ts with
        | nil => rfl
        | cons u ts ih =>
          simp only [cntL, this u (List.mem_cons_self ..), zero_add]
          exact ih fun u hu => this u (List.mem_cons_of_mem _ hu)
      rw [hcall] at hred
      have hax : AxEq M (.app f.1 ts) t₁ := by
        have hstar := hE.red_sound hred
        have key : ∀ u, AxEq M (.app f.1 ts) u → EqStar M E u t₁ → AxEq M (.app f.1 ts) t₁ := by
          intro u hu hs
          induction hs with
          | ax h' => exact hu.trans h'
          | step hstep _ ih =>
            exfalso
            refine no_step (os := ts.map (obs M)) hE hp hr hMo.obsOk hMo.neg hneg hplain hfpos
              (fun q hq htop => ?_) hspec hstep ?_ ?_
            · obtain ⟨ho, e, he, hql⟩ := hfeq q hq htop
              have hne' : e.Ps ≠ [] := by
                intro h0
                have h1 := (hent e he).2.2.2.1
                have h2 := (hent e he).1
                rw [h0, List.length_nil] at h1
                exact hpos (List.length_eq_zero_iff.mp (by omega))
              refine ⟨ho, e.Ps, ?_, (hent e he).2.2.2.2.2.2.1, fun ho' => hex ⟨e, he, L2 e he ho'.symm⟩⟩
              rw [hql]; obtain ⟨f₁, f₂⟩ := f
              cases hP : e.Ps with
              | nil => exact absurd hP hne'
              | cons => rfl
            · refine (axEq_onlyArgs hMo.obsOk hplain hfpos hu).mp ?_
              refine onlyArgs_app.mpr ⟨fun _ => rfl, fun a ha => onlyArgs_of_cnt a ?_⟩
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
              exact enc_cnt hMo (henc i (by omega) (by omega) hi) (hh _ hfEq hneg)
            · refine axEq_noOther hMo.neg hp hu ⟨fun g hg hgf hgn => ?_, ?_⟩
              · simp only [cnt, ind, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hgf)), hts0 g (hh g hg hgn)]
              · unfold NegOk
                refine ⟨fun h' => absurd h' hneg, negOkL_iff.mpr fun a ha => ?_⟩
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
                exact enc_negOk hMo (henc i (by omega) (by omega) hi)
        exact key _ .refl hstar
      have hw' := star_stuck hrp hrr hstar fun g hg => by
        have h1 := axEq_pos (hrp g hg) hax
        have h2 : cnt (ind g) (.app f.1 ts) = 0 := by
          have hgf : f.1 ≠ g := fun he => hrl (he ▸ hg)
          simp only [cnt, ind, ite_eq_right_iff.mpr (fun h => absurd h hgf), hts0 g (hrlenc g hg)]
        omega
      subst hw'
      have h1 := axEq_pos hfpos (hax.trans hw)
      have h2 := enc_cnt hMo henc' (hh _ hfEq hneg)
      have h3 := pos_app_self f.1 ts
      omega
  · rintro ⟨v', hce, hsv⟩
    obtain ⟨e, he, hm, hs⟩ := L5 v' hce
    obtain ⟨t₀, hred, hax, _⟩ := L3 e he hm
    have hvv := sameVal_isVal hsv hce.2
    have hs' : SameVal (chk e.r) v :=
      strip_sameVal (ck_val (hent e he).2.2.1) hvv
        (by rw [ck_strip (hent e he).2.2.1, ← hs, sameVal_strip hsv])
    refine ⟨t₀, t₀, e.Rt, hred, .refl, ?_, hax.symm⟩
    rw [hc]
    exact enc_sameVal (hent e he).2.2.2.2.2.1 hs'

end

end DefMaude
