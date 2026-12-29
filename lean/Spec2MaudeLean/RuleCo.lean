import Spec2MaudeLean.RuleTr

/-!
# Coercions between declared types keep values (step 13 of `PLAN.md`)

`SUB(e : instr <: admininstr)` rebuilds the value `e` at the wider type. For values without
records this is visibly the same value (`co_noStr`). For records (`LOAD t .. {ALIGN x, OFFSET y}`)
the result has the fields that the target type declares, so the target type is followed through
reduction and renaming: `Im τ t` says that `t` is a reduct of the declared type `τ`, up to the
names bound in it.

* `coId`: a value of a covered type keeps its shape under such a coercion.
* `co_head`: the coerced value is a case of the narrower type.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Values without records -/

theorem noStrL_iff : ∀ {es : List Exp}, noStrL es = true ↔ ∀ i (h : i < es.length), noStr es[i] = true
  | [] => by simp [noStrL]
  | e :: es => by
    simp only [noStrL, Bool.and_eq_true, noStrL_iff (es := es), List.length_cons]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact h1
      | succ i => exact h2 i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

theorem co_noStr (h : Co Fresh Bi S t₁ t₂ c w) : (noStr c = true ∨ noStr w = true) → w = c := by
  induction h with
  | refl => intro _; rfl
  | st₁ _ _ ih | st₂ _ _ ih | ren₁ _ _ _ ih | ren₂ _ _ _ ih => exact ih
  | none => intro _; rfl
  | some _ ih => intro h; simp only [noStr] at h; rw [ih h]
  | list hl _ ih | tup _ _ hl _ ih =>
    intro h
    simp only [noStr, noStrL_iff] at h
    congr 1
    refine List.ext_getElem hl.symm fun i h₁ h₂ => ?_
    first
    | exact ih i h₂ h₁ (h.imp (fun h => h i h₂) fun h => h i h₁)
    | exact ih i h₂ h₁ (by omega) (by omega) (h.imp (fun h => h i h₂) fun h => h i h₁)
  | inj _ _ _ ih => intro h; simp only [noStr] at h; rw [ih h]
  | str => intro h; simp [noStr] at h

mutual
/-- `F` are types whose values have no records. -/
def frB (F : List Id) : Typ → Bool
  | .op _ => true
  | .var x _ => F.contains x
  | .iter t _ => frB F t
  | .tup tbs => frBs F tbs
  | .match_ .. => false
def frBs (F : List Id) : List TypBind → Bool
  | [] => true
  | .mk _ t :: tbs => frB F t && frBs F tbs
end

theorem frBs_iff {F : List Id} : ∀ {tbs : List TypBind}, frBs F tbs = true → ∀ tb ∈ tbs, frB F tb.t = true
  | [], _, _, h => by cases h
  | .mk _ t :: tbs, h, tb, hm => by
    simp only [frBs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact frBs_iff h.2 _ hm

theorem frB_tup {F : List Id} {tbs : List TypBind} (h : frB F (.tup tbs) = true) : ∀ tb ∈ tbs, frB F tb.t = true :=
  frBs_iff (by simpa [frB] using h)

def FrOk (R : Rep) (F : List Id) : Prop :=
  ∀ x ∈ F, match R.shape x with
    | some (.syn t) => frB F t = true
    | some (.variant cs) => ∀ c ∈ cs, match c with
      | .ctor _ _ _ args _ => ∀ t ∈ args, frB F t = true
      | .transp _ t | .whole _ t => frB F t = true
      | .natw _ => True
    | _ => False

theorem enc_noStr {R : Rep} {F : List Id} (hF : FrOk R F) (h : Enc R mo τ v t) :
    frB F τ = true → noStr (strip v) = true := by
  have key : ∀ {es : List Exp}, (∀ i (h : i < es.length), noStr (strip es[i]) = true) → noStrL (stripL es) = true := by
    intro es h
    rw [stripL_eq, noStrL_iff]
    intro i hi
    simpa using h i (by simpa using hi)
  induction h with
  | nat | int | bool | none => intro _; rfl
  | list hl _ ih | plus _ hl _ ih =>
    intro hf; simp only [frB] at hf
    exact key fun i hi => ih i hi (by omega) hf
  | some _ ih => intro hf; simp only [frB] at hf; exact ih hf
  | tup hl₁ hl₂ _ ih =>
    intro hf
    exact key fun i hi => ih i hi (by omega) (by omega) (frB_tup hf _ (List.getElem_mem _))
  | syn hx _ ih =>
    intro hf; simp only [frB] at hf
    have := hF _ (by simpa using hf); rw [hx] at this; exact ih this
  | ctor _ hx hc he hl₁ hl₂ _ ih =>
    intro hf; simp only [frB] at hf
    have := hF _ (by simpa using hf); rw [hx] at this
    have h1 := this _ hc
    have h2 := fun i hi => ih i hi (by omega) (by omega) (h1 _ (List.getElem_mem _))
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact key h2
    · exact h2 0 (by simp)
  | transp _ hx hc _ ih =>
    intro hf; simp only [frB] at hf
    have := hF _ (by simpa using hf); rw [hx] at this
    simpa [strip, noStr, stripL, noStrL] using ih (this _ hc)
  | whole _ hx hc _ ih =>
    intro hf; simp only [frB] at hf
    have := hF _ (by simpa using hf); rw [hx] at this
    exact ih (this _ hc)
  | natw => intro _; rfl
  | str _ hx => intro hf; simp only [frB] at hf; have := hF _ (by simpa using hf); rw [hx] at this; exact this.elim
  | elemSeq _ _ ih | elemNat _ _ ih | elemOther _ _ ih | fieldNat _ _ ih | fieldOther _ _ ih => exact ih

/-! ## Following a declared type -/

inductive ImK where
  | t (a b : Typ)
  | d (a b : DefTyp)

/-- `Im (.t τ t)`: `t` is a reduct of the declared type `τ`, up to bound names. `N` are the
followed type names; nothing is said about the types in `Fr`. -/
inductive Im (S : Store) (N : List Id) (Fr : Typ → Prop) : ImK → Prop
  | free (h : Fr τ) : Im S N Fr (.t τ t)
  | op : Im S N Fr (.t (.op o) (.op o))
  | var (hx : x ∈ N) : Im S N Fr (.t (.var x []) (.var x []))
  | mtch (hx : x ∈ N) (hl : lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩) (h : Im S N Fr (.d dt dt')) :
      Im S N Fr (.t (.var x []) (.match_ x [] [.mk [] [] dt']))
  | syn (hx : x ∈ N) (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t₀)]⟩) (h : Im S N Fr (.t t₀ t)) :
      Im S N Fr (.t (.var x []) t)
  | iter (hi : it = .star ∨ it = .quest) (h : Im S N Fr (.t t t')) : Im S N Fr (.t (.iter t it) (.iter t' it))
  | tup {tbs tbs' : List TypBind} (hl : tbs.length = tbs'.length)
      (h : ∀ i (h₁ : i < tbs.length) (h₂ : i < tbs'.length), Im S N Fr (.t tbs[i].t tbs'[i].t)) :
      Im S N Fr (.t (.tup tbs) (.tup tbs'))
  | alias_ (h : Im S N Fr (.t t t')) : Im S N Fr (.d (.alias_ t) (.alias_ t'))
  | variant {tcs tcs' : List TypCase} (hl : tcs.length = tcs'.length)
      (hm : ∀ i (h₁ : i < tcs.length) (h₂ : i < tcs'.length), tcs'[i].m = tcs[i].m)
      (h : ∀ i (h₁ : i < tcs.length) (h₂ : i < tcs'.length), Im S N Fr (.t tcs[i].tp.t tcs'[i].tp.t)) :
      Im S N Fr (.d (.variant tcs) (.variant tcs'))
  | struct {tfs tfs' : List TypField} (hl : tfs.length = tfs'.length)
      (ha : ∀ i (h₁ : i < tfs.length) (h₂ : i < tfs'.length), tfs'[i].a = tfs[i].a)
      (h : ∀ i (h₁ : i < tfs.length) (h₂ : i < tfs'.length), Im S N Fr (.t tfs[i].tp.t tfs'[i].tp.t)) :
      Im S N Fr (.d (.struct tfs) (.struct tfs'))

/-- The followed types have one definition without parameters. -/
def ImOk (S : Store) (N : List Id) (Fr : Typ → Prop) : Prop :=
  ∀ x ∈ N, ∃ dt, lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩ ∧ Im S N Fr (.d dt dt)

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {N : List Id} {Fr : Typ → Prop}

theorem argmatch_nil (h : Holds Fresh Bi (.stepArgmatch S qs [] s qs' r)) : False := by
  generalize hj : J.stepArgmatch S qs [] s qs' r = j at h
  cases h with
  | stepArgmatch_plain h | stepArgmatch_plain_fail h =>
    cases hj; generalize hj : J.stepArgmatchPlain S _ _ = j at h; cases h <;> cases hj
  | _ => simp at hj

/-- A definition without parameters does not step. -/
theorem inst_nil {i : Inst} (h : Holds Fresh Bi (.stepInst S (.mk [] [] dt) (some i))) : False := by
  cases h with
  | stepInst_INST_ctx1 hn | stepInst_INST_ctx2 hn => simp at hn

theorem im_step (hN : ImOk S N Fr) (h : Im S N Fr k) : ∀ {τ t t'}, k = .t τ t →
    Holds Fresh Bi (.stepTyp S t (some t')) → Im S N Fr (.t τ t') := by
  induction h with
  | free h => intro _ _ _ hk _; cases hk; exact .free h
  | op => intro _ _ _ hk h; cases hk; cases h
  | var hx =>
    intro _ _ _ hk h; cases hk
    cases h with
    | stepTyp_VAR_apply hl =>
      obtain ⟨dt, h1, h2⟩ := hN _ hx
      rw [h1] at hl; cases hl; exact .mtch hx h1 h2
    | stepTyp_VAR_ctx hn => simp at hn
  | mtch hx hl h ih =>
    intro _ _ _ hk h'; cases hk
    cases h' with
    | stepTyp_MATCH_alias => cases h with | alias_ h => exact .syn hx hl h
    | stepTyp_MATCH_match _ h => exact (argmatch_nil h).elim
    | stepTyp_MATCH_match_fail _ h => exact (argmatch_nil h).elim
    | stepTyp_MATCH_guess _ _ _ _ _ _ _ _ _ _ _ _ hne => exact (hne rfl).elim
    | stepTyp_MATCH_ctx1 hn => simp at hn
    | stepTyp_MATCH_ctx2 hn h =>
      have h0 := List.mem_of_getElem? hn
      simp only [List.mem_singleton] at h0; subst h0; exact (inst_nil h).elim
  | syn hx hl _ ih => intro _ _ _ hk h; cases hk; exact .syn hx hl (ih rfl h)
  | iter hi _ ih =>
    intro _ _ _ hk h; cases hk
    cases h with | stepTyp_ITER_ctx h => exact .iter hi (ih rfl h)
  | @tup tbs tbs' hl h ih =>
    intro _ _ _ hk h'; cases hk
    cases h' with
    | @stepTyp_TUP_ctx _ _ y _ _ n hn h' =>
      refine .tup (by simp [hl]) fun i h₁ h₂ => ?_
      rw [List.getElem_set]
      split
      · rename_i hi; subst hi
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp hn
        exact ih n h₁ h3 rfl (by rw [h4]; exact h')
      · exact h i h₁ (by simpa using h₂)
  | alias_ | variant | struct => intro _ _ _ hk; cases hk

/-- What renaming keeps. -/
def ImS (S : Store) (N : List Id) (Fr : Typ → Prop) : SJ → Prop
  | .typ s t t' => s.typ = [] → ∀ τ, Im S N Fr (.t τ t) → Im S N Fr (.t τ t')
  | .deftyp s t t' => s.typ = [] → ∀ τ, Im S N Fr (.d τ t) → Im S N Fr (.d τ t')
  | .typfield s f f' => s.typ = [] → f'.a = f.a ∧ ∀ τ, Im S N Fr (.t τ f.tp.t) → Im S N Fr (.t τ f'.tp.t)
  | .typcase s f f' => s.typ = [] → f'.m = f.m ∧ ∀ τ, Im S N Fr (.t τ f.tp.t) → Im S N Fr (.t τ f'.tp.t)
  | .typprems s f f' => s.typ = [] → ∀ τ, Im S N Fr (.t τ f.t) → Im S N Fr (.t τ f'.t)
  | .typbind s f f' => s.typ = [] → ∀ τ, Im S N Fr (.t τ f.t) → Im S N Fr (.t τ f'.t)
  | .refreshTyp t t' _ => ∀ τ, Im S N Fr (.t τ t) → Im S N Fr (.t τ t')
  | .refreshTypbinds tbs tbs' _ => tbs.length = tbs'.length ∧ ∀ i (h₁ : i < tbs.length) (h₂ : i < tbs'.length),
      ∀ τ, Im S N Fr (.t τ tbs[i].t) → Im S N Fr (.t τ tbs'[i].t)
  | .inst s i i' => s.typ = [] → ∀ dt, i = .mk [] [] dt → ∃ dt', i' = .mk [] [] dt' ∧
      ∀ τ, Im S N Fr (.d τ dt) → Im S N Fr (.d τ dt')
  | _ => True

/-- A type of a shape that has only the listed images. -/
theorem im_iter_inv (h : Im S N Fr k) : ∀ {τ t it}, k = .t τ (.iter t it) → ∀ {t'}, (it = .star ∨ it = .quest →
    (∀ τ, Im S N Fr (.t τ t) → Im S N Fr (.t τ t'))) → ∀ {it'}, (it = .star ∨ it = .quest → it' = it) →
    Im S N Fr (.t τ (.iter t' it')) := by
  induction h with
  | free h => intro _ _ _ hk; cases hk; intro _ _ _ _; exact .free h
  | syn hx hl _ ih => intro _ _ _ hk; cases hk; intro _ h1 _ h2; exact .syn hx hl (ih rfl h1 h2)
  | iter hi h _ => intro _ _ _ hk; cases hk; intro _ h1 _ h2; obtain rfl := h2 hi; exact .iter hi (h1 hi _ h)
  | _ => intro _ _ _ hk; cases hk

theorem im_tup_inv (h : Im S N Fr k) : ∀ {τ tbs}, k = .t τ (.tup tbs) → ∀ {tbs' : List TypBind},
    tbs.length = tbs'.length → (∀ i (h₁ : i < tbs.length) (h₂ : i < tbs'.length),
      ∀ τ, Im S N Fr (.t τ tbs[i].t) → Im S N Fr (.t τ tbs'[i].t)) → Im S N Fr (.t τ (.tup tbs')) := by
  induction h with
  | free h => intro _ _ hk; cases hk; intro _ _ _; exact .free h
  | syn hx hl _ ih => intro _ _ hk; cases hk; intro _ h1 h2; exact .syn hx hl (ih rfl h1 h2)
  | tup hl h _ =>
    intro _ _ hk; cases hk; intro _ h1 h2
    exact .tup (by omega) fun i a b => h2 i (by omega) b _ (h i a (by omega))
  | _ => intro _ _ hk; cases hk

theorem im_match_inv (h : Im S N Fr k) : ∀ {τ x as insts}, k = .t τ (.match_ x as insts) → ∀ {as' : List Arg}
    {insts' : List Inst}, as.length = as'.length → insts.length = insts'.length →
    (∀ i (h₁ : i < insts.length) (h₂ : i < insts'.length), ∀ dt, insts[i] = .mk [] [] dt → ∃ dt', insts'[i] = .mk [] [] dt' ∧
      ∀ τ, Im S N Fr (.d τ dt) → Im S N Fr (.d τ dt')) → Im S N Fr (.t τ (.match_ x as' insts')) := by
  induction h with
  | free h => intro _ _ _ _ hk; cases hk; intro _ _ _ _ _; exact .free h
  | syn hx hl _ ih => intro _ _ _ _ hk; cases hk; intro _ _ h1 h2 h3; exact .syn hx hl (ih rfl h1 h2 h3)
  | mtch hx hl h _ =>
    intro _ _ _ _ hk; cases hk; intro as' insts' h1 h2 h3
    match as', insts', h1, h2 with
    | [], [i], _, _ =>
      obtain ⟨dt', h4, h5⟩ := h3 0 (by simp) (by simp) _ rfl
      simp at h4; subst h4
      exact .mtch hx hl (h5 _ h)
  | _ => intro _ _ _ _ hk; cases hk

theorem im_subst {j : SJ} (h : SubstR Fresh j) : ImS S N Fr j := by
  induction h
  all_goals try exact trivial
  all_goals simp only [ImS] at *
  case refreshTyp_VAR | refreshTyp_optyp | refreshTyp_ITER | refreshTyp_MATCH => intro _ h; exact h
  case refreshTyp_TUP ih => intro τ h; exact im_tup_inv h rfl ih.1 ih.2
  case refreshTypbinds_nil => simp
  case refreshTypbinds_cons tb₁ tb₁' s₁ tbs ubs tbs' s h₁ hl _ _ ih₂ ih₃ =>
    have hs : s₁.typ = [] ∧ tb₁'.t = tb₁.t := by
      cases tb₁; obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h₁; exact ⟨rfl, rfl⟩
    refine ⟨by simp [hl, ih₃.1], fun i h₁ h₂ τ h => ?_⟩
    cases i with
    | zero => simpa [hs.2] using h
    | succ i =>
      simp only [List.getElem_cons_succ] at h ⊢
      simp only [List.length_cons] at h₁ h₂
      exact ih₃.2 i (by omega) (by omega) _ (ih₂ i (by omega) (by omega) hs.1 _ h)
  case typ_VAR_subst h _ => intro hs; rw [hs] at h; cases h
  case typ_VAR x as s as' hn hl h _ =>
    intro hs τ h
    have : ∀ {k}, Im S N Fr k → ∀ {τ}, k = .t τ (.var x as) → Im S N Fr (.t τ (.var x as')) := by
      intro k h
      induction h with
      | free h => intro _ hk; cases hk; exact .free h
      | syn hx hl _ ih => intro _ hk; cases hk; exact .syn hx hl (ih rfl)
      | var hx => intro _ hk; cases hk; obtain rfl := List.eq_nil_of_length_eq_zero hl.symm; exact .var hx
      | _ => intro _ hk; cases hk
    exact this h rfl
  case typ_optyp => intro _ _ h; exact h
  case typ_TUP hl _ ih => intro hs τ h; exact im_tup_inv h rfl hl fun i a b => ih i a b hs
  case typ_ITER h₁ _ h₃ ih _ =>
    intro hs τ h
    obtain ⟨h1, h2⟩ := refreshIter_inv h₁
    refine im_iter_inv h rfl (fun _ => ih (by show _ ++ _ = _; rw [hs, h1]; rfl)) fun hi => ?_
    rcases h2 with ⟨rfl, -, -⟩ | ⟨_, _, _, rfl, -⟩
    · rcases hi with rfl | rfl <;> (cases h₃; rfl)
    · simp at hi
  case typ_MATCH hl _ hl' _ _ ih =>
    intro hs τ h; exact im_match_inv h rfl hl hl' fun i a b => ih i a b hs
  case deftyp_ALIAS ih => intro hs τ h; cases h with | alias_ h => exact .alias_ (ih hs _ h)
  case deftyp_STRUCT hl _ ih =>
    intro hs τ h
    cases h with
    | struct hl' ha h =>
      exact .struct (by omega) (fun i a b => ((ih i (by omega) b hs).1).trans (ha i a (by omega)))
        fun i a b => (ih i (by omega) b hs).2 _ (h i a (by omega))
  case deftyp_VARIANT hl _ ih =>
    intro hs τ h
    cases h with
    | variant hl' ha h =>
      exact .variant (by omega) (fun i a b => ((ih i (by omega) b hs).1).trans (ha i a (by omega)))
        fun i a b => (ih i (by omega) b hs).2 _ (h i a (by omega))
  case typfield ih => intro hs; exact ⟨rfl, ih hs⟩
  case typcase ih => intro hs; exact ⟨rfl, ih hs⟩
  case typbind ih => intro hs; exact ih hs
  case typprems ih₁ _ _ ih₄ _ _ => intro hs τ h; exact ih₄ hs _ (ih₁ _ h)
  case inst h₁ _ hl _ hl' _ _ _ _ _ ih =>
    intro hs dt hi
    cases hi
    cases h₁
    obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
    obtain rfl := List.eq_nil_of_length_eq_zero hl'.symm
    exact ⟨_, rfl, ih (by show _ ++ _ = _; rw [hs]; rfl)⟩

/-! ## Covered values keep their shape -/

/-- The declared payload type `t` of a case, seen by the representation table. -/
def PayOk (t : Typ) : Case → Prop
  | .ctor _ _ _ args tupled => (tupled = true ∧ ∃ tbs, t = .tup tbs ∧ args = tbs.map (·.t)) ∨
      (tupled = false ∧ args = [t])
  | .transp _ t' => ∃ x, t = .tup [.mk x t']
  | .whole _ t' => t' = t
  | .natw _ => False

/-- The table agrees with the declarations of the followed types. -/
def TabOk (S : Store) (R : Rep) (N : List Id) : Prop :=
  ∀ x ∈ N, ∀ dt, lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩ → match dt with
    | .alias_ t => R.shape x = some (.syn t)
    | .variant tcs => ∃ cs, R.shape x = some (.variant cs) ∧ (∀ c ∈ cs, ∀ tc ∈ tcs, tc.m = c.m → PayOk tc.tp.t c)
    | .struct tfs => R.shape x = some (.struct (tfs.map fun f => (f.a, f.tp.t)))

/-- A payload: a covered value, or a tuple of them. -/
def EP (R : Rep) (τ : Typ) (e : Exp) : Prop :=
  match τ with
  | .tup tbs => ∃ es, e = .tup es ∧ es.length = tbs.length ∧
      ∀ i (h₁ : i < es.length) (h₂ : i < tbs.length), ∃ t, Enc R .own tbs[i].t es[i] t
  | τ => ∃ t, Enc R .own τ e t

theorem enc_own (h : Enc R mo τ v t) : ∃ t, Enc R .own τ v t := by
  cases mo with
  | own => exact ⟨_, h⟩
  | elem => cases h <;> exact ⟨_, ‹_›⟩
  | field => cases h <;> exact ⟨_, ‹_›⟩

theorem EP.of (h : Enc R mo τ v t) : EP R τ v := by
  obtain ⟨t, h⟩ := enc_own h
  unfold EP
  split
  · cases h with | tup hl₁ hl₂ h' => exact ⟨_, rfl, hl₁, fun i a b => enc_own (h' i a b (by omega))⟩
  · exact ⟨_, h⟩

theorem ep_free {F : List Id} (hF : FrOk R F) (h : EP R τ v) (hf : frB F τ = true) : noStr (strip v) = true := by
  unfold EP at h
  split at h
  · obtain ⟨es, rfl, hl, h⟩ := h
    simp only [strip, noStr, stripL_eq, noStrL_iff]
    intro i hi
    simp only [List.length_map] at hi
    obtain ⟨t, h⟩ := h i hi (by omega)
    simpa using enc_noStr hF h (frB_tup hf _ (List.getElem_mem _))
  · obtain ⟨t, h⟩ := h; exact enc_noStr hF h hf

theorem ep_syn (hx : R.shape x = some (.syn t)) (h : EP R (.var x as) v) : EP R t v := by
  obtain ⟨u, h⟩ := h
  cases h with
  | syn hx' h => rw [hx] at hx'; cases hx'; exact .of h
  | ctor _ hx' | transp _ hx' | whole _ hx' | natw _ _ hx' | str _ hx' => rw [hx] at hx'; cases hx'

/-- The payload of a covered value of a followed variant. -/
theorem ep_case {cs : List Case} (hx : R.shape x = some (.variant cs)) (h : EP R (.var x as) v) :
    ∃ t m e, v = .inj t m e (some trueqpr) ∧ ∃ c ∈ cs, c.m = m ∧ ∀ t', PayOk t' c → EP R t' e := by
  obtain ⟨u, h⟩ := h
  cases h with
  | syn hx' | str _ hx' => rw [hx] at hx'; cases hx'
  | natw _ _ hx' hc =>
    rw [hx] at hx'; cases hx'; exact ⟨_, _, _, rfl, _, hc, rfl, fun t' h => h.elim⟩
  | whole _ hx' hc h =>
    rw [hx] at hx'; cases hx'; exact ⟨_, _, _, rfl, _, hc, rfl, fun t' ht => by cases ht; exact .of h⟩
  | transp _ hx' hc h =>
    rw [hx] at hx'; cases hx'
    refine ⟨_, _, _, rfl, _, hc, rfl, ?_⟩
    rintro t' ⟨x, rfl⟩
    exact ⟨_, rfl, rfl, fun i h₁ h₂ => by simp at h₁; subst h₁; exact ⟨_, h⟩⟩
  | ctor _ hx' hc he hl₁ hl₂ h =>
    rw [hx] at hx'; cases hx'
    refine ⟨_, _, _, rfl, _, hc, rfl, ?_⟩
    rintro t' (⟨rfl, tbs, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases he with ⟨-, rfl⟩ | ⟨h, -⟩
      · refine ⟨_, rfl, by simpa using hl₁, fun i a b => ?_⟩
        have := h i a (by simpa using b) (by omega)
        simp only [List.getElem_map] at this
        exact ⟨_, this⟩
      · cases h
    · rcases he with ⟨h, -⟩ | ⟨-, rfl⟩
      · cases h
      · exact .of (h 0 (by simp) (by simp) (by simp at hl₂; omega))

variable {R : Rep} {F : List Id}

/-- Coercing a covered value of type `τ` into `τ` changes nothing. -/
theorem co_keep (hF : FrOk R F) (hN : ImOk S N fun τ => frB F τ = true) (hT : TabOk S R N)
    (h : Co Fresh Bi S t₁ t₂ c w) : ∀ τ v, Im S N (fun τ => frB F τ = true) (.t τ t₂) → EP R τ v → c = strip v → w = c := by
  -- through the aliases of `τ`
  have al : ∀ {k}, Im S N (fun τ => frB F τ = true) k → ∀ {τ t v}, k = .t τ t → EP R τ v →
      noStr (strip v) = true ∨ ∃ τ', EP R τ' v ∧ Im S N (fun τ => frB F τ = true) (.t τ' t) ∧
        ∀ x, τ' = .var x [] → t = .var x [] ∨ ∃ dt dt', t = .match_ x [] [.mk [] [] dt'] ∧ x ∈ N ∧
          lookupTyp S x = some ⟨[], [.mk [] [] dt]⟩ ∧ Im S N (fun τ => frB F τ = true) (.d dt dt') := by
    intro k h
    induction h with
    | free h => intro _ _ _ hk hv; cases hk; exact .inl (ep_free hF hv h)
    | syn hx hl _ ih => intro _ _ _ hk hv; cases hk; exact ih rfl (ep_syn (hT _ hx _ hl) hv)
    | op => intro _ _ _ hk hv; cases hk; exact .inr ⟨_, hv, .op, by intro _ h; cases h⟩
    | var hx => intro _ _ _ hk hv; cases hk; exact .inr ⟨_, hv, .var hx, by intro _ h; cases h; exact .inl rfl⟩
    | mtch hx hl h => intro _ _ _ hk hv; cases hk; exact .inr ⟨_, hv, .mtch hx hl h, by
        intro _ h'; cases h'; exact .inr ⟨_, _, rfl, hx, hl, h⟩⟩
    | iter hi h => intro _ _ _ hk hv; cases hk; exact .inr ⟨_, hv, .iter hi h, by intro _ h; cases h⟩
    | tup hl h => intro _ _ _ hk hv; cases hk; exact .inr ⟨_, hv, .tup hl h, by intro _ h; cases h⟩
    | _ => intro _ _ _ hk; cases hk
  induction h with
  | refl => intro _ _ _ _ _; rfl
  | st₁ _ _ ih | ren₁ _ _ _ ih => exact ih
  | st₂ h _ ih => intro τ v hi; exact ih τ v (im_step hN hi rfl h)
  | ren₂ hs h _ ih => intro τ v hi; exact ih τ v (im_subst h hs _ hi)
  | none => intro _ _ _ _ _; rfl
  | @some t₁ t₂ c w h ih =>
    intro τ v hi hv hc
    rcases al hi rfl hv with hn | ⟨τ', hv, hi, hx⟩
    · exact co_noStr (.some h) (.inl (hc ▸ hn))
    · cases hi with
      | free h' => exact co_noStr (.some h) (.inl (hc ▸ ep_free hF hv h'))
      | syn => rcases hx _ rfl with h | ⟨_, _, h, _⟩ <;> cases h
      | iter _ hi =>
        obtain ⟨t, hv⟩ := hv
        cases hv with
        | none => simp [strip] at hc
        | some h' => simp only [strip, Exp.opt.injEq, Option.some.injEq] at hc; rw [ih _ _ hi (.of h') hc]
  | @list cs ws t₁ t₂ hl h ih =>
    intro τ v hi hv hc
    rcases al hi rfl hv with hn | ⟨τ', hv, hi, hx⟩
    · exact co_noStr (.list hl h) (.inl (hc ▸ hn))
    · cases hi with
      | free h' => exact co_noStr (.list hl h) (.inl (hc ▸ ep_free hF hv h'))
      | syn => rcases hx _ rfl with h | ⟨_, _, h, _⟩ <;> cases h
      | iter _ hi =>
        obtain ⟨t, hv⟩ := hv
        cases hv with
        | list hl' h' =>
          simp only [strip, stripL_eq, Exp.list.injEq] at hc
          subst hc
          congr 1
          refine List.ext_getElem hl.symm fun i h₁ h₂ => ih i h₂ h₁ _ _ hi (.of (h' i (by simpa using h₂) ?_)) (by simp)
          simp at h₂; omega
  | @tup cs tbs₁ tbs₂ ws hl₁ hl₂ hl h ih =>
    intro τ v hi hv hc
    rcases al hi rfl hv with hn | ⟨τ', hv, hi, hx⟩
    · exact co_noStr (.tup hl₁ hl₂ hl h) (.inl (hc ▸ hn))
    · cases hi with
      | free h' => exact co_noStr (.tup hl₁ hl₂ hl h) (.inl (hc ▸ ep_free hF hv h'))
      | syn => rcases hx _ rfl with h | ⟨_, _, h, _⟩ <;> cases h
      | tup hl' hi =>
        obtain ⟨es, rfl, hl'', hv⟩ := hv
        simp only [strip, stripL_eq, Exp.tup.injEq] at hc
        subst hc
        simp only [List.length_map] at hl₁ hl₂ hl
        congr 1
        refine List.ext_getElem (by simpa using hl.symm) fun i h₁ h₂ => ?_
        obtain ⟨t, hv⟩ := hv i (by simpa using h₂) (by omega)
        exact ih i h₂ h₁ (by omega) (by omega) _ _ (hi i (by omega) (by omega)) (.of hv) (by simp)
  | inj h₁ h₂ h ih =>
    intro τ v hi hv hc
    rcases al hi rfl hv with hn | ⟨τ', hv, hi, hx⟩
    · exact co_noStr (.inj (x₁ := "") (x₂ := "") h₁ h₂ h) (.inl (hc ▸ hn))
    · cases hi with
      | free h' => exact co_noStr (.inj (x₁ := "") (x₂ := "") h₁ h₂ h) (.inl (hc ▸ ep_free hF hv h'))
      | syn hx' hl h =>
        rcases hx _ rfl with h | ⟨dt, dt', h, _, hl', _⟩
        · cases h
        · rw [hl] at hl'; cases hl'; cases h; rename_i hd; cases hd
      | mtch hxN hl hd =>
        cases hd with
        | @variant tcs _ hl' hm hi =>
          obtain ⟨cs, hs, hp⟩ := hT _ hxN _ hl
          obtain ⟨t, m', e, rfl, c', hc', hm', hv'⟩ := ep_case hs hv
          simp only [strip, Exp.inj.injEq, true_and, and_true] at hc
          obtain ⟨rfl, rfl⟩ := hc
          obtain ⟨i, hi', hie⟩ := List.getElem_of_mem h₂
          have hmi := hm i (by omega) hi'
          have hii := hi i (by omega) hi'
          rw [hie] at hmi hii
          simp only [TypCase.m, TypCase.tp, TypPrems.t] at hmi hii
          rw [ih _ _ hii (hv' _ (hp c' hc' _ (List.getElem_mem _) (hmi.symm.trans hm'.symm))) rfl]
  | str hl₁ hl₂ hl hsel h ih =>
    intro τ v hi hv hc
    rcases al hi rfl hv with hn | ⟨τ', hv, hi, hx⟩
    · exact co_noStr (.str (x₁ := "") (x₂ := "") hl₁ hl₂ hl hsel h) (.inl (hc ▸ hn))
    · cases hi with
      | free h' => exact co_noStr (.str (x₁ := "") (x₂ := "") hl₁ hl₂ hl hsel h) (.inl (hc ▸ ep_free hF hv h'))
      | syn hx' hl h =>
        rcases hx _ rfl with h | ⟨dt, dt', h, _, hl', _⟩
        · cases h
        · rw [hl] at hl'; cases hl'; cases h; rename_i hd; cases hd
      | mtch hxN hlk hd =>
        cases hd with
        | @struct tfs _ hl' ha hi =>
          have hs : R.shape _ = some (.struct (tfs.map fun f => (f.a, f.tp.t))) := hT _ hxN _ hlk
          obtain ⟨u, hv⟩ := hv
          cases hv with
          | syn hs' | ctor _ hs' | transp _ hs' | whole _ hs' | natw _ _ hs' => rw [hs] at hs'; cases hs'
          | @str _ _ fs efs ts t hs' hl₃ hl₄ hat hv =>
            rw [hs] at hs'; cases hs'
            simp only [strip, stripF_eq, Exp.str.injEq, true_and] at hc
            simp only [List.length_map] at hl₃
            have hlen := congrArg List.length hc
            simp only [List.length_zipWith, List.length_map] at hlen
            congr 1
            refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
            have hci := List.getElem_of_eq hc h₂
            simp only [List.length_zipWith] at h₁ h₂
            simp only [List.getElem_zipWith, List.getElem_map, stripFd, ExpField.mk.injEq, and_true] at hci ⊢
            have hat' := (hat i (by omega) (by simp; omega)).1
            have hv' := hv i (by omega) (by simp; omega) (by omega)
            simp only [List.getElem_map] at hat' hv'
            refine ⟨by rw [ha i (by omega) (by omega), hci.1, hat'], ?_⟩
            exact ih i (by omega) (by omega) (by omega) (by omega) (by omega) _ _ (hi i (by omega) (by omega)) (.of hv') hci.2

/-- `CoOk` for the declared types in `N`. -/
theorem coOk (hF : FrOk R F) (hN : ImOk S N fun τ => frB F τ = true) (hT : TabOk S R N)
    (hx : x₂ ∈ N) (hs : SubTy S R x₁ x₂) : CoOk Fresh Bi S R x₁ x₂ := fun v _ _ he h =>
  co_keep hF hN hT h _ v (.var hx) (.of (hs.enc he)) rfl

/-! ## The case of a coerced value -/

theorem im_head {x : Id} {tcs : List TypCase} (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩)
    (h : Im S [x] (fun τ => τ ≠ .var x []) (.t (.var x []) t)) :
    t = .var x [] ∨ ∃ tcs', t = .match_ x [] [.mk [] [] (.variant tcs')] ∧ ∀ tc' ∈ tcs', ∃ tc ∈ tcs, tc.m = tc'.m := by
  cases h with
  | free h => exact absurd rfl h
  | var => exact .inl rfl
  | syn _ hl' => rw [hl] at hl'; cases hl'
  | mtch _ hl' h =>
    rw [hl] at hl'; cases hl'
    cases h with
    | variant hl' hm _ =>
      refine .inr ⟨_, rfl, fun tc' h => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨_, List.getElem_mem (by omega), (hm i (by omega) hi).symm⟩

theorem imOk_one {x : Id} {tcs : List TypCase} (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩)
    (hv : ∀ tc ∈ tcs, tc.tp.t ≠ .var x []) : ImOk S [x] (fun τ => τ ≠ .var x []) := by
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact ⟨_, hl, .variant rfl (fun _ _ _ => rfl) fun i a _ => .free (hv _ (List.getElem_mem _))⟩

/-- A coercion between two different declared variants keeps the case, which both types have. -/
theorem co_head {x₁ x₂ : Id} {tcs₁ tcs₂ : List TypCase} (hne : x₁ ≠ x₂)
    (hl₁ : lookupTyp S x₁ = some ⟨[], [.mk [] [] (.variant tcs₁)]⟩) (hv₁ : ∀ tc ∈ tcs₁, tc.tp.t ≠ .var x₁ [])
    (hl₂ : lookupTyp S x₂ = some ⟨[], [.mk [] [] (.variant tcs₂)]⟩) (hv₂ : ∀ tc ∈ tcs₂, tc.tp.t ≠ .var x₂ [])
    (h : Co Fresh Bi S (.var x₁ []) (.var x₂ []) c w) :
    ∃ m c' w', c = .inj dT m c' none ∧ w = .inj dT m w' none ∧ ∃ tc ∈ tcs₁, tc.m = m := by
  have key : ∀ {t₁ t₂ c w}, Co Fresh Bi S t₁ t₂ c w → Im S [x₁] (fun τ => τ ≠ .var x₁ []) (.t (.var x₁ []) t₁) →
      Im S [x₂] (fun τ => τ ≠ .var x₂ []) (.t (.var x₂ []) t₂) →
      ∃ m c' w', c = .inj dT m c' none ∧ w = .inj dT m w' none ∧ ∃ tc ∈ tcs₁, tc.m = m := by
    intro t₁ t₂ c w h
    induction h with
    | refl =>
      intro h1 h2
      rcases im_head hl₁ h1 with rfl | ⟨_, rfl, _⟩ <;> rcases im_head hl₂ h2 with h | ⟨_, h, _⟩ <;> cases h <;>
        exact absurd rfl hne
    | st₁ h _ ih => intro h1 h2; exact ih (im_step (imOk_one hl₁ hv₁) h1 rfl h) h2
    | st₂ h _ ih => intro h1 h2; exact ih h1 (im_step (imOk_one hl₂ hv₂) h2 rfl h)
    | ren₁ hs h _ ih => intro h1 h2; exact ih (im_subst h hs _ h1) h2
    | ren₂ hs h _ ih => intro h1 h2; exact ih h1 (im_subst h hs _ h2)
    | inj hm _ _ _ =>
      intro h1 _
      rcases im_head hl₁ h1 with h | ⟨_, h, h3⟩ <;> cases h
      obtain ⟨tc, h4, h5⟩ := h3 _ hm
      exact ⟨_, _, _, rfl, rfl, tc, h4, h5⟩
    | none | some | list | tup | str => intro h1 _; rcases im_head hl₁ h1 with h | ⟨_, h, _⟩ <;> cases h
  exact key h (.var (by simp)) (.var (by simp))

end

end RuleTr
