import Spec2MaudeLean.RuleEx

/-!
# The values of the variables, Maude side (step 13 of `PLAN.md`)

If the left-hand side pattern `P` of a rule matches the term of a well-typed value `v`, the term
bound to every variable is the term of a well-typed value (`ext_ma`). A variable of a smaller
sort (`VAL : val`) holds a value of the smaller type (`down`).
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The head of `t` is declared in a sort of `D`. -/
def InD (M : Module) (D : Name → Prop) : Term → Prop
  | .app f _ => ∃ d ∈ M.ops, d.name = f ∧ D d.range
  | .const _ s => D s
  | .var .. => False

/-- `D`: a set of sorts closed under subsorts; `D₁`: the sorts of single elements in it. -/
structure DownOk (M : Module) (h : Name) (e : Term) (D D₁ : Name → Prop) : Prop where
  down : ∀ p ∈ M.subsorts, D p.2 → D p.1
  down₁ : ∀ p ∈ M.subsorts, D₁ p.2 → D₁ p.1
  cat : ∀ d ∈ M.ops, d.name = h → D d.range → ∀ s ∈ d.domain, D s
  cat₁ : ∀ d ∈ M.ops, d.name = h → ¬ D₁ d.range
  unit : ∀ c s, e = .const c s → ¬ D₁ s

section
variable {M : Module} {R h : Name} {e : Term} {F : Name → Prop} {D D₁ : Name → Prop}

theorem AtEq.inD (h' : AtEq M F t u) (hu : InD M D u) : InD M D t := by
  cases h' with
  | app => exact hu
  | const => exact hu

theorem seqL_all {P : Term → Prop} : ∀ {l ts}, SeqL M R h e F l ts →
    (∀ i (hi : i < l.length), ∀ us, Seq M R h e F l[i] us → ∀ a ∈ us, P a) → ∀ a ∈ ts, P a
  | [], _, .nil, _ => by simp
  | _ :: _, _, .cons h₁ h₂, H => by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact H 0 (by simp) _ h₁ a ha
    · exact seqL_all h₂ (fun i hi => H (i + 1) (by simpa using hi)) a ha

mutual
/-- The elements of a term of sort `s ∈ D` have heads declared in `D`. -/
theorem SeqMod.down (hg : SeqMod M R h e F) (hd : DownOk M h e D D₁) : HasSort M t s → ∀ ts, Seq M R h e F t ts →
    (D s → ∀ a ∈ ts, InD M D a) ∧ (D₁ s → ts.length = 1)
  | .const, ts, hs => by
    generalize ht : Term.const _ _ = t at hs
    cases hs with
    | unit => exact ⟨by simp, fun h => (hd.unit _ _ ht.symm h).elim⟩
    | atom ha => subst ht; exact ⟨fun h => by simpa [InD] using h, fun _ => rfl⟩
    | app => cases ht
  | .app (d := d) (as := as) hd' hn hl hfit _, ts, hs => by
    rcases hs.app_inv hg with ⟨h1, rfl⟩ | ⟨hfh, hl', hL⟩
    · exact ⟨fun h => by simpa [InD] using ⟨d, hd', hn, h⟩, fun _ => rfl⟩
    · refine ⟨fun h => seqL_all hL fun i hi us hus => ?_, fun h => (hd.cat₁ _ hd' (hn.trans hfh) h).elim⟩
      have hi' : i < d.domain.length := hl ▸ hi
      obtain ⟨h2, h3, -⟩ := (hg.hsorts _ hd' (hn.trans hfh)).2 _ (List.getElem_mem hi')
      exact hg.downF hd (hfit i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')) us hus h2 h3
        (hd.cat _ hd' (hn.trans hfh) h _ (List.getElem_mem hi'))
  | .poly hd' hn _ _ _ hr, ts, hs => by
    rcases hs.app_inv hg with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd hr (hg.free _ hd' (hn ▸ h1)).2.2.2.1
    · exact absurd hr (hg.hsorts _ hd' (hn.trans h1)).1
  | .sub h' hs', ts, hs => by
    obtain ⟨h1, h2⟩ := hg.down hd h' ts hs
    exact ⟨fun h => h1 (hd.down _ hs' h), fun h => h2 (hd.down₁ _ hs' h)⟩
  | .mb hq _, ts, hs => by
    obtain ⟨f, as, ht, h1, h2⟩ := hg.mbs _ hq
    rw [ht] at hs
    rcases hs.app_inv hg with ⟨h', -⟩ | ⟨h', -⟩
    · exact absurd h' h1
    · exact absurd h' h2
  | .ax h' h'', ts, hs => by
    obtain ⟨us, h1, h2⟩ := (hg.keep h').1 _ hs
    obtain ⟨h3, h4⟩ := hg.down hd h'' us h1
    refine ⟨fun h a ha => ?_, fun h => h2.length_eq.trans (h4 h)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have h5 := List.forall₂_iff_get.mp h2
    exact (h5.2 i hi (by omega)).inD (h3 h _ (List.getElem_mem _))
theorem SeqMod.downF (hg : SeqMod M R h e F) (hd : DownOk M h e D D₁) : Fits M t s → ∀ ts, Seq M R h e F t ts →
    isKind s = false → s ≠ "Universal" → D s → ∀ a ∈ ts, InD M D a
  | .sort _ _ h', ts, hs, _, _, h => (hg.down hd h' ts hs).1 h
  | .kind hk _ _ _, _, _, h1, _, _ => by simp [h1] at hk
  | .universal, _, _, _, h2, _ => (h2 rfl).elim
end

theorem Fits.inv (h : Fits M t s) (h₁ : isKind s = false) (h₂ : s ≠ "Universal") : HasSort M t s := by
  cases h with
  | sort _ _ h => exact h
  | kind h => simp [h₁] at h
  | universal => exact absurd rfl h₂

theorem AtEq.symm (h : AtEq M F t u) : AtEq M F u t := by
  cases h with
  | app hf h => exact .app hf (List.forall₂_iff_get.mpr ⟨h.length_eq.symm, fun i a b => ((List.forall₂_iff_get.mp h).2 i b a).symm⟩)
  | const => exact .const

theorem lnil {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length) (h' : l = []) : l' = [] := by
  subst h'; exact List.eq_nil_of_length_eq_zero h.symm

theorem Seq.atom_inv (hg : SeqMod M R h e F) (ha : Atom M R e F u) (hs : Seq M R h e F u ts) : ts = [u] := by
  cases ha with
  | app hf =>
    rcases hs.app_inv hg with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd hf hg.fh
  | const hk hne =>
    generalize ht : Term.const _ _ = t at hs
    cases hs with
    | unit => exact absurd ht hne
    | atom => rfl
    | app => cases ht

/-- Equal elements have the same head and equal arguments. -/
theorem SeqMod.atEq (hg : SeqMod M R h e F) (ht : Atom M R e F t) (hu : Atom M R e F u) (hx : AxEq M t u) : AtEq M F t u := by
  obtain ⟨us, h1, h2⟩ := (hg.keep hx).1 _ (.atom ht)
  obtain rfl := h1.atom_inv hg hu
  cases h2 with | cons h _ => exact h

end
end Maude

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The facts on the module that the extraction needs. -/
structure MaOk (M : Module) (R : Rep) (Rt : Name) (F : Name → Prop) (A B : Id → Prop) : Prop where
  sm : SeqMod M Rt "__" R.nilT F
  sort : ∀ τ v t, Enc R .elem τ v t → HasSort M t Rt
  el : ∀ x as v t, A x → Enc R .elem (.var x as) v t → Maude.Atom M Rt R.nilT F t
  sharp : F "#_"
  ct : ∀ x cs, A x → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs →
    op ≠ "#_" ∧ (args ≠ [] → F op) ∧ (args = [] → SameKind M Rt srt ∧ Term.const op srt ≠ R.nilT)
  /-- The constructors of `x ∈ B` have arguments, and equal terms have equal arguments. -/
  ctB : ∀ x cs, B x → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → op ≠ "#_" ∧ args ≠ []
  inv : ∀ x cs, B x → R.shape x = some (.variant cs) → ∀ m op srt args tp, .ctor m op srt args tp ∈ cs → ∀ as v t ts, ts ≠ [] →
    Enc R .own (.var x as) v t → AxEq M (.app op ts) t → ∃ us, t = .app op us ∧ List.Forall₂ (AxEq M) ts us

/-- A written element of a sequence. -/
def QOk (M : Module) (R : Rep) (Rt : Name) (F : Name → Prop) (P : Term) : Prop :=
  (∃ f as, P = .app f as ∧ F f) ∨ ∃ c s, P = .const c s ∧ SameKind M Rt s ∧ Term.const c s ≠ R.nilT

/-- The sort `s` of a variable that holds values of `x₁`, seen as `x₂`. -/
structure DnM (M : Module) (R : Rep) (D D₁ : Name → Prop) (x₁ x₂ : Id) : Prop where
  ok : DownOk M "__" R.nilT D D₁
  case : ∀ cs₁ cs₂, R.shape x₁ = some (.variant cs₁) → R.shape x₂ = some (.variant cs₂) → ∀ c ∈ cs₂,
    ∃ m op srt args tp, c = .ctor m op srt args tp ∧
      ((args = [] ∧ D srt) ∨ (args ≠ [] ∧ ∃ d ∈ M.ops, d.name = op ∧ D d.range) → ∃ c₁ ∈ cs₁, c₁.m = m)

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {R : Rep} {M : Module} {L : List Id}
  {σ : Maude.Subst} {Q : TrP} {Rt : Name} {F : Name → Prop}

theorem ctorT_atom {ts : List Term} (h₁ : ts ≠ [] → F op) (h₂ : ts = [] → SameKind M Rt srt ∧ Term.const op srt ≠ R.nilT) :
    Maude.Atom M Rt R.nilT F (ctorT op srt ts) := by
  cases ts with
  | nil => obtain ⟨h3, h4⟩ := h₂ rfl; exact .const h3 h4
  | cons => exact .app (h₁ (by simp))

theorem ctorT_inv (hg : SeqMod M Rt "__" R.nilT F) {ts us : List Term} (h₁ : Maude.Atom M Rt R.nilT F (ctorT op srt ts))
    (h₂ : Maude.Atom M Rt R.nilT F (ctorT op' srt' us)) (h : AxEq M (ctorT op srt ts) (ctorT op' srt' us)) :
    op = op' ∧ List.Forall₂ (AxEq M) ts us := by
  have := hg.atEq h₁ h₂ h
  cases ts with
  | nil => cases us with
    | nil => simp only [ctorT] at this; cases this; exact ⟨rfl, .nil⟩
    | cons => simp only [ctorT] at this; cases this
  | cons => cases us with
    | nil => simp only [ctorT] at this; cases this
    | cons => simp only [ctorT] at this; cases this with | app _ h => exact ⟨rfl, h⟩

theorem sharp_inv {A B : Id → Prop} (hm : MaOk M R Rt F A B) (h : AxEq M (.app "#_" [a]) (.app "#_" [b])) : AxEq M a b := by
  have := hm.sm.atEq (.app hm.sharp) (.app hm.sharp) h
  cases this with | app _ h => cases h with | cons h _ => exact h

/-- Equal terms of constructors of `x` have the same operator and equal arguments. -/
theorem MaOk.ctInv {A B : Id → Prop} (hm : MaOk M R Rt F A B) (hA : A x ∨ B x) (hx : R.shape x = some (.variant cs)) (hc : .ctor m op srt args tp ∈ cs)
    {ts : List Term} (hl : ts.length = args.length) (he : Enc R .own (.var x as) v t) (h : AxEq M (ctorT op srt ts) t) :
    (∀ u, t ≠ .app "#_" [u]) ∧ ∀ m' op' srt' args' tp' us, .ctor m' op' srt' args' tp' ∈ cs → us.length = args'.length → t = ctorT op' srt' us →
      op = op' ∧ List.Forall₂ (AxEq M) ts us := by
  rcases hA with hA | hA
  · obtain ⟨h1, h2, h3⟩ := hm.ct _ _ hA hx _ _ _ _ _ hc
    have hat : Maude.Atom M Rt R.nilT F (ctorT op srt ts) :=
      ctorT_atom (fun h => h2 fun h' => h (lnil hl.symm h')) (fun h => h3 (lnil hl h))
    refine ⟨fun u hu => ?_, fun m' op' srt' args' tp' us hc' hl' hu => ?_⟩
    · subst hu
      exact h1 (ctorT_inv (us := [_]) (srt' := "") hm.sm hat (.app hm.sharp) h).1
    · subst hu
      obtain ⟨-, h2', h3'⟩ := hm.ct _ _ hA hx _ _ _ _ _ hc'
      exact ctorT_inv hm.sm hat (ctorT_atom (fun h => h2' fun h' => h (lnil hl'.symm h')) (fun h => h3' (lnil hl' h))) h
  · obtain ⟨h1, h2⟩ := hm.ctB _ _ hA hx _ _ _ _ _ hc
    match ts, hl with
    | [], hl => exact (h2 (lnil hl rfl)).elim
    | a :: ts, _ =>
      obtain ⟨us, h3, h4⟩ := hm.inv _ _ hA hx _ _ _ _ _ hc _ _ _ _ (List.cons_ne_nil _ _) he h
      refine ⟨fun u hu => ?_, fun m' op' srt' args' tp' us' hc' hl' hu => ?_⟩
      · rw [h3] at hu; cases hu; exact h1 rfl
      · rw [h3] at hu
        cases us' with
        | nil => cases hu
        | cons => cases hu; exact ⟨rfl, h4⟩

/-- A constant pattern has no variables. -/
theorem tr_const (h : Tr S R L Q b τ e Ps O) : (∃ y m, e = .inj (.var y []) m (.tup []) none) ∨ e = .tup [] → O = [] := by
  induction h with
  | syn _ _ _ _ ih | seq _ _ ih | nest _ ih => exact ih
  | @ctor x cs tcs t' e tupled m op srt es args ts Ps Os hA hx hc hy hm he hl hl₁ hl₂ hl₃ hte h ih =>
    intro h
    rcases h with ⟨y, m', h⟩ | h
    · cases h
      rcases he with ⟨-, h, -⟩ | ⟨-, rfl, -⟩
      · cases h
        obtain rfl := List.eq_nil_of_length_eq_zero hl₃.symm; rfl
      · match Os, hl₃ with
        | [O], _ => simpa using ih 0 (by simp) (by simp at hl; omega) (by simp at hl₂; omega) (by simp) (.inr rfl)
    · cases h
  | comp h => obtain ⟨_, _, h⟩ := h; intro h'; rw [h] at h'; rcases h' with ⟨_, _, h'⟩ | h' <;> cases h'
  | aux h => obtain ⟨_, _, _, h⟩ := h; intro h'; rw [h] at h'; rcases h' with ⟨_, _, h'⟩ | h' <;> cases h'
  | nat | nil => intro _; rfl
  | _ => rintro (⟨_, _, h⟩ | h) <;> cases h

/-- The term of a constant pattern is the term of the constant. -/
theorem const_val (Fresh : Id → Prop) (Bi : Builtins) (hR : RepWF R) (hm : MaOk M R Rt F Q.a Q.b)
    (hinj : ∀ {τ v v' t t'}, Enc R .own τ v t → Enc R .own τ v' t' → AxEq M t t' → SameVal v v')
    (h : Tr S R L Q false τ (.inj (.var y []) m (.tup []) none) [P] O) (hte : TyEq τ τ') (he : Enc R .own τ' v t)
    (hP : AxEq M (P.subst σ) t) : strip v = .inj dT m (.tup []) none := by
  obtain rfl := tr_const h (.inl ⟨_, _, rfl⟩)
  obtain ⟨_, v', t', h1, h2, h3, h4⟩ := tr_val (Fresh := Fresh) (Bi := Bi) (ρ := fun _ _ => False) (η := fun _ => .tup []) hm.sm hm.sort h (by simp)
  cases h1
  rw [← sameVal_strip (hinj (hte.enc h2) he (h3.symm.trans hP))]
  exact (h4 _ (.inj (.tup rfl fun i h => by simp at h))).symm

/-- What the matched term says of an occurrence. -/
def OccM (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (M : Module) (R : Rep) (σ : Maude.Subst) : Occ → Prop
  | .var v => ∃ u, WT Fresh Bi S v.τ u ∧ Held M R v u (Term.subst σ (.var v.X v.s))
  | .aux a => ∃ k, AxEq M (Term.subst σ (.var a.X a.s)) (natLit k)
  | .wrap y m P => ∃ n t₀, AxEq M (P.subst σ) (natLit n) ∧
      Holds Fresh Bi (.reduceExp S (.inj (.var y []) m (.tup [.num (.nat n)]) none)
        (some (.inj t₀ m (.tup [.num (.nat n)]) (some trueqpr)))) ∧
      ∀ k : ℕ, Holds Fresh Bi (.okExp (storeenv S) (.inj t₀ m (.tup [.num (.nat k)]) (some trueqpr)) (.var y []))
  | _ => True

/-- What `ext_ma` says of a value. -/
def ExM (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (M : Module) (R : Rep) (Rt : Name) (F : Name → Prop) (σ : Maude.Subst)
    (Ps : List Term) (O : List Occ) : Bool → Typ → Prop
  | false, τ => ∀ P v t, Ps = [P] → WT Fresh Bi S τ v → Enc R .own τ v t → AxEq M (P.subst σ) t → ∀ o ∈ O, OccM Fresh Bi S M R σ o
  | true, τ => ∀ (vs : List Exp) (us ts : List Term), Holds Fresh Bi (.okTyp (storeenv S) τ) → vs.length = ts.length →
      (∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), WT Fresh Bi S τ vs[i] ∧ Enc R .elem τ vs[i] ts[i]) →
      SeqL M Rt "__" R.nilT F (Ps.map (·.subst σ)) us → List.Forall₂ (AtEq M F) us ts → ∀ o ∈ O, OccM Fresh Bi S M R σ o

theorem QOk.atom (h : QOk M R Rt F P) : Maude.Atom M Rt R.nilT F (P.subst σ) := by
  rcases h with ⟨f, as, rfl, h⟩ | ⟨c, s, rfl, h, h'⟩
  · simp only [Term.subst]; exact .app h
  · exact .const h h'

theorem seqT_seqOf (l : List Term) : seqT R l = seqOf "__" R.nilT l := by
  match l with
  | [] | [_] | _ :: _ :: _ => rfl

theorem seqL_of (hg : SeqMod M Rt "__" R.nilT F) : ∀ {l : List Term}, Seq M Rt "__" R.nilT F (seqT R l) us → SeqL M Rt "__" R.nilT F l us
  | [], h => by obtain rfl := h.unit_inv hg; exact .nil
  | [_], h => seqL_one.mpr h
  | _ :: _ :: _, h => by
    rcases h.app_inv hg with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd h hg.fh
    · exact h

theorem nilT_const (hg : SeqMod M Rt "__" R.nilT F) : ∃ c s, R.nilT = .const c s := by
  obtain ⟨c, s, h, -⟩ := hg.econst; exact ⟨c, s, h⟩

/-- A value of `x₂` whose term has a head in `D` is a value of `x₁`. -/
theorem down_case (hR : RepWF R) (hU : UniqS S) (hd : Dn S R F' x₁ x₂) (hD : DnM M R D D₁ x₁ x₂)
    (hw : WT Fresh Bi S (.var x₂ []) v) (he : Enc R .own (.var x₂ []) v t) (hh : InD M D t) :
    ∃ u, strip u = strip v ∧ WT Fresh Bi S (.var x₁ []) u ∧ Enc R .own (.var x₁ []) u t := by
  obtain ⟨tcs₁, tcs₂, h1, h2, h3⟩ := hd.sub.decl
  obtain ⟨cs₁, cs₂, h4, h5, h6, h7⟩ := hd.sub.rep
  refine sub_down hR hU hd hw he h1 ?_
  obtain ⟨c, hc, t₀, e, rfl⟩ := enc_case h5 he
  obtain ⟨m, op, srt, args, tp, rfl, h8⟩ := hD.case _ _ h4 h5 _ hc
  cases he with
  | syn hx => rw [h5] at hx; cases hx
  | transp _ hx hc' | whole _ hx hc' | natw _ _ hx hc' =>
    rw [h5] at hx; cases hx
    have := hR.caseUniq _ _ h5 _ hc _ hc' rfl
    cases this
  | @ctor _ _ _ _ _ _ _ _ _ es ts _ hx hc' he hl hl' h =>
    rw [h5] at hx; cases hx
    have := hR.caseUniq _ _ h5 _ hc _ hc' rfl
    cases this
    obtain ⟨c₁, h9, h10⟩ := h8 (by
      cases ts with
      | nil => exact .inl ⟨lnil (hl'.symm.trans hl) rfl, hh⟩
      | cons => exact .inr ⟨fun h => List.cons_ne_nil _ _ (lnil (hl.symm.trans hl') h), hh⟩)
    obtain ⟨tc, h11, h12⟩ := (hd.link _ _ h1 h4).2 _ h9
    exact ⟨tc, h11, t₀, e, by rw [h12, h10]; rfl⟩

/-- The sorts of coerced variables. -/
def DnV (M : Module) (R : Rep) : Occ → Prop
  | .sub v x₁ x₂ => isKind v.s = false ∧ v.s ≠ "Universal" ∧ ∃ D D₁, DnM M R D D₁ x₁ x₂ ∧ D v.s ∧ (v.τ = .var x₁ [] → D₁ v.s)
  | _ => True

/-- The bound terms fit the sorts. -/
def FitsV (M : Module) (σ : Maude.Subst) : Occ → Prop
  | .sub v _ _ => Fits M (Term.subst σ (.var v.X v.s)) v.s
  | _ => True

theorem ext_ma (hR : RepWF R) (hU : UniqS S) (hm : MaOk M R Rt F Q.a Q.b)
    (hinj : ∀ {τ v v' t t'}, Enc R .own τ v t → Enc R .own τ v' t' → AxEq M t t' → SameVal v v')
    (hQ : ∀ P, Q.q P → QOk M R Rt F P)
    (h : Tr S R L Q b τ e Ps O) (hdn : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ O → Dn S R F' x₁ x₂) (hdm : ∀ o ∈ O, DnV M R o)
    (hσ : ∀ o ∈ O, FitsV M σ o) : ExM Fresh Bi S M R Rt F σ Ps O b τ := by
  have sizes : ∀ {T : Term} {τ : Typ} {vs : List Exp} {us ts : List Term}, vs.length = ts.length →
      (∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), WT Fresh Bi S τ vs[i] ∧ Enc R .elem τ vs[i] ts[i]) →
      SeqL M Rt "__" R.nilT F [T] us → List.Forall₂ (AtEq M F) us ts → AxEq M T (seqT R ts) := by
    intro T τ vs us ts hl hi hs hu
    have h1 : ∀ x ∈ ts, HasSort M x Rt := fun x hx => by
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hx
      exact hm.sort _ _ _ (hi i (by omega) h).2
    have h2 := List.forall₂_iff_get.mp hu
    have h3 : ∀ x ∈ us, HasSort M x Rt := fun x hx => by
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hx
      exact .ax (h2.2 i h (by omega)).axEq (h1 _ (List.getElem_mem _))
    rw [seqT_seqOf]
    exact ((seqL_one.mp hs).axEq hm.sm h3).trans (seqOf_cong (AtEq.list hu))
  induction h with
  | @var v hk =>
    intro P u t hP hw he hx o ho; obtain rfl := List.mem_singleton.mp ho
    cases hP
    exact ⟨u, hw, by simpa [Held, hk] using ⟨t, he, hx⟩⟩
  | @raw m x as cs v hk ht hx hc hA =>
    intro P u t hP hw he hxx o ho; obtain rfl := List.mem_singleton.mp ho
    cases hP
    refine ⟨u, hw, ?_⟩
    simp only [Held, hk]
    rw [ht] at he
    simp only [Term.subst, Term.substs] at hxx
    cases he with
    | syn hx' | str _ hx' => rw [hx] at hx'; cases hx'
    | transp _ hx' hc' | whole _ hx' hc' =>
      rw [hx] at hx'; cases hx'
      rcases hc _ hc' with h | ⟨_, _, _, _, _, h, -⟩ <;> cases h
    | @ctor _ _ _ _ _ _ _ _ _ es ts _ hx' hc' he' hl₁ hl₂ h =>
      rw [hx] at hx'; cases hx'
      obtain ⟨h1, h2, h3⟩ := hm.ct _ _ hA hx _ _ _ _ _ hc'
      have := ctorT_inv (ts := [_]) (srt := "") hm.sm (.app hm.sharp) (ctorT_atom (fun h => h2 fun h' => h (lnil (hl₁.symm.trans hl₂) h'))
        (fun h => h3 (lnil (hl₂.symm.trans hl₁) h))) hxx
      exact absurd this.1.symm h1
    | natw t₀ n hx' hc' =>
      rw [hx] at hx'; cases hx'
      rcases hc _ hc' with h | ⟨_, _, _, _, _, h, -⟩
      · cases h
        exact ⟨n, t₀, rfl, ht ▸ .natw t₀ n hx hc', sharp_inv hm hxx⟩
      · cases h
  | nat => intro P u t _ _ _ _ o ho; cases ho
  | aux =>
    intro P u t hP hw he hx o ho; obtain rfl := List.mem_singleton.mp ho
    cases hP
    obtain ⟨n, rfl, rfl⟩ := enc_nat_wt he
    exact ⟨n, hx⟩
  | comp => intro P u t _ _ _ _ o ho; obtain rfl := List.mem_singleton.mp ho; trivial
  | syn hx hl ht _ ih =>
    intro P v t hP hw he hxx
    obtain ⟨v', h1, h2⟩ := wt_alias hl ht hw (.inl rfl)
    cases he with
    | syn hx' he =>
      rw [hx] at hx'; cases hx'
      exact ih hdn hdm hσ P v' t hP h2 (enc_sameVal he (strip_sameVal (wt_val hw) (wt_val h2) h1.symm)) hxx
    | ctor _ hx' | transp _ hx' | whole _ hx' | natw _ _ hx' | str _ hx' => rw [hx] at hx'; cases hx'
  | @ctor x cs tcs t' e tupled m op srt es args ts Ps Os hA hx hc hy hcase he hl hl₁ hl₂ hl₃ hte h ih =>
    intro P v t hP hw henc hxx o ho
    cases hP
    rw [subst_ctorT] at hxx
    obtain ⟨hsh, hci⟩ := hm.ctInv hA hx hc (ts := Ps.map (·.subst σ)) (by simp; omega) henc hxx
    obtain ⟨Oi, hOi, ho⟩ := List.mem_flatten.mp ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hOi
    cases henc with
    | syn hx' | str _ hx' => rw [hx] at hx'; cases hx'
    | transp _ hx' hc' =>
      rw [hx] at hx'; cases hx'
      rw [hR.transpOnly _ _ hx _ _ hc'] at hc; simp at hc
    | whole _ hx' hc' =>
      rw [hx] at hx'; cases hx'
      rw [hR.wholeOnly _ _ hx _ _ hc'] at hc; simp at hc
    | natw _ n hx' hc' =>
      exact (hsh _ rfl).elim
    | @ctor _ _ _ _ _ _ _ _ _ es₀ ts₀ _ hx' hc' he' hl₁' hl₂' h' =>
      rw [hx] at hx'; cases hx'
      obtain ⟨rfl, hall⟩ := hci _ _ _ _ _ _ hc' (hl₂'.symm.trans hl₁') rfl
      obtain rfl := hR.opUniq _ _ hx _ _ _ _ _ _ _ _ _ hc hc'
      have := hR.caseUniq _ _ hx _ hc _ hc' rfl
      cases this
      have hall := List.forall₂_iff_get.mp hall
      simp only [List.length_map, List.get_eq_getElem, List.getElem_map] at hall
      obtain ⟨_, _, _, t'', qp, _, h4, h5, h6, -, -, -⟩ := wt_case' hy hw
      cases h4
      have := uniq_case (hU _ _ hy) h5 hcase rfl
      cases this
      have hdn' : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ Os[i] → Dn S R F' x₁ x₂ := fun v x₁ x₂ h =>
        hdn v x₁ x₂ (List.mem_flatten.mpr ⟨_, List.getElem_mem _, h⟩)
      have hdm' : ∀ o ∈ Os[i], DnV M R o := fun o h => hdm o (List.mem_flatten.mpr ⟨_, List.getElem_mem _, h⟩)
      have hσ' : ∀ o ∈ Os[i], FitsV M σ o := fun o h => hσ o (List.mem_flatten.mpr ⟨_, List.getElem_mem _, h⟩)
      have hτ := fun i (h : i < args.length) => (hte i (by omega) h).symm
      rcases he with ⟨rfl, rfl, tbs, rfl, hcp⟩ | ⟨rfl, rfl, rfl, -⟩
      · rcases he' with ⟨-, rfl⟩ | ⟨h, -⟩
        · have hw' := comp_wt (i := i) h6 (by omega) (fun j a b y m hj => by
            have h7 := h j a (by omega) (by omega) (by omega)
            rw [hj] at h7
            exact const_val Fresh Bi hR hm hinj h7 (hte j (by omega) (by omega)) (h' j (by omega) (by omega) (by omega)) (hall.2 j (by omega) (by omega)))
            (hcp i ts[i] (List.getElem?_eq_getElem (by omega))) (by omega)
          exact ih i (by omega) (by omega) (by omega) hi hdn' hdm' hσ' _ _ _ rfl hw'
            ((hτ i (by omega)).enc (h' i (by omega) (by omega) (by omega))) (hall.2 i (by omega) (by omega)) o ho
        · cases h
      · rcases he' with ⟨h, -⟩ | ⟨-, rfl⟩
        · cases h
        · obtain rfl : i = 0 := by simp at hl₃; omega
          exact ih 0 (by simp) (by simp) (by omega) hi hdn' hdm' hσ' _ _ _ rfl h6
            ((hτ 0 (by omega)).enc (h' 0 (by simp) (by omega) (by omega))) (hall.2 0 (by omega) (by omega)) o ho
  | @wrap x cs y as e P O m hx hc hy _ ih =>
    intro P' v t hP hw he hxx o ho
    cases hP
    cases he with
    | syn hx' | str _ hx' => rw [hx] at hx'; cases hx'
    | ctor _ hx' hc' | whole _ hx' hc' | natw _ _ hx' hc' =>
      rw [hx] at hx'; cases hx'
      rw [hR.transpOnly _ _ hx _ _ hc] at hc'; simp at hc'
    | transp t₁ hx' hc' henc =>
      rw [hx] at hx'; cases hx'
      have := hR.transpOnly _ _ hx _ _ hc
      subst this
      simp only [List.mem_singleton, Case.transp.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      obtain ⟨n, rfl, rfl⟩ := enc_nat_wt henc
      rcases List.mem_cons.mp ho with rfl | ho
      · obtain ⟨-, h1, h2⟩ := wt_inj_red hw rfl
        exact ⟨n, t₁, hxx, reduce_trans (reduce_annot (reduceT_trans (alTo_red hy) h1) _ _ _) h2, fun k =>
          .okExp_conv (wt_natw_ok hw rfl k) (.eqTyp (alTo_red hy) .reduceTyp_refl)⟩
      · exact ih (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) (fun o h => hdm o (by simp [h])) (fun o h => hσ o (by simp [h]))
          _ _ _ rfl (.nat n) (.nat n) hxx o ho
  | seq hA _ ih =>
    intro P v t hP hw he hxx
    cases hP
    obtain ⟨vs, ts, rfl, rfl, hl, h⟩ := enc_list_inv he
    obtain ⟨h1, h2⟩ := wt_iter_ok hw
    rw [subst_seqT (nilT_const hm.sm)] at hxx
    have hat : ∀ x ∈ ts, Maude.Atom M Rt R.nilT F x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact hm.el _ _ _ _ hA (h i (by omega) hi)
    obtain ⟨us, h3, h4⟩ := (hm.sm.keep hxx).2 ts (by rw [seqT_seqOf]; exact seq_seqOf hat)
    refine ih hdn hdm hσ vs us ts h1 hl (fun i a b => ⟨h2 _ (List.getElem_mem a), h i a b⟩) (seqL_of hm.sm h3) ?_
    exact List.forall₂_iff_get.mpr ⟨h4.length_eq.symm, fun i a b => ((List.forall₂_iff_get.mp h4).2 i b a).symm⟩
  | @opt t z t' v hk ht hz =>
    intro P u t'' hP hw he hx o ho; obtain rfl := List.mem_singleton.mp ho
    cases hP
    exact ⟨u, ht ▸ hw, by simpa [Held, hk, ht] using ⟨t'', he, hx⟩⟩
  | nil => intro vs us ts _ _ _ _ _ o ho; cases ho
  | @cons t P e O es Ps O' hc hq _ _ ih ih' =>
    intro vs us ts hτ hl hi hs hu o ho
    simp only [List.map_cons] at hs
    obtain ⟨u₁, u₂, rfl, h1, h2⟩ := seqL_cons.mp hs
    obtain rfl := h1.atom_inv hm.sm ((hQ _ hq).atom)
    cases hu with | @cons _ t _ ts hu hu' =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      obtain ⟨h3, h4⟩ := hi 0 (by simp) (by simp)
      rcases List.mem_append.mp ho with ho | ho
      · exact ih (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) (fun o h => hdm o (by simp [h])) (fun o h => hσ o (by simp [h]))
          _ _ _ rfl h3 (elem_other hc h4) hu.axEq o ho
      · exact ih' (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) (fun o h => hdm o (by simp [h])) (fun o h => hσ o (by simp [h]))
          vs u₂ ts hτ (by simpa using hl) (fun i a b => hi (i + 1) (by simpa using a) (by simpa using b)) h2 hu' o ho
  | nest _ ih =>
    intro vs us ts hτ hl hi hs
    simp only [List.map_cons, List.map_nil] at hs
    rw [subst_seqT (nilT_const hm.sm)] at hs
    exact ih hdn hdm hσ vs us ts hτ hl hi (seqL_of hm.sm (seqL_one.mp hs))
  | @consSub x₁ x₂ es Ps O' v hk ht hsub hc _ ih' =>
    intro vs us ts hτ hl hi hs hu o ho
    simp only [List.map_cons] at hs
    obtain ⟨u₁, u₂, rfl, h1, h2⟩ := seqL_cons.mp hs
    have hf := hσ (.sub v x₁ x₂) (by simp)
    obtain ⟨hk1, hk2, D, D₁, hD, hDs, hDs₁⟩ := hdm (.sub v x₁ x₂) (by simp)
    have hsrt := hf.inv hk1 hk2
    obtain ⟨h5, h6⟩ := hm.sm.down hD.ok hsrt _ h1
    have h6 := h6 (hDs₁ ht)
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h6
    cases hu with | @cons _ t _ ts hu hu' =>
    cases vs with
    | nil => simp at hl
    | cons v₀ vs =>
      obtain ⟨h3, h4⟩ := hi 0 (by simp) (by simp)
      rcases List.mem_cons.mp ho with rfl | ho
      · obtain ⟨w, h7, h8, h9⟩ := down_case hR hU (hdn v x₁ x₂ (by simp)) hD h3 (elem_other hc h4) (hu.symm.inD (h5 hDs a (by simp)))
        refine ⟨w, ht ▸ h8, ?_⟩
        simp only [Held, hk, ht]
        refine ⟨_, h9, sizes (vs := [v₀]) (ts := [t]) rfl (fun i a b => by
          obtain rfl : i = 0 := by simp at a; omega
          exact ⟨h3, h4⟩) (seqL_one.mpr h1) (.cons hu .nil)⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · exact ih' (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) (fun o h => hdm o (by simp [h])) (fun o h => hσ o (by simp [h]))
          vs u₂ ts hτ (by simpa using hl) (fun i a b => hi (i + 1) (by simpa using a) (by simpa using b)) h2 hu' o ho
  | @it t z it O t' v hk ht hz hok =>
    intro vs us ts hτ hl hi hs hu o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · refine ⟨.list vs, ht ▸ .list hτ fun u h => ?_, ?_⟩
      · obtain ⟨i, h', rfl⟩ := List.getElem_of_mem h
        exact (hi i h' (by omega)).1
      · simp only [Held, hk, ht]
        exact ⟨_, .list hl fun i a b => (hi i a b).2, sizes hl hi hs hu⟩
    · cases o <;> first | trivial | (exfalso; unfold ItOk at hok; split at hok <;> simp_all)
  | @itSub x₁ x₂ z it O t' v hk ht hsub hc₁ hc hz hok =>
    intro vs us ts hτ hl hi hs hu o ho
    have hf := hσ (.sub v x₁ x₂) (by simp)
    obtain ⟨hk1, hk2, D, D₁, hD, hDs, -⟩ := hdm (.sub v x₁ x₂) (by simp)
    have hsrt := hf.inv hk1 hk2
    have h5 := (hm.sm.down hD.ok hsrt _ (seqL_one.mp hs)).1 hDs
    have hu' := List.forall₂_iff_get.mp hu
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨ws, hlw, hws⟩ := choose_list (n := vs.length) (P := fun i u => ∀ (h : i < vs.length) (h' : i < ts.length),
          WT Fresh Bi S (.var x₁ []) u ∧ Enc R .own (.var x₁ []) u ts[i]) fun i hi' => by
        obtain ⟨h3, h4⟩ := hi i hi' (by omega)
        obtain ⟨w, -, h8, h9⟩ := down_case hR hU (hdn v x₁ x₂ (by simp)) hD h3 (elem_other hc h4)
          ((hu'.2 i (by omega) (by omega)).symm.inD (h5 _ (List.getElem_mem _)))
        exact ⟨w, fun _ _ => ⟨h8, h9⟩⟩
      obtain ⟨tcs₁, _, h11, -⟩ := hsub.decl
      refine ⟨.list ws, ht ▸ .list (okTyp_nul h11) fun u h => ?_, ?_⟩
      · obtain ⟨i, h', rfl⟩ := List.getElem_of_mem h
        exact (hws i h' (by omega) (by omega)).1
      · simp only [Held, hk, ht]
        exact ⟨_, .list (by omega) fun i a b => .elemOther hc₁ (hws i a (by omega) b).2, sizes hl hi hs hu⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · cases o <;> first | trivial | (exfalso; unfold ItOk at hok; split at hok <;> simp_all)
  | cat _ _ ih₁ ih₂ =>
    intro vs us ts hτ hl hi hs hu o ho
    rw [List.map_append] at hs
    obtain ⟨u₁, u₂, rfl, h1, h2⟩ := seqL_append.mp hs
    have hu' := List.forall₂_iff_get.mp hu
    have hlu := hu'.1
    simp only [List.length_append] at hlu
    rcases List.mem_append.mp ho with ho | ho
    · refine ih₁ (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) (fun o h => hdm o (by simp [h])) (fun o h => hσ o (by simp [h]))
        (vs.take u₁.length) u₁ (ts.take u₁.length) hτ (by simp [hl]) (fun i a b => ?_) h1 ?_ o ho
      · simp only [List.getElem_take]; exact hi i _ _
      · refine List.forall₂_iff_get.mpr ⟨by simp; omega, fun i a b => ?_⟩
        have := hu'.2 i (by simp; omega) (by simp at b; omega)
        simpa [List.getElem_append_left a] using this
    · refine ih₂ (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) (fun o h => hdm o (by simp [h])) (fun o h => hσ o (by simp [h]))
        (vs.drop u₁.length) u₂ (ts.drop u₁.length) hτ (by simp [hl]) (fun i a b => ?_) h2 ?_ o ho
      · simp only [List.getElem_drop]; exact hi _ _ _
      · refine List.forall₂_iff_get.mpr ⟨by simp; omega, fun i a b => ?_⟩
        have := hu'.2 (u₁.length + i) (by simp; omega) (by simp at b; omega)
        simpa using this

end

end RuleTr
