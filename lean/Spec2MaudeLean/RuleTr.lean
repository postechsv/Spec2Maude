import Spec2MaudeLean.RuleWt

/-!
# Patterns and results of a rule, on both sides (step 13 of `PLAN.md`)

`Tr b τ e Ps O`: the IL expression `e` of type `τ` in a rule is translated to the Maude terms
`Ps`. `b = false`: `e` is a value of its own, `Ps = [P]`. `b = true`: `e` is a list of
`τ`-elements and `Ps` are the parts of the sequence `P₁ … Pₙ`, each an element or a whole
sequence (`VAL*`). `O` lists what occurs: variables, and the places that need an extra fact. `Q` holds for the
elements of a sequence that are written out (never sequences themselves).

* `tr_val`: if the variables have corresponding values on both sides, `e` and `Ps` denote
  corresponding values.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- How a Maude variable holds the value of an IL variable. -/
inductive VK where
  /-- as its representation -/
  | own
  /-- `c = %(n)` with representation `# n` is held as `n` -/
  | raw (m : Mixop)

/-- An IL variable `y : τ` and its Maude variable `X : s`. -/
structure VE where
  y : Id
  τ : Typ
  X : Name
  s : Name
  k : VK

/-- A number computed in an IL pattern (`l + 1`) and the Maude variable `X : s` that holds it. -/
structure AE where
  e : Exp
  X : Name
  s : Name

inductive Occ where
  | var (v : VE)
  | aux (a : AE)
  /-- a computed value of type `τ` (only on the right-hand side) -/
  | comp (τ : Typ) (e : Exp) (X s : Name)
  /-- a case `x % (e)` without evaluated conditions; `P` is the translation of `e` -/
  | wrap (x : Id) (m : Mixop) (P : Term)
  /-- an iteration `^n` over `y`: `|y| = n` -/
  | len (y n : Id)
  /-- a coercion of the value of `v`, or of its elements, from `x₁` to `x₂` -/
  | sub (v : VE) (x₁ x₂ : Id)

/-- The same type up to the arguments of a type family. -/
def TyEq (τ τ' : Typ) : Prop := τ = τ' ∨ ∃ x as bs, τ = .var x as ∧ τ' = .var x bs

theorem TyEq.enc {R : Rep} (h : TyEq τ τ') (he : Enc R .own τ v t) : Enc R .own τ' v t := by
  rcases h with rfl | ⟨x, as, bs, rfl, rfl⟩
  · exact he
  · cases he with
    | syn hx h => exact .syn hx h
    | ctor t hx hc he hl₁ hl₂ h => exact .ctor t hx hc he hl₁ hl₂ h
    | transp t hx hc h => exact .transp t hx hc h
    | whole t hx hc h => exact .whole t hx hc h
    | natw t n hx hc => exact .natw t n hx hc
    | str t hx hl₁ hl₂ ha h => exact .str t hx hl₁ hl₂ ha h

theorem TyEq.symm (h : TyEq τ τ') : TyEq τ' τ := by
  rcases h with rfl | ⟨x, as, bs, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨x, bs, as, rfl, rfl⟩

/-- `x₁ <: x₂`: declared variants, every case of `x₁` is a case of `x₂` (same payload type and
conditions), with the same representation. -/
structure SubTy (S : Store) (R : Rep) (x₁ x₂ : Id) : Prop where
  decl : ∃ tcs₁ tcs₂, lookupTyp S x₁ = some ⟨[], [.mk [] [] (.variant tcs₁)]⟩ ∧
    lookupTyp S x₂ = some ⟨[], [.mk [] [] (.variant tcs₂)]⟩ ∧ ∀ tc ∈ tcs₁, tc ∈ tcs₂
  rep : ∃ cs₁ cs₂, R.shape x₁ = some (.variant cs₁) ∧ R.shape x₂ = some (.variant cs₂) ∧
    (∀ c ∈ cs₁, c ∈ cs₂) ∧ ∀ c ∈ cs₁, ∃ m op srt args tp, c = .ctor m op srt args tp

theorem SubTy.enc {S : Store} {R : Rep} (h : SubTy S R x₁ x₂) (he : Enc R .own (.var x₁ as) v t) :
    Enc R .own (.var x₂ bs) v t := by
  obtain ⟨cs₁, cs₂, h1, h2, h3, -⟩ := h.rep
  cases he with
  | syn hx => rw [h1] at hx; cases hx
  | str _ hx => rw [h1] at hx; cases hx
  | ctor t hx hc he hl₁ hl₂ h => rw [h1] at hx; cases hx; exact .ctor t h2 (h3 _ hc) he hl₁ hl₂ h
  | transp t hx hc h => rw [h1] at hx; cases hx; exact .transp t h2 (h3 _ hc) h
  | whole t hx hc h => rw [h1] at hx; cases hx; exact .whole t h2 (h3 _ hc) h
  | natw t n hx hc => rw [h1] at hx; cases hx; exact .natw t n h2 (h3 _ hc)

/-- `*` or `^n`. -/
def ItOk (y z : Id) : Iter → List Occ → Prop
  | .star, O => O = []
  | .sup i (.var n), O => i ≠ z ∧ O = [.len y n]
  | _, _ => False

/-- The type `τ` of the `i`-th component of the payload `es : tbs`. `dep`: in `CONST (I32, c)`
the type of `c` is `val_(I32)`. -/
inductive Comp (S : Store) (tbs : List TypBind) (es : List Exp) : ℕ → Typ → Prop
  | ind (h : tbs[i]? = some (.mk x τ)) (ht : TyOk S τ) : Comp S tbs es i τ
  | dep (h : tbs[j + 1]? = some (.mk z (.var x [.exp (.var b)]))) (hj : tbs[j]? = some (.mk b (.var y [])))
      (hn : ∀ k < j, ∀ tb, tbs[k]? = some tb → tb.x ≠ b) (he : es[j]? = some (.inj (.var y []) m (.tup []) none))
      (hl : lookupTyp S x = some ⟨[.exp z' (.var y [])], insts⟩)
      (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : .mk m (.mk (.tup []) trueqpr) ∈ tcs) :
      Comp S tbs es (j + 1) (.var x [.exp (.inj (.var y []) m (.tup []) none)])

/-- The payload `e : t'` of a case has the components `es : ts`. -/
def Payload (S : Store) (t' : Typ) (e : Exp) (tupled : Bool) (es : List Exp) (ts : List Typ) : Prop :=
  (tupled = true ∧ e = .tup es ∧ ∃ tbs, t' = .tup tbs ∧ ∀ i τ, ts[i]? = some τ → Comp S tbs es i τ) ∨
    (tupled = false ∧ es = [e] ∧ ts = [t'] ∧ TyOk S t')

/-- Conditions of the Maude side: on the written elements of a sequence, and on the types. -/
structure TrP where
  q : Term → Prop
  a : Id → Prop
  /-- Types whose constructors have axioms only at other sorts (`Semi.lean`). -/
  b : Id → Prop

inductive Tr (S : Store) (R : Rep) (L : List Id) (Q : TrP) : Bool → Typ → Exp → List Term → List Occ → Prop
  | var {v : VE} (hk : v.k = .own) : Tr S R L Q false v.τ (.var v.y) [.var v.X v.s] [.var v]
  | raw {v : VE} (hk : v.k = .raw m) (ht : v.τ = .var x as) (hx : R.shape x = some (.variant cs))
      (hc : ∀ c ∈ cs, c = .natw m ∨ ∃ m' op srt args tp, c = .ctor m' op srt args tp ∧ op ≠ "#_") (hA : Q.a x) :
      Tr S R L Q false v.τ (.var v.y) [.app "#_" [.var v.X v.s]] [.var v]
  | nat (n : ℕ) : Tr S R L Q false natT (.num (.nat n)) [natLit n] []
  | aux {a : AE} (ha : ∃ op e₁ e₂, a.e = .bin op e₁ e₂) : Tr S R L Q false natT a.e [.var a.X a.s] [.aux a]
  | comp {X s : Name} (ha : ∃ e₁ p, e = .acc e₁ p) : Tr S R L Q false τ e [.var X s] [.comp τ e X s]
  | syn (hx : R.shape x = some (.syn t)) (hl : lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t)]⟩)
      (ht : TyOk S t) (h : Tr S R L Q false t e Ps O) : Tr S R L Q false (.var x []) e Ps O
  | ctor {es : List Exp} {args ts : List Typ} {Ps : List Term} {Os : List (List Occ)}
      (hA : Q.a x ∨ Q.b x) (hx : R.shape x = some (.variant cs)) (hc : .ctor m op srt args tupled ∈ cs)
      (hy : lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : .mk m (.mk t' trueqpr) ∈ tcs)
      (he : Payload S t' e tupled es ts) (hl : es.length = ts.length)
      (hl₁ : es.length = args.length) (hl₂ : es.length = Ps.length) (hl₃ : es.length = Os.length)
      (hte : ∀ i (h₁ : i < ts.length) (h₂ : i < args.length), TyEq ts[i] args[i])
      (h : ∀ i (h₁ : i < es.length) (h₂ : i < ts.length) (h₃ : i < Ps.length) (h₄ : i < Os.length),
        Tr S R L Q false ts[i] es[i] [Ps[i]] Os[i]) :
      Tr S R L Q false (.var x []) (.inj (.var x []) m e none) [ctorT op srt Ps] Os.flatten
  | wrap (hx : R.shape x = some (.variant cs)) (hc : .transp m natT ∈ cs) (hy : AlTo S (.var y []) (.var x as))
      (h : Tr S R L Q false natT e [P] O) :
      Tr S R L Q false (.var x as) (.inj (.var y []) m (.tup [e]) none) [P] (.wrap y m P :: O)
  | seq (hA : Q.a x) (h : Tr S R L Q true (.var x as) e Ps O) : Tr S R L Q false (.iter (.var x as) .star) e [seqT R Ps] O
  | opt {v : VE} (hk : v.k = .own) (ht : v.τ = .iter t .quest) (hz : z ∉ L) :
      Tr S R L Q false (.iter t .quest) (.iter (.var z) .quest [.mk z t' (.var v.y)]) [.var v.X v.s] [.var v]
  | nil : Tr S R L Q true t (.list []) [] []
  | cons (hc : R.clsOf t = .other) (hq : Q.q P) (h : Tr S R L Q false t e [P] O) (h' : Tr S R L Q true t (.list es) Ps O') :
      Tr S R L Q true t (.list (e :: es)) (P :: Ps) (O ++ O')
  /-- `P₁ (P₂ P₃)` -/
  | nest (h : Tr S R L Q true t e Ps O) : Tr S R L Q true t e [seqT R Ps] O
  | consSub {v : VE} (hk : v.k = .own) (ht : v.τ = .var x₁ []) (hs : SubTy S R x₁ x₂)
      (hc : R.clsOf (.var x₂ []) = .other) (h' : Tr S R L Q true (.var x₂ []) (.list es) Ps O') :
      Tr S R L Q true (.var x₂ []) (.list (.sub (.var v.y) (.var x₁ []) (.var x₂ []) :: es)) (.var v.X v.s :: Ps)
        (.var v :: .sub v x₁ x₂ :: O')
  | it {v : VE} (hk : v.k = .own) (ht : v.τ = .iter t .star) (hz : z ∉ L) (hi : ItOk v.y z it O) :
      Tr S R L Q true t (.iter (.var z) it [.mk z t' (.var v.y)]) [.var v.X v.s] (.var v :: O)
  | itSub {v : VE} (hk : v.k = .own) (ht : v.τ = .iter (.var x₁ []) .star) (hs : SubTy S R x₁ x₂)
      (hc₁ : R.clsOf (.var x₁ []) = .other) (hc : R.clsOf (.var x₂ []) = .other)
      (hz : z ∉ L) (hi : ItOk v.y z it O) :
      Tr S R L Q true (.var x₂ []) (.iter (.sub (.var z) (.var x₁ []) (.var x₂ [])) it [.mk z t' (.var v.y)])
        [.var v.X v.s] (.var v :: .sub v x₁ x₂ :: O)
  | cat (h₁ : Tr S R L Q true t e₁ Ps₁ O₁) (h₂ : Tr S R L Q true t e₂ Ps₂ O₂) :
      Tr S R L Q true t (.cat e₁ e₂) (Ps₁ ++ Ps₂) (O₁ ++ O₂)

/-! ## Corresponding values -/

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {R : Rep} {M : Module} {L : List Id}
  {ρ : Id → Exp → Prop} {η : Id → Exp} {σ : Maude.Subst} {Q : TrP}

/-- The IL value `u : v.τ` of a variable and the Maude term `T` bound to it. -/
def Held (M : Module) (R : Rep) (v : VE) (u : Exp) (T : Term) : Prop :=
  match v.k with
  | .own => ∃ t, Enc R .own v.τ u t ∧ AxEq M T t
  | .raw m => ∃ n t₀, u = .inj t₀ m (.tup [.num (.nat n)]) (some trueqpr) ∧
      Enc R .own v.τ u (.app "#_" [natLit n]) ∧ AxEq M T (natLit n)

theorem held_own {v : VE} (hk : v.k = .own) (h : Held M R v u T) : ∃ t, Enc R .own v.τ u t ∧ AxEq M T t := by
  simpa [Held, hk] using h

theorem held_raw {v : VE} (hk : v.k = .raw m) (h : Held M R v u T) :
    ∃ n t₀, u = .inj t₀ m (.tup [.num (.nat n)]) (some trueqpr) ∧
      Enc R .own v.τ u (.app "#_" [natLit n]) ∧ AxEq M T (natLit n) := by
  simpa [Held, hk] using h

/-- The coercion `x₁ <: x₂` keeps encoded shapes (proved in `RuleCo`). -/
def CoOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (R : Rep) (x₁ x₂ : Id) : Prop :=
  ∀ v t w, Enc R .own (.var x₁ []) v t → Co Fresh Bi S (.var x₁ []) (.var x₂ []) (strip v) w → w = strip v

/-- What `tr_val` needs of an occurrence. -/
def OccA (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (M : Module) (R : Rep) (L : List Id)
    (ρ : Id → Exp → Prop) (η : Id → Exp) (σ : Maude.Subst) : Occ → Prop
  | .var v => Held M R v (η v.y) (Term.subst σ (.var v.X v.s)) ∧ ∀ w, ρ v.y w → w = strip (η v.y)
  | .aux a => ∃ k, AxEq M (Term.subst σ (.var a.X a.s)) (natLit k) ∧
      ∀ w, Den Fresh Bi S L ρ a.e w → w = .num (.nat k)
  | .comp τ e X s => ∃ v t, Enc R .own τ v t ∧ AxEq M (Term.subst σ (.var X s)) t ∧ ∀ w, Den Fresh Bi S L ρ e w → w = strip v
  | .sub _ x₁ x₂ => CoOk Fresh Bi S R x₁ x₂
  | _ => True

/-- `Ps` are the parts of the encoded elements `vs`. -/
def Parts (M : Module) (R : Rep) (σ : Maude.Subst) (τ : Typ) (Ps : List Term) (vs : List Exp) : Prop :=
  ∃ gs : List (List Term), List.Forall₂ (fun P g => AxEq M (P.subst σ) (seqT R g)) Ps gs ∧
    vs.length = gs.flatten.length ∧
    ∀ i (h₁ : i < vs.length) (h₂ : i < gs.flatten.length), Enc R .elem τ vs[i] gs.flatten[i]

theorem elems_append {A B : List Exp} {a b : List Term} (hl : A.length = a.length)
    (h : ∀ i (h₁ : i < A.length) (h₂ : i < a.length), Enc R .elem τ A[i] a[i]) (hl' : B.length = b.length)
    (h' : ∀ i (h₁ : i < B.length) (h₂ : i < b.length), Enc R .elem τ B[i] b[i]) :
    (A ++ B).length = (a ++ b).length ∧
      ∀ i (h₁ : i < (A ++ B).length) (h₂ : i < (a ++ b).length), Enc R .elem τ (A ++ B)[i] (a ++ b)[i] := by
  refine ⟨by simp [hl, hl'], fun i h₁ h₂ => ?_⟩
  by_cases hi : i < A.length
  · rw [List.getElem_append_left hi, List.getElem_append_left (by omega)]; exact h i hi _
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [List.length_append] at h₁ h₂
    have := h' (i - A.length) (by omega) (by omega)
    simpa [hl] using this

theorem Parts.append (h₁ : Parts M R σ τ Ps A) (h₂ : Parts M R σ τ Qs B) : Parts M R σ τ (Ps ++ Qs) (A ++ B) := by
  obtain ⟨gs, h1, hl, h2⟩ := h₁
  obtain ⟨hs, h3, hl', h4⟩ := h₂
  refine ⟨gs ++ hs, forall₂_app h1 h3, ?_⟩
  rw [List.flatten_append]
  exact elems_append hl h2 hl' h4

theorem parts_one {g : List Term} (h : AxEq M (P.subst σ) (seqT R g)) (hl : vs.length = g.length)
    (hi : ∀ i (h₁ : i < vs.length) (h₂ : i < g.length), Enc R .elem τ vs[i] g[i]) : Parts M R σ τ [P] vs :=
  ⟨[g], .cons h .nil, by simpa using hl, by simpa using hi⟩

/-- The value and the parts of a list-valued variable. -/
theorem enc_list_inv (h : Enc R .own (.iter t .star) v u) : ∃ vs ts, v = .list vs ∧ u = seqT R ts ∧
    vs.length = ts.length ∧ ∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem t vs[i] ts[i] := by
  cases h with
  | list hl h => exact ⟨_, _, rfl, rfl, hl, h⟩

theorem elem_other (hc : R.clsOf t = .other) (h : Enc R .elem t v u) : Enc R .own t v u := by
  cases h with
  | elemSeq hc' | elemNat hc' => rw [hc] at hc'; cases hc'
  | elemOther _ h => exact h

theorem den_body (h : Den Fresh Bi S L ρ (.iter b it [.mk z t e]) w) (hk : known L (.iter b it [.mk z t e]) = true)
    (hq : it ≠ .quest) :
    ∃ cs ws, w = .list ws ∧ Den Fresh Bi S L ρ e (.list cs) ∧ cs.length = ws.length ∧
      (∀ i (h₁ : i < cs.length) (h₂ : i < ws.length), BodyR Fresh Bi S z b cs[i] ws[i]) ∧
      ∀ i n, it = .sup i n → Den Fresh Bi S L ρ n (.num (.nat cs.length)) := by
  cases h with
  | other h => rw [hk] at h; cases h
  | quest0 | quest1 => exact absurd rfl hq
  | star hi h hl hb => exact ⟨_, _, rfl, h, hl, hb, by rintro i n rfl; simp at hi⟩
  | sup hn h hl hb => exact ⟨_, _, rfl, h, hl, hb, by rintro i n h; cases h; exact hn⟩

theorem itOk_known (hz : z ∉ L) (hb : bodyB z b = true) (hi : ItOk y z it O) :
    known L (.iter b it [.mk z t (.var y)]) = true ∧ it ≠ .quest := by
  unfold ItOk at hi
  split at hi
  · simp [known, hz, hb, supNe, core]
  · obtain ⟨h, -⟩ := hi; simp [known, hz, hb, supNe, core, h]
  · exact hi.elim

theorem subst_nilT (hn : ∃ c s, R.nilT = .const c s) : R.nilT.subst σ = R.nilT := by
  obtain ⟨c, s, h⟩ := hn; rw [h]; rfl

theorem subst_seqT (hn : ∃ c s, R.nilT = .const c s) (Ps : List Term) :
    (seqT R Ps).subst σ = seqT R (Ps.map (·.subst σ)) := by
  match Ps with
  | [] => exact subst_nilT hn
  | [_] => rfl
  | _ :: _ :: _ => simp [seqT, Term.subst, Term.substs_eq_map]

theorem subst_ctorT (op srt : Name) (Ps : List Term) :
    (ctorT op srt Ps).subst σ = ctorT op srt (Ps.map (·.subst σ)) := by
  match Ps with
  | [] => rfl
  | _ :: _ => simp [ctorT, Term.subst, Term.substs_eq_map]

theorem subst_natLit : ∀ n, (natLit n).subst σ = natLit n
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem ctorT_cong {ts us : List Term} (h : List.Forall₂ (AxEq M) ts us) :
    AxEq M (ctorT op srt ts) (ctorT op srt us) := by
  cases h with
  | nil => exact .refl
  | cons h h' => exact axEq_app (.cons h h')

/-- `h(t₁, .., tₙ)` of sequences is the sequence of all elements. -/
theorem seq_flat {F : Name → Prop} {Rt : Name} (hg : SeqMod M Rt "__" R.nilT F) {ts : List Term} {gs : List (List Term)}
    (h : List.Forall₂ (fun t g => AxEq M t (seqT R g)) ts gs) (hs : ∀ t ∈ gs.flatten, HasSort M t Rt) :
    AxEq M (seqT R ts) (seqT R gs.flatten) ∧ ∀ t ∈ ts, HasSort M t Rt := by
  have he : ∀ l, seqT R l = seqOf "__" R.nilT l := by
    intro l; match l with
    | [] | [_] | _ :: _ :: _ => rfl
  simp only [he] at h ⊢
  induction h with
  | nil => exact ⟨.refl, by simp⟩
  | @cons t g ts gs h1 h2 ih =>
    simp only [List.flatten_cons, List.mem_append] at hs ⊢
    obtain ⟨h3, h4⟩ := ih fun x hx => hs x (.inr hx)
    have h5 : HasSort M t Rt := .ax h1 (hg.seqSort fun x hx => hs x (.inl hx))
    refine ⟨?_, by simpa using ⟨h5, h4⟩⟩
    refine .trans (seqOf_cons hg h5 h4).symm (.trans (axEq_two h1 h3) ?_)
    exact seqOf_append hg (fun x hx => hs x (.inr hx)) fun x hx => hs x (.inl hx)

/-- **Corresponding patterns denote corresponding values.** -/
theorem tr_val {F : Name → Prop} {Rt : Name} (hg : SeqMod M Rt "__" R.nilT F)
    (hsort : ∀ τ v t, Enc R .elem τ v t → HasSort M t Rt)
    (h : Tr S R L Q b τ e Ps O) (hO : ∀ o ∈ O, OccA Fresh Bi S M R L ρ η σ o) :
    match b with
    | false => ∃ P v t, Ps = [P] ∧ Enc R .own τ v t ∧ AxEq M (P.subst σ) t ∧ ∀ w, Den Fresh Bi S L ρ e w → w = strip v
    | true => ∃ vs, Parts M R σ τ Ps vs ∧ ∀ w, Den Fresh Bi S L ρ e w → w = strip (.list vs) := by
  have hn : ∃ c s, R.nilT = .const c s := by obtain ⟨c, s, h, -⟩ := hg.econst; exact ⟨c, s, h⟩
  have dvar : ∀ {v : VE} {w}, (∀ w, ρ v.y w → w = strip (η v.y)) → Den Fresh Bi S L ρ (.var v.y) w → w = strip (η v.y) := by
    intro v w h hD
    cases hD with
    | other h => simp [known] at h
    | var h' => exact h _ h'
  induction h with
  | var hk =>
    obtain ⟨h1, h2⟩ := hO _ List.mem_cons_self
    obtain ⟨t, h3, h4⟩ := held_own hk h1
    exact ⟨_, _, t, rfl, h3, h4, fun w => dvar h2⟩
  | raw hk =>
    obtain ⟨h1, h2⟩ := hO _ List.mem_cons_self
    obtain ⟨n, t₀, -, h3, h4⟩ := held_raw hk h1
    refine ⟨_, _, _, rfl, h3, ?_, fun w => dvar h2⟩
    simpa [Term.subst, Term.substs] using (AxEq.cong (xs := []) (ys := []) h4)
  | nat n =>
    refine ⟨_, _, _, rfl, .nat n, by rw [subst_natLit]; exact .refl, fun w hD => ?_⟩
    exact hD.data_eq rfl
  | aux =>
    obtain ⟨k, h1, h2⟩ := hO _ List.mem_cons_self
    exact ⟨_, _, _, rfl, .nat k, h1, h2⟩
  | comp =>
    obtain ⟨v, t, h1, h2, h3⟩ := hO _ List.mem_cons_self
    exact ⟨_, v, t, rfl, h1, h2, h3⟩
  | syn hx _ _ _ ih =>
    obtain ⟨P, v, t, h1, h2, h3⟩ := ih hO
    exact ⟨P, v, t, h1, .syn hx h2, h3⟩
  | @ctor x cs tcs t' e tupled m op srt es args ts Ps Os hA hx hc hy hm he hl hl₁ hl₂ hl₃ hte h ih =>
    have he : (tupled = true ∧ e = .tup es) ∨ (tupled = false ∧ es = [e]) := by
      rcases he with ⟨h, h', -⟩ | ⟨h, h', -⟩
      exacts [.inl ⟨h, h'⟩, .inr ⟨h, h'⟩]
    have hc' : ∀ i, i < es.length → ∃ q : Exp × Term, ∀ (h₁ : i < es.length) (h₂ : i < args.length) (h₃ : i < Ps.length),
        Enc R .own args[i] q.1 q.2 ∧ AxEq M (Ps[i].subst σ) q.2 ∧ ∀ w, Den Fresh Bi S L ρ es[i] w → w = strip q.1 := by
      intro i hi
      obtain ⟨P, v, t, h1, h2, h3⟩ := ih i hi (by omega) (by omega) (by omega) fun o ho =>
        hO o (List.mem_flatten.mpr ⟨_, List.getElem_mem _, ho⟩)
      simp at h1; subst h1
      exact ⟨(v, t), fun _ _ _ => ⟨(hte i (by omega) (by omega)).enc h2, h3⟩⟩
    obtain ⟨qs, hlq, hq⟩ := choose_list hc'
    refine ⟨_, .inj (.var x []) m (if tupled then .tup (qs.map (·.1)) else (qs.map (·.1)).headD (.tup [])) (some trueqpr),
      ctorT op srt (qs.map (·.2)), rfl, ?_, ?_, ?_⟩
    · refine .ctor (es := qs.map (·.1)) _ hx hc ?_ (by simp; omega) (by simp) fun i h₁ h₂ h₃ => ?_
      · rcases he with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · refine .inr ⟨rfl, ?_⟩
          match qs, hlq with
          | [q], _ => rfl
      · simp only [List.length_map] at h₁
        simp only [List.getElem_map]
        exact (hq i h₁ (by omega) h₂ (by omega)).1
    · rw [subst_ctorT]
      refine ctorT_cong (List.forall₂_iff_get.mpr ⟨by simp; omega, fun i h₁ h₂ => ?_⟩)
      simp only [List.length_map] at h₁ h₂
      simpa using (hq i h₂ (by omega) (by omega) h₁).2.1
    · intro w hD
      cases hD with
      | other h => simp [known] at h
      | inj hD =>
        rename_i w'
        have key : ∀ ws : List Exp, es.length = ws.length → (∀ i (h₁ : i < es.length) (h₂ : i < ws.length),
            Den Fresh Bi S L ρ es[i] ws[i]) → ws = (qs.map (·.1)).map strip := by
          intro ws hl hi
          refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
          simp only [List.length_map] at h₂
          simpa using (hq i h₂ (by omega) (by omega) (by omega)).2.2 _ (hi i (by omega) h₁)
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hD with
          | other h => simp [known] at h
          | tup hl hi => rw [key _ hl hi]; simp [strip, stripL_eq]
        · have := key [w'] (by simp) (by intro i h₁ h₂; simp at h₁; subst h₁; exact hD)
          match qs, hlq, this with
          | [q], _, h => simp at h; simp [strip, h]
  | wrap hx hc _ _ ih =>
    obtain ⟨P, v, t, h1, h2, h3, h4⟩ := ih fun o ho => hO o (by simp [ho])
    cases h1
    refine ⟨_, _, t, rfl, .transp dT hx hc h2, h3, fun w hD => ?_⟩
    cases hD with
    | other h => simp [known] at h
    | inj hD => cases hD with
      | other h => simp [known] at h
      | @tup _ _ _ ws hl hi =>
        match ws, hl with
        | [w], _ => have := h4 _ (hi 0 (by simp) (by simp)); simp at this; simp [strip, stripL, this]
  | seq _ _ ih =>
    obtain ⟨vs, ⟨gs, h1, h2, h3⟩, h4⟩ := ih hO
    refine ⟨_, .list vs, _, rfl, .list h2 h3, ?_, h4⟩
    rw [subst_seqT hn]
    refine (seq_flat hg ?_ fun t ht => ?_).1
    · rw [List.forall₂_map_left_iff]; exact h1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact hsort _ _ _ (h3 i (by omega) hi)
  | @opt t z t' v hk ht hz =>
    obtain ⟨h1, h2⟩ := hO _ List.mem_cons_self
    obtain ⟨u, h3, h4⟩ := held_own hk h1
    refine ⟨_, _, u, rfl, ht ▸ h3, h4, fun w hD => ?_⟩
    cases hD with
    | other h => simp [known, hz, bodyB, supNe, core] at h
    | quest0 h => exact dvar h2 h
    | quest1 h hb => cases hb; exact dvar h2 h
    | star hi => simp at hi
  | nil => exact ⟨[], ⟨[], .nil, rfl, by simp⟩, fun w hD => hD.data_eq rfl⟩
  | nest _ ih =>
    obtain ⟨vs, ⟨gs, h1, h2, h3⟩, h4⟩ := ih hO
    refine ⟨vs, parts_one (g := gs.flatten) ?_ h2 h3, h4⟩
    rw [subst_seqT hn]
    refine (seq_flat hg ?_ fun t ht => ?_).1
    · rw [List.forall₂_map_left_iff]; exact h1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact hsort _ _ _ (h3 i (by omega) hi)
  | @cons t P e O es Ps O' hc _ _ _ ih ih' =>
    obtain ⟨_, v, u, h1, h2, h3, h4⟩ := ih fun o ho => hO o (by simp [ho])
    cases h1
    obtain ⟨vs, h5, h6⟩ := ih' fun o ho => hO o (by simp [ho])
    refine ⟨v :: vs, Parts.append (Ps := [P]) (A := [v]) (parts_one (g := [u]) h3 rfl ?_) h5, fun w hD => ?_⟩
    · intro i h₁ h₂; simp at h₁; subst h₁; exact .elemOther hc h2
    · cases hD with
      | other h => simp [known] at h
      | @list _ _ _ ws hl hi =>
        match ws, hl with
        | w :: ws, hl =>
          have h7 := h4 _ (hi 0 (by simp) (by simp))
          have h8 := h6 _ (.list (by simpa using hl) fun i h₁ h₂ => hi (i + 1) (by simpa using h₁) (by simpa using h₂))
          simp [strip, stripL] at h7 h8 ⊢; exact ⟨h7, h8⟩
  | @consSub x₁ x₂ es Ps O' v hk ht hs hc _ ih' =>
    obtain ⟨h1, h2⟩ := hO _ (by simp : Occ.var v ∈ _)
    obtain ⟨u, h3, h4⟩ := held_own hk h1
    obtain ⟨vs, h5, h6⟩ := ih' fun o ho => hO o (by simp [ho])
    rw [ht] at h3
    refine ⟨η v.y :: vs, Parts.append (Ps := [_]) (A := [η v.y]) (parts_one (g := [u]) h4 rfl ?_) h5, fun w hD => ?_⟩
    · intro i h₁ h₂; simp at h₁; subst h₁; exact .elemOther hc (hs.enc h3)
    · cases hD with
      | other h => simp [known] at h
      | @list _ _ _ ws hl hi =>
        match ws, hl with
        | w :: ws, hl =>
          have h7 := hi 0 (by simp) (by simp)
          have h8 := h6 _ (.list (by simpa using hl) fun i h₁ h₂ => hi (i + 1) (by simpa using h₁) (by simpa using h₂))
          simp only [List.getElem_cons_zero] at h7
          cases h7 with
          | other h => simp [known, core] at h
          | sub h7 h9 =>
            rw [dvar h2 h7] at h9
            simp [strip, stripL] at h8 ⊢; exact ⟨hO (.sub v x₁ x₂) (by simp) _ _ _ h3 h9, h8⟩
  | @it t z it O t' v hk ht hz hi =>
    obtain ⟨h1, h2⟩ := hO _ (by simp : Occ.var v ∈ _)
    obtain ⟨u, h3, h4⟩ := held_own hk h1
    rw [ht] at h3
    obtain ⟨vs, ts, h5, rfl, h6, h7⟩ := enc_list_inv h3
    obtain ⟨hkn, hq⟩ := itOk_known (t := t') hz (by simp [bodyB] : bodyB z (.var z) = true) hi
    refine ⟨vs, parts_one h4 h6 h7, fun w hD => ?_⟩
    obtain ⟨cs, ws, rfl, hD, hl, hb, -⟩ := den_body hD hkn hq
    rw [← h5, ← dvar h2 hD]
    congr 1
    refine List.ext_getElem hl.symm fun i h₁ h₂ => ?_
    have := hb i h₂ h₁
    generalize ws[i] = a, cs[i] = b at this
    cases this; rfl
  | @itSub x₁ x₂ z it O t' v hk ht hs hc₁ hc hz hi =>
    obtain ⟨h1, h2⟩ := hO _ (by simp : Occ.var v ∈ _)
    obtain ⟨u, h3, h4⟩ := held_own hk h1
    rw [ht] at h3
    obtain ⟨vs, ts, h5, rfl, h6, h7⟩ := enc_list_inv h3
    obtain ⟨hkn, hq⟩ := itOk_known (t := t') hz (by simp [bodyB] : bodyB z (.sub (.var z) (.var x₁ []) (.var x₂ [])) = true) hi
    refine ⟨vs, parts_one h4 h6 fun i h₁ h₂ => .elemOther hc (hs.enc (elem_other hc₁ (h7 i h₁ h₂))), fun w hD => ?_⟩
    obtain ⟨cs, ws, rfl, hD, hl, hb, -⟩ := den_body hD hkn hq
    have h8 := dvar h2 hD
    rw [h5] at h8
    simp only [strip, stripL_eq, Exp.list.injEq] at h8 ⊢
    subst h8
    refine List.ext_getElem hl.symm fun i h₁ h₂ => ?_
    simp only [List.length_map] at h₂
    have := hb i (by simpa using h₂) h₁
    simp only [List.getElem_map] at this ⊢
    cases this with
    | sub h => exact hO (.sub v x₁ x₂) (by simp) _ _ _ (elem_other hc₁ (h7 i h₂ (by omega))) h
  | cat _ _ ih₁ ih₂ =>
    obtain ⟨vs, h1, h2⟩ := ih₁ fun o ho => hO o (by simp [ho])
    obtain ⟨us, h3, h4⟩ := ih₂ fun o ho => hO o (by simp [ho])
    refine ⟨vs ++ us, h1.append h3, fun w hD => ?_⟩
    cases hD with
    | other h => simp [known] at h
    | cat h5 h6 h7 =>
      rw [h2 _ h5, h4 _ h6] at h7
      simpa [strip, CatW, stripL_eq] using h7

end

end RuleTr
