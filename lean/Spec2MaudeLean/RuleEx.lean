import Spec2MaudeLean.RulePg

/-!
# The values of the variables, IL side (step 13 of `PLAN.md`)

If the left-hand side `e` of a rule denotes a well-typed value `v`, every variable of `e` has a
well-typed value (`ext_il`). A coerced variable (`val <: admininstr`) has the value itself, at
the smaller type (`sub_down`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The cases of a declared variant have different names. -/
def UniqS (S : Store) : Prop :=
  ∀ x tcs, lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩ → (tcs.map TypCase.m).Nodup

/-- The facts on a coercion `x₁ <: x₂` in a pattern. `F`: the types without records. -/
structure Dn (S : Store) (R : Rep) (F : List Id) (x₁ x₂ : Id) : Prop where
  sub : SubTy S R x₁ x₂
  ne : x₁ ≠ x₂
  mem : x₁ ∈ F
  self : ∀ x ∈ [x₁, x₂], ∀ tcs, lookupTyp S x = some ⟨[], [.mk [] [] (.variant tcs)]⟩ → ∀ tc ∈ tcs, tc.tp.t ≠ .var x []
  link : ∀ tcs cs, lookupTyp S x₁ = some ⟨[], [.mk [] [] (.variant tcs)]⟩ → R.shape x₁ = some (.variant cs) →
    (∀ tc ∈ tcs, ∃ c ∈ cs, c.m = tc.m) ∧ ∀ c ∈ cs, ∃ tc ∈ tcs, tc.m = c.m

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {R : Rep} {M : Module} {L : List Id}
  {ρ : Id → Exp → Prop} {Q : TrP}

theorem uniq_case {tcs : List TypCase} (hn : (tcs.map TypCase.m).Nodup) (h : tc ∈ tcs) (h' : tc' ∈ tcs) (hm : tc.m = tc'.m) :
    tc = tc' := nodup_map_inj hn _ h _ h' hm

/-- The case of an encoded value. -/
theorem enc_case (hx : R.shape x = some (.variant cs)) (h : Enc R .own (.var x as) v t) :
    ∃ c ∈ cs, ∃ t₀ e, v = .inj t₀ c.m e (some trueqpr) := by
  cases h with
  | syn hx' => rw [hx] at hx'; cases hx'
  | str _ hx' => rw [hx] at hx'; cases hx'
  | ctor _ hx' hc | transp _ hx' hc | whole _ hx' hc | natw _ _ hx' hc =>
    rw [hx] at hx'; cases hx'; exact ⟨_, hc, _, _, rfl⟩

theorem sub_down (hR : RepWF R) (hU : UniqS S) (hd : Dn S R F x₁ x₂) (hw : WT Fresh Bi S (.var x₂ []) v)
    (he : Enc R .own (.var x₂ []) v t) {tcs₁ : List TypCase}
    (hl₁ : lookupTyp S x₁ = some ⟨[], [.mk [] [] (.variant tcs₁)]⟩)
    (hm : ∃ tc ∈ tcs₁, ∃ t₀ e, v = .inj t₀ tc.m e (some trueqpr)) :
    ∃ u, strip u = strip v ∧ WT Fresh Bi S (.var x₁ []) u ∧ Enc R .own (.var x₁ []) u t := by
  obtain ⟨tcs₁', tcs₂, h1, h2, h3⟩ := hd.sub.decl
  rw [hl₁] at h1; cases h1
  obtain ⟨cs₁, cs₂, h4, h5, h6, h7⟩ := hd.sub.rep
  obtain ⟨tc, htc, t₁, e₁, rfl⟩ := hm
  obtain ⟨t₀, m, e, t', qp, qp', h8, h9, h10, -, h12, h13⟩ := wt_case' h2 hw
  cases h8
  have h14 : tc = .mk tc.m (.mk t' qp) := uniq_case (hU _ _ h2) (h3 _ htc) h9 rfl
  refine ⟨.inj (.var x₁ []) tc.m e₁ (some trueqpr), by simp [strip], ?_, ?_⟩
  · exact .inj (okTyp_nul hl₁) (expand_var hl₁) (h14 ▸ htc) h10 h12 h13
  · obtain ⟨c, hc, hcm⟩ := (hd.link _ _ hl₁ h4).1 _ htc
    obtain ⟨m, op, srt, args, tp, rfl⟩ := h7 _ hc
    cases he with
    | syn hx => rw [h5] at hx; cases hx
    | ctor _ hx hc' he hl hl' h =>
      rw [h5] at hx; cases hx
      have := hR.caseUniq _ _ h5 _ (h6 _ hc) _ hc' hcm
      rw [this] at hc
      exact .ctor _ h4 hc he hl hl' h
    | transp _ hx hc' | whole _ hx hc' | natw _ _ hx hc' =>
      rw [h5] at hx; cases hx
      have := hR.caseUniq _ _ h5 _ (h6 _ hc) _ hc' hcm
      cases this

/-- A coercion that gives a well-typed value was applied to this value. -/
theorem sub_inv (hR : RepWF R) (hU : UniqS S) (hF : FrOk R F) (hd : Dn S R F x₁ x₂) (hw : WT Fresh Bi S (.var x₂ []) v)
    (he : Enc R .own (.var x₂ []) v t) (hc : Co Fresh Bi S (.var x₁ []) (.var x₂ []) c (strip v)) :
    c = strip v ∧ ∃ u, strip u = strip v ∧ WT Fresh Bi S (.var x₁ []) u ∧ Enc R .own (.var x₁ []) u t := by
  obtain ⟨tcs₁, tcs₂, h1, h2, h3⟩ := hd.sub.decl
  obtain ⟨m, c', w', h4, h5, tc, htc, hm⟩ := co_head hd.ne h1 (hd.self _ (by simp) _ h1) h2 (hd.self _ (by simp) _ h2) hc
  obtain ⟨t₀, m', e, _, _, _, rfl, -⟩ := wt_case' h2 hw
  simp only [strip, Exp.inj.injEq] at h5
  obtain ⟨u, h6, h7, h8⟩ := sub_down hR hU hd hw he h1 ⟨tc, htc, t₀, e, by rw [hm, h5.2.1]⟩
  refine ⟨(co_noStr hc (.inr ?_)).symm, u, h6, h7, h8⟩
  rw [← h6]
  exact enc_noStr hF h8 (by simp [frB, hd.mem])

/-! ## Payloads -/

/-- The components of a well-typed payload are well typed. `hj`: the constant components of the
value are those of the pattern. -/
theorem comp_wt {tbs : List TypBind} {es vs : List Exp} (hw : WT Fresh Bi S (.tup tbs) (.tup vs)) (hl : es.length = vs.length)
    (hj : ∀ j (h₁ : j < es.length) (h₂ : j < vs.length) y m, es[j] = .inj (.var y []) m (.tup []) none →
      strip vs[j] = .inj dT m (.tup []) none) (hc : Comp S tbs es i τ) (hi : i < vs.length) : WT Fresh Bi S τ vs[i] := by
  obtain ⟨h1, -, h2⟩ := wt_tup hw
  cases hc with
  | ind h ht =>
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h
    have := (h2 i hi h3).1
    rw [h4] at this; exact this ht
  | @dep j b x z y _ _ m _ h hb hn he hl' hy hm =>
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨h7, h8⟩ := List.getElem?_eq_some_iff.mp he
    have h9 := (h2 (j + 1) hi h3).2 j x b rfl (by omega) h5 (by rw [h4]; rfl) (by rw [h6]; rfl) fun k hk =>
      hn k hk _ (List.getElem?_eq_getElem (by omega))
    have h10 := (h2 j (by omega) h5).1
    rw [h6] at h10
    exact wt_dep hl' hy hm (h10 (.nul hy)) (hj j h7 (by omega) y m h8) h9

theorem wt_iter_ok (h : WT Fresh Bi S (.iter t .star) (.list vs)) :
    Holds Fresh Bi (.okTyp (storeenv S) t) ∧ ∀ u ∈ vs, WT Fresh Bi S t u := by
  obtain ⟨vs', h1, h2⟩ := wt_list h
  cases h1
  refine ⟨?_, h2⟩
  generalize hτ : Typ.iter t .star = τ at h
  generalize hv : Exp.list vs = v at h
  cases h with
  | list ht => cases hτ; exact ht
  | _ => first | (cases hτ; done) | (cases hv; done)

theorem enc_nat_wt (h : Enc R .own natT v t) : ∃ n, v = .num (.nat n) ∧ t = natLit n := by
  cases h with | nat n => exact ⟨n, rfl, rfl⟩

/-! ## The variables of a pattern -/

/-- The value of an occurrence. -/
def OccI (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (R : Rep) (L : List Id) (ρ : Id → Exp → Prop) : Occ → Prop
  | .var v => ∃ u t, WT Fresh Bi S v.τ u ∧ Enc R .own v.τ u t ∧ ρ v.y (strip u)
  | .aux a => ∃ k, Den Fresh Bi S L ρ a.e (.num (.nat k))
  | .len y n => ∃ ws, ρ y (.list ws) ∧ ρ n (.num (.nat ws.length))
  | _ => True

theorem den_var (h : Den Fresh Bi S L ρ (.var y) w) : ρ y w := by
  cases h with
  | other h => simp [known] at h
  | var h => exact h

theorem den_cons {e : Exp} {es : List Exp} {v : Exp} {vs : List Exp}
    (h : Den Fresh Bi S L ρ (.list (e :: es)) (strip (.list (v :: vs)))) :
    Den Fresh Bi S L ρ e (strip v) ∧ Den Fresh Bi S L ρ (.list es) (strip (.list vs)) := by
  change Den Fresh Bi S L ρ (.list (e :: es)) (.list (strip v :: stripL vs)) at h
  cases h with
  | other h => simp [known] at h
  | list hl h => exact ⟨h 0 (by simp) (by simp), .list (by simpa using hl) fun i a b => h (i + 1) (by simpa using a) (by simpa using b)⟩

theorem den_list_ne {e : Exp} {es : List Exp} (h : Den Fresh Bi S L ρ (.list (e :: es)) (strip (.list vs))) :
    ∃ v vs', vs = v :: vs' := by
  cases vs with
  | cons v vs => exact ⟨v, vs, rfl⟩
  | nil =>
    change Den Fresh Bi S L ρ (.list (e :: es)) (.list []) at h
    cases h with
    | other h => simp [known] at h
    | list hl h => simp at hl

/-- What `ext_il` says of a value. -/
def ExI (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (R : Rep) (L : List Id) (ρ : Id → Exp → Prop) (O : List Occ) (e : Exp) :
    Bool → Typ → Prop
  | false, τ => ∀ v t, WT Fresh Bi S τ v → Enc R .own τ v t → Den Fresh Bi S L ρ e (strip v) → ∀ o ∈ O, OccI Fresh Bi S R L ρ o
  | true, τ => ∀ vs : List Exp, Holds Fresh Bi (.okTyp (storeenv S) τ) → (∀ u ∈ vs, WT Fresh Bi S τ u ∧ ∃ t, Enc R .elem τ u t) →
      Den Fresh Bi S L ρ e (strip (.list vs)) → ∀ o ∈ O, OccI Fresh Bi S R L ρ o

theorem list_enc {t : Typ} {vs : List Exp} (h : ∀ u ∈ vs, ∃ t', Enc R .elem t u t') : ∃ t', Enc R .own (.iter t .star) (.list vs) t' := by
  obtain ⟨ts, hl, h⟩ := choose_list (n := vs.length) (P := fun i t' => ∀ h : i < vs.length, Enc R .elem t vs[i] t') fun i hi => by
    obtain ⟨t', h'⟩ := h _ (List.getElem_mem hi); exact ⟨t', fun _ => h'⟩
  exact ⟨_, .list hl.symm fun i h₁ h₂ => h i h₂ h₁⟩

theorem it_len (hok : ItOk y z it O) (hD : ∀ i n, it = .sup i n → Den Fresh Bi S L ρ n (.num (.nat k))) {ws : List Exp}
    (hy : ρ y (.list ws)) (hk : ws.length = k) : ∀ o ∈ O, OccI Fresh Bi S R L ρ o := by
  unfold ItOk at hok
  split at hok
  · subst hok; simp
  · obtain ⟨-, rfl⟩ := hok
    intro o ho; obtain rfl := List.mem_singleton.mp ho
    exact ⟨ws, hy, by rw [hk]; exact den_var (hD _ _ rfl)⟩
  · exact hok.elim

theorem ext_il (hR : RepWF R) (hU : UniqS S) (hF : FrOk R F) (h : Tr S R L Q b τ e Ps O)
    (hdn : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ O → Dn S R F x₁ x₂) : ExI Fresh Bi S R L ρ O e b τ := by
  induction h with
  | var | raw =>
    intro v t hw he hD o ho; obtain rfl := List.mem_singleton.mp ho
    exact ⟨v, t, hw, he, den_var hD⟩
  | nat => intro v t _ _ _ o ho; cases ho
  | aux =>
    intro v t _ he hD o ho; obtain rfl := List.mem_singleton.mp ho
    obtain ⟨n, rfl, -⟩ := enc_nat_wt he
    exact ⟨n, hD⟩
  | comp => intro v t _ _ _ o ho; obtain rfl := List.mem_singleton.mp ho; trivial
  | syn hx hl ht _ ih =>
    intro v t hw he hD
    obtain ⟨v', h1, h2⟩ := wt_alias hl ht hw (.inl rfl)
    cases he with
    | syn hx' he =>
      rw [hx] at hx'; cases hx'
      exact ih hdn v' t h2 (enc_sameVal he (strip_sameVal (wt_val hw) (wt_val h2) h1.symm)) (h1 ▸ hD)
    | ctor _ hx' | transp _ hx' | whole _ hx' | natw _ _ hx' | str _ hx' => rw [hx] at hx'; cases hx'
  | @ctor x cs tcs t' e tupled m op srt es args ts Ps Os hA hx hc hy hm he hl hl₁ hl₂ hl₃ hte h ih =>
    intro v t hw henc hD o ho
    obtain ⟨t₀, m', e₀, t'', qp, _, rfl, h1, h2, -, -, -⟩ := wt_case' hy hw
    cases hD with
    | other h => simp [known] at h
    | inj hD =>
      have h3 := uniq_case (hU _ _ hy) h1 hm rfl
      cases h3
      obtain ⟨Oi, hOi, ho⟩ := List.mem_flatten.mp ho
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hOi
      cases henc with
      | syn hx' => rw [hx] at hx'; cases hx'
      | transp _ hx' hc' | whole _ hx' hc' | natw _ _ hx' hc' =>
        rw [hx] at hx'; cases hx'
        have := hR.caseUniq _ _ hx _ hc _ hc' rfl
        cases this
      | @ctor _ _ _ _ _ _ _ _ _ es₀ ts₀ _ hx' hc' he' hl₁' hl₂' h' =>
        rw [hx] at hx'; cases hx'
        have := hR.caseUniq _ _ hx _ hc _ hc' rfl
        cases this
        have hdn' : ∀ v x₁ x₂, .sub v x₁ x₂ ∈ Os[i] → Dn S R F x₁ x₂ := fun v x₁ x₂ h =>
          hdn v x₁ x₂ (List.mem_flatten.mpr ⟨_, List.getElem_mem _, h⟩)
        have hτ := (hte i (by omega) (by omega)).symm
        rcases he with ⟨rfl, rfl, tbs, rfl, hcp⟩ | ⟨rfl, rfl, rfl, -⟩
        · rcases he' with ⟨-, rfl⟩ | ⟨h, -⟩
          · cases hD with
            | other h => simp [known] at h
            | tup hl' hD =>
              have hs : ∀ i (h₁ : i < es.length) (h₂ : i < es₀.length), Den Fresh Bi S L ρ es[i] (strip es₀[i]) := by
                intro i h₁ h₂
                simpa [stripL_eq] using hD i h₁ (by simpa [stripL_eq] using h₂)
              have hw' := comp_wt (i := i) h2 (by omega) (fun j a b y m hj => by
                have := hs j a b; rw [hj] at this
                have h := this.data_eq rfl
                simpa [strip, stripL] using h) (hcp i ts[i] (List.getElem?_eq_getElem (by omega))) (by omega)
              exact ih i (by omega) (by omega) (by omega) hi hdn' _ _ hw' (hτ.enc (h' i (by omega) (by omega) (by omega)))
                (hs i (by omega) (by omega)) o ho
          · cases h
        · rcases he' with ⟨h, -⟩ | ⟨-, rfl⟩
          · cases h
          · obtain rfl : i = 0 := by simp at hl₃; omega
            exact ih 0 (by simp) (by simp) (by omega) hi hdn' _ _ h2 (hτ.enc (h' 0 (by simp) (by omega) (by omega))) hD o ho
  | wrap hx hc hy _ ih =>
    intro v t _ he hD o ho
    rcases List.mem_cons.mp ho with rfl | ho'
    · trivial
    obtain ⟨c, hc', t₀, e₀, rfl⟩ := enc_case hx he
    cases he with
    | syn hx' => rw [hx] at hx'; cases hx'
    | ctor _ hx' hc'' | whole _ hx' hc'' | natw _ _ hx' hc'' =>
      cases hD with
      | other h => simp [known] at h
      | inj _ =>
        rw [hx] at hx'; cases hx'
        have := hR.caseUniq _ _ hx _ hc _ hc'' rfl
        cases this
    | transp _ hx' hc'' henc =>
      cases hD with
      | other h => simp [known] at h
      | inj hD =>
        rw [hx] at hx'; cases hx'
        have := hR.caseUniq _ _ hx _ hc _ hc'' rfl
        cases this
        obtain ⟨n, rfl, rfl⟩ := enc_nat_wt henc
        cases hD with
        | other h => simp [known] at h
        | tup hl hi => exact ih (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) _ _ (.nat _) henc (hi 0 (by simp) (by simp [stripL])) o ho'
  | seq _ _ ih =>
    intro v t hw he hD
    obtain ⟨vs, ts, rfl, rfl, hl, h⟩ := enc_list_inv he
    obtain ⟨h1, h2⟩ := wt_iter_ok hw
    refine ih hdn vs h1 (fun u hu => ⟨h2 u hu, ?_⟩) hD
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ⟨_, h i hi (by omega)⟩
  | @opt t z t' v hk ht hz =>
    intro u t'' hw he hD o ho; obtain rfl := List.mem_singleton.mp ho
    refine ⟨u, t'', ht ▸ hw, ht ▸ he, ?_⟩
    generalize strip u = w at hD
    cases hD with
    | other h => simp [known, hz, bodyB, supNe, core] at h
    | quest0 h => exact den_var h
    | quest1 h hb => cases hb; exact den_var h
    | star hi => simp at hi
  | nil => intro vs _ _ _ o ho; cases ho
  | cons hc _ _ _ ih ih' =>
    intro vs hτ hvs hD o ho
    obtain ⟨v, vs, rfl⟩ := den_list_ne hD
    obtain ⟨hD₁, hD₂⟩ := den_cons hD
    obtain ⟨h1, t, h2⟩ := hvs v (by simp)
    rcases List.mem_append.mp ho with ho | ho
    · exact ih (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) v t h1 (elem_other hc h2) hD₁ o ho
    · exact ih' (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) vs hτ (fun u hu => hvs u (by simp [hu])) hD₂ o ho
  | nest _ ih => exact ih hdn
  | @consSub x₁ x₂ es Ps O' v hk ht hs hc _ ih' =>
    intro vs hτ hvs hD o ho
    obtain ⟨v₀, vs, rfl⟩ := den_list_ne hD
    obtain ⟨h0, hD₂⟩ := den_cons hD
    obtain ⟨h1, t, h2⟩ := hvs v₀ (by simp)
    cases h0 with
    | other h => simp [known, core] at h
    | sub h3 h4 =>
      obtain ⟨rfl, u, h5, h6, h7⟩ := sub_inv hR hU hF (hdn v x₁ x₂ (by simp)) h1 (elem_other hc h2) h4
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨u, t, ht ▸ h6, ht ▸ h7, h5 ▸ den_var h3⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      exact ih' (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) vs hτ (fun u hu => hvs u (by simp [hu])) hD₂ o ho
  | @it t z it O t' v hk ht hz hok =>
    intro vs hτ hvs hD
    obtain ⟨hkn, hq⟩ := itOk_known (t := t') hz (by simp [bodyB] : bodyB z (.var z) = true) hok
    obtain ⟨cs, ws, h1, h2, hl, hb, hn⟩ := den_body hD hkn hq
    simp only [strip, Exp.list.injEq] at h1; subst h1
    obtain rfl : cs = stripL vs := List.ext_getElem hl fun i h₁ h₂ => by
      have := hb i h₁ h₂
      generalize (stripL vs)[i] = a, cs[i] = b at this
      cases this; rfl
    have h3 := den_var h2
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨t'', h4⟩ := list_enc fun u hu => (hvs u hu).2
      exact ⟨.list vs, t'', ht ▸ .list hτ fun u hu => (hvs u hu).1, ht ▸ h4, h3⟩
    · exact it_len hok hn h3 rfl o ho
  | @itSub x₁ x₂ z it O t' v hk ht hs hc₁ hc hz hok =>
    intro vs hτ hvs hD
    obtain ⟨hkn, hq⟩ := itOk_known (t := t') hz (by simp [bodyB] : bodyB z (.sub (.var z) (.var x₁ []) (.var x₂ [])) = true) hok
    obtain ⟨cs, ws, h1, h2, hl, hb, hn⟩ := den_body hD hkn hq
    simp only [strip, Exp.list.injEq, stripL_eq] at h1; subst h1
    have hd := hdn v x₁ x₂ (by simp)
    obtain ⟨us, hlu, hu⟩ := choose_list (n := vs.length) (P := fun i u => ∀ (h : i < vs.length) (h' : i < cs.length),
        cs[i] = strip u ∧ WT Fresh Bi S (.var x₁ []) u ∧ ∃ t, Enc R .own (.var x₁ []) u t) fun i hi => by
      have h4 := hb i (by simpa [hl] using hi) (by simpa using hi)
      simp only [List.getElem_map] at h4
      cases h4 with
      | sub h4 =>
        obtain ⟨h5, t, h6⟩ := hvs _ (List.getElem_mem hi)
        obtain ⟨h7, u, h8, h9, h10⟩ := sub_inv hR hU hF hd h5 (elem_other hc h6) h4
        exact ⟨u, fun _ _ => ⟨h7.trans h8.symm, h9, t, h10⟩⟩
    simp only [List.length_map] at hl
    obtain rfl : cs = us.map strip := List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
      simpa using (hu i (by simpa using h₂) (by omega) h₁).1
    have h3 := den_var h2
    obtain ⟨tcs₁, _, h11, -⟩ := hs.decl
    have hus : ∀ u ∈ us, WT Fresh Bi S (.var x₁ []) u ∧ ∃ t, Enc R .elem (.var x₁ []) u t := by
      intro u hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      obtain ⟨-, h12, t, h13⟩ := hu i hi (by omega) (by simpa using hi)
      exact ⟨h12, t, .elemOther hc₁ h13⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨t'', h4⟩ := list_enc fun u hm => (hus u hm).2
      exact ⟨.list us, t'', ht ▸ .list (okTyp_nul h11) fun u hm => (hus u hm).1, ht ▸ h4, by simpa [strip, stripL_eq] using h3⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact it_len hok hn h3 (by simp) o ho
  | cat _ _ ih₁ ih₂ =>
    intro vs hτ hvs hD o ho
    cases hD with
    | other h => simp [known] at h
    | cat h1 h2 h3 =>
      simp only [strip, stripL_eq] at h3
      obtain ⟨a, b, rfl, rfl, h4⟩ := h3.list_inv
      obtain ⟨as, bs, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp h4
      rcases List.mem_append.mp ho with ho | ho
      · exact ih₁ (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) as hτ (fun u hu => hvs u (by simp [hu])) (by simpa [strip, stripL_eq] using h1) o ho
      · exact ih₂ (fun v x₁ x₂ h => hdn v x₁ x₂ (by simp [h])) bs hτ (fun u hu => hvs u (by simp [hu])) (by simpa [strip, stripL_eq] using h2) o ho

end

end RuleTr
