import Spec2MaudeLean.RuleNa

/-!
# Values of the expressions in premises (step 13 of `PLAN.md`)

`EV η e w`: with the values `η` of the quantified variables, `e` has the value `w`, and no other.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

def EV (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L : List Id) (η : Id → Exp) (e w : Exp) : Prop :=
  (∀ ρ : Id → Exp → Prop, (∀ y w, ρ y w → w = strip (η y)) → ∀ w', Den Fresh Bi S L ρ e w' → w' = w) ∧
    ∀ e', Ins L [] (VOf L η) e e' → ∃ r, Red Fresh Bi S e' r ∧ strip r = w

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp}

theorem strip_num_inv {r : Exp} (h : strip r = .num n) : r = .num n := by
  cases r with
  | num => simpa [strip] using h
  | opt o => cases o <;> simp [strip] at h
  | _ => simp [strip] at h

theorem strip_bool_inv {r : Exp} (h : strip r = .bool b) : r = .bool b := by
  cases r with
  | bool => simpa [strip] using h
  | opt o => cases o <;> simp [strip] at h
  | _ => simp [strip] at h

theorem strip_list_inv {r : Exp} (h : strip r = .list ws) : ∃ vs, r = .list vs ∧ ws = vs.map strip := by
  cases r with
  | list vs => refine ⟨vs, rfl, ?_⟩; simpa [strip, stripL_eq] using h.symm
  | opt o => cases o <;> simp [strip] at h
  | _ => simp [strip] at h

theorem EV.num (n : Num) : EV Fresh Bi S L η (.num n) (.num n) :=
  ⟨fun _ _ _ h => h.data_eq rfl, fun e' hi => by cases hi; exact ⟨_, .val (.num _), rfl⟩⟩

theorem EV.nil : EV Fresh Bi S L η (.list []) (.list []) := by
  refine ⟨fun _ _ _ h => h.data_eq rfl, fun e' hi => ?_⟩
  cases hi with
  | list hl => obtain rfl := List.eq_nil_of_length_eq_zero hl.symm; exact ⟨_, .val (.list _ (by simp)), rfl⟩

/-- From a value of the instances. -/
theorem EV.mk' {e w : Exp} (hη : ∀ y ∈ L, IsVal (η y))
    (hD : ∀ ρ : Id → Exp → Prop, (∀ y w, ρ y w → w = strip (η y)) → ∀ w', Den Fresh Bi S L ρ e w' → w' = w)
    (hP : ∀ e', Ins L [] (VOf L η) e e' → ∃ r, Red Fresh Bi S e' r) : EV Fresh Bi S L η e w := by
  refine ⟨hD, fun e' hi => ?_⟩
  obtain ⟨r, hr⟩ := hP e' hi
  refine ⟨r, hr, hD (fun y w => y ∈ L ∧ w = strip (η y)) (fun _ _ h => h.2) _ ?_⟩
  exact red_den hi hr (by rintro y a ⟨h, rfl⟩; exact hη y h) (by rintro y a ⟨h, rfl⟩; exact ⟨h, rfl⟩)

theorem EV.it {y z : Id} {t : Typ} {us : List Exp} (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (hη : ∀ y ∈ L, IsVal (η y))
    (hy : η y = .list us) (hv : IsVal (.list us)) (hz : z ∉ L) :
    EV Fresh Bi S L η (.iter (.var z) .star [.mk z t (.var y)]) (strip (.list us)) := by
  refine .mk' hη ?_ fun e' hi => ?_
  · intro ρ hρ w hD
    obtain ⟨hkn, hq⟩ := itOk_known (y := y) (O := []) (t := t) hz (by simp [bodyB] : bodyB z (.var z) = true) (it := .star) rfl
    obtain ⟨cs, ws, rfl, hD, hl, hb, -⟩ := den_body hD hkn hq
    rw [← hy]
    cases hD with
    | other h => simp [known] at h
    | var h =>
      rw [← hρ _ _ h]
      congr 1
      refine List.ext_getElem hl.symm fun i h₁ h₂ => ?_
      have := hb i h₂ h₁
      generalize ws[i] = a, cs[i] = b at this
      cases this; rfl
  · cases hi with
    | iter hb _ hz' hit hv' =>
      obtain ⟨hyL, rfl⟩ := hv'
      cases hit; cases hb
      rw [hy]
      cases hv with
      | list _ hu =>
        obtain ⟨vs, h1, h2⟩ := iter_prog hF (.var (z := z)) us (.inl rfl) fun u h => ⟨u, .val (hu u h)⟩
        exact ⟨_, .list _ h1, h2⟩

theorem EV.proj0 {y : Id} {m : Mixop} {t₀ : Typ} {n : Num} (hη : ∀ y ∈ L, IsVal (η y))
    (hy : η y = .inj t₀ m (.tup [.num n]) (some trueqpr)) :
    EV Fresh Bi S L η (.sel (.acc (.var y) (.proj .root m)) 0) (.num n) := by
  refine .mk' hη ?_ fun e' hi => ?_
  · intro ρ hρ w hD
    cases hD with
    | other h => simp [known] at h
    | sel hD hn =>
      cases hD with
      | other h => simp [known] at h
      | proj hD =>
        cases hD with
        | other h => simp [known] at h
        | root hD =>
          have := hρ _ _ (den_var hD)
          rw [hy] at this
          simp only [strip, stripL, Exp.inj.injEq, Exp.tup.injEq] at this
          obtain ⟨-, -, rfl, -⟩ := this
          simpa using hn.symm
  · cases hi with
    | sel hi => cases hi with
      | proj hi => cases hi with
        | var hv =>
          obtain ⟨-, rfl⟩ := hv
          rw [hy]
          have h0 : IsVal (.num n) := .num _
          refine ⟨.num n, h0, .reduceExp_step (.stepExp_SEL_ctx (.stepExp_ACC_PROJ_good .stepExp_ACC_ROOT)) (reduce_one ?_)⟩
          exact .stepExp_SEL_tup (fun v hv => by simp at hv; subst hv; exact h0) rfl

theorem EV.len {e : Exp} {ws : List Exp} (h : EV Fresh Bi S L η e (.list ws)) : EV Fresh Bi S L η (.len e) (.num (.nat ws.length)) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | len hD => have := h.1 ρ hρ _ hD; cases this; rfl
  · cases hi with
    | len hi =>
      obtain ⟨r, ⟨h1, h2⟩, h3⟩ := h.2 _ hi
      obtain ⟨vs, rfl, rfl⟩ := strip_list_inv h3
      refine ⟨.num (.nat vs.length), ⟨.num _, ?_⟩, by simp [strip]⟩
      cases h1 with
      | list _ hv => exact reduce_trans (reduce_lift (fun e => .len e) (fun h => .stepExp_LEN_ctx h) h2) (reduce_one (.stepExp_LEN_list hv))

theorem EV.cmpNum {e₁ e₂ : Exp} {a b : Num} {op : NumCmpop} (h₁ : EV Fresh Bi S L η e₁ (.num a)) (h₂ : EV Fresh Bi S L η e₂ (.num b))
    (hc : numcmp op a b = some c) : EV Fresh Bi S L η (.cmp (.num op) e₁ e₂) (.bool c) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | cmpNum h h' hb =>
      have h3 := h₁.1 ρ hρ _ h; have h4 := h₂.1 ρ hρ _ h'
      cases h3; cases h4; rw [hc] at hb; cases hb; rfl
  · cases hi with
    | cmp hi hi' =>
      obtain ⟨r, ⟨-, h1⟩, h2⟩ := h₁.2 _ hi
      obtain ⟨r', ⟨-, h3⟩, h4⟩ := h₂.2 _ hi'
      obtain rfl := strip_num_inv h2; obtain rfl := strip_num_inv h4
      refine ⟨.bool c, ⟨.bool _, ?_⟩, rfl⟩
      refine reduce_trans (reduce_lift (fun e => .cmp _ e _) (fun h => .stepExp_CMP_ctx1 h) h1) ?_
      exact reduce_trans (reduce_lift (fun e => .cmp _ _ e) (fun h => .stepExp_CMP_ctx2 h) h3) (reduce_one (.stepExp_CMP_NUM hc))

theorem EV.eq {e₁ e₂ w₁ w₂ : Exp} {b : Bool} (h₁ : EV Fresh Bi S L η e₁ w₁) (h₂ : EV Fresh Bi S L η e₂ w₂) (hb : b = true ↔ w₁ = w₂) :
    EV Fresh Bi S L η (.cmp (.poly .eq) e₁ e₂) (.bool b) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | eq h h' hb' =>
      rw [h₁.1 ρ hρ _ h, h₂.1 ρ hρ _ h', ← hb] at hb'
      rw [Bool.eq_iff_iff.mpr hb']
  · cases hi with
    | cmp hi hi' =>
      obtain ⟨r, ⟨h0, h1⟩, h2⟩ := h₁.2 _ hi
      obtain ⟨r', ⟨h0', h3⟩, h4⟩ := h₂.2 _ hi'
      refine ⟨.bool b, ⟨.bool _, ?_⟩, rfl⟩
      refine reduce_trans (reduce_lift (fun e => .cmp _ e _) (fun h => .stepExp_CMP_ctx1 h) h1) ?_
      refine reduce_trans (reduce_lift (fun e => .cmp _ _ e) (fun h => .stepExp_CMP_ctx2 h) h3) (reduce_one ?_)
      rw [← h2, ← h4, strip_eq_iff h0 h0'] at hb
      cases b with
      | true => exact .stepExp_CMP_EQ_true h0 h0' (hb.mp rfl)
      | false => exact .stepExp_CMP_EQ_false h0 h0' fun h => by cases hb.mpr h

theorem EV.ne {e₁ e₂ w₁ w₂ : Exp} {b : Bool} (h₁ : EV Fresh Bi S L η e₁ w₁) (h₂ : EV Fresh Bi S L η e₂ w₂) (hb : b = true ↔ w₁ ≠ w₂) :
    EV Fresh Bi S L η (.cmp (.poly .ne) e₁ e₂) (.bool b) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | ne h h' hb' =>
      rw [h₁.1 ρ hρ _ h, h₂.1 ρ hρ _ h', ← hb] at hb'
      rw [Bool.eq_iff_iff.mpr hb']
  · cases hi with
    | cmp hi hi' =>
      obtain ⟨r, ⟨h0, h1⟩, h2⟩ := h₁.2 _ hi
      obtain ⟨r', ⟨h0', h3⟩, h4⟩ := h₂.2 _ hi'
      refine ⟨.bool b, ⟨.bool _, ?_⟩, rfl⟩
      refine reduce_trans (reduce_lift (fun e => .cmp _ e _) (fun h => .stepExp_CMP_ctx1 h) h1) ?_
      refine reduce_trans (reduce_lift (fun e => .cmp _ _ e) (fun h => .stepExp_CMP_ctx2 h) h3) (reduce_one ?_)
      rw [← h2, ← h4, ne_eq, strip_eq_iff h0 h0'] at hb
      cases b with
      | true => exact .stepExp_CMP_NE_true h0 h0' (hb.mp rfl)
      | false => exact .stepExp_CMP_NE_false h0 h0' (by by_contra h; cases hb.mpr h)

theorem EV.binBool {e₁ e₂ : Exp} {a b : Bool} {op : BoolBinop} (h₁ : EV Fresh Bi S L η e₁ (.bool a)) (h₂ : EV Fresh Bi S L η e₂ (.bool b)) :
    EV Fresh Bi S L η (.bin (.bool op) e₁ e₂) (.bool (boolbin op a b)) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | binBool h h' =>
      have h3 := h₁.1 ρ hρ _ h; have h4 := h₂.1 ρ hρ _ h'
      cases h3; cases h4; rfl
  · cases hi with
    | bin hi hi' =>
      obtain ⟨r, ⟨-, h1⟩, h2⟩ := h₁.2 _ hi
      obtain ⟨r', ⟨-, h3⟩, h4⟩ := h₂.2 _ hi'
      obtain rfl := strip_bool_inv h2; obtain rfl := strip_bool_inv h4
      refine ⟨.bool _, ⟨.bool _, ?_⟩, rfl⟩
      refine reduce_trans (reduce_lift (fun e => .bin _ e _) (fun h => .stepExp_BIN_ctx1 h) h1) ?_
      exact reduce_trans (reduce_lift (fun e => .bin _ _ e) (fun h => .stepExp_BIN_ctx2 h) h3) (reduce_one .stepExp_BIN_BOOL)

theorem EV.binNum {e₁ e₂ : Exp} {a b c : Num} {op : NumBinop} (h₁ : EV Fresh Bi S L η e₁ (.num a)) (h₂ : EV Fresh Bi S L η e₂ (.num b))
    (hc : numbin op a b = some c) : EV Fresh Bi S L η (.bin (.num op) e₁ e₂) (.num c) := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | binNum h h' hb =>
      have h3 := h₁.1 ρ hρ _ h; have h4 := h₂.1 ρ hρ _ h'
      cases h3; cases h4; rw [hc] at hb; cases hb; rfl
  · cases hi with
    | bin hi hi' =>
      obtain ⟨r, ⟨-, h1⟩, h2⟩ := h₁.2 _ hi
      obtain ⟨r', ⟨-, h3⟩, h4⟩ := h₂.2 _ hi'
      obtain rfl := strip_num_inv h2; obtain rfl := strip_num_inv h4
      refine ⟨.num c, ⟨.num _, ?_⟩, rfl⟩
      refine reduce_trans (reduce_lift (fun e => .bin _ e _) (fun h => .stepExp_BIN_ctx1 h) h1) ?_
      exact reduce_trans (reduce_lift (fun e => .bin _ _ e) (fun h => .stepExp_BIN_ctx2 h) h3) (reduce_one (.stepExp_BIN_NUM hc))

theorem EV.idx {e i : Exp} {ws : List Exp} {n : ℕ} {w : Exp} (h₁ : EV Fresh Bi S L η e (.list ws)) (h₂ : EV Fresh Bi S L η i (.num (.nat n)))
    (hn : ws[n]? = some w) : EV Fresh Bi S L η (.acc e (.idx .root i)) w := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | idx h h' hb =>
      cases h with
      | other h => simp [known] at h
      | root h =>
        have h3 := h₁.1 ρ hρ _ h; have h4 := h₂.1 ρ hρ _ h'
        cases h3; cases h4; rw [hn] at hb; cases hb; rfl
  · cases hi with
    | idx hi hi' =>
      obtain ⟨r, ⟨h0, h1⟩, h2⟩ := h₁.2 _ hi
      obtain ⟨r', ⟨-, h3⟩, h4⟩ := h₂.2 _ hi'
      obtain ⟨vs, rfl, rfl⟩ := strip_list_inv h2; obtain rfl := strip_num_inv h4
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hn
      obtain ⟨v, hn, rfl⟩ := hn
      cases h0 with
      | list _ hv =>
        have hlt := (List.getElem?_eq_some_iff.mp hn).1
        refine ⟨v, ⟨hv v (List.mem_of_getElem? hn), ?_⟩, rfl⟩
        refine reduce_trans (reduce_lift (fun e => .acc e _) (fun h => .stepExp_ACC_ctx1 h) h1) ?_
        refine reduce_trans (reduce_lift (fun e => .acc _ (.idx .root e)) (fun h => .stepExp_ACC_ctx2 (.stepPath_IDX_ctx2 h)) h3) (reduce_one ?_)
        exact .stepExp_ACC_IDX_inb .stepExp_ACC_ROOT hv hlt hn

end

end RuleTr
