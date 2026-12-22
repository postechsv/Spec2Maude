import Spec2MaudeLean.RuleCo

/-!
# Instances of the expressions of a rule (step 13 of `PLAN.md`)

A rule is used after two substitutions: its quantified variables are renamed, then replaced by
values. `Ins V e e'` describes the result: `e'` is `e` with every variable `y` replaced by some
`a` with `V y a`, up to the names bound by iterations.

* `ins_refl`, `ins_step`: `Ins` holds before the substitutions and is kept by each of them.
* `ins_den`: what an instance denotes, the expression denotes.
-/

namespace RuleTr

set_option linter.unusedSectionVars false

open Formal DefIL RelEv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The body of an iteration. -/
inductive Bd (z z' : Id) : Exp → Exp → Prop
  | var : Bd z z' (.var z) (.var z')
  | sub : Bd z z' (.sub (.var z) (.var x₁ []) (.var x₂ [])) (.sub (.var z') (.var x₁ []) (.var x₂ []))

inductive ItI (V : Id → Exp → Prop) (z z' : Id) : Iter → Iter → Prop
  | star : ItI V z z' .star .star
  | quest : ItI V z z' .quest .quest
  | sup (h : V n a) (hz : i ≠ z) (hz' : i' ≠ z') : ItI V z z' (.sup i (.var n)) (.sup i' a)

/-- `L₀`: the quantified variables of the rule, `L`: the free names of the instance. -/
inductive Ins (L₀ L : List Id) (V : Id → Exp → Prop) : Exp → Exp → Prop
  | var (h : V y a) : Ins L₀ L V (.var y) a
  | num : Ins L₀ L V (.num n) (.num n)
  | tup (hl : es.length = es'.length) (h : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), Ins L₀ L V es[i] es'[i]) :
      Ins L₀ L V (.tup es) (.tup es')
  | list (hl : es.length = es'.length) (h : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), Ins L₀ L V es[i] es'[i]) :
      Ins L₀ L V (.list es) (.list es')
  | inj (h : Ins L₀ L V e e') : Ins L₀ L V (.inj (.var y []) m e none) (.inj (.var y []) m e' none)
  | sub (h : V y a) : Ins L₀ L V (.sub (.var y) (.var x₁ []) (.var x₂ [])) (.sub a (.var x₁ []) (.var x₂ []))
  | iter (hb : Bd z z' b b') (hz : z ∉ L₀) (hz' : z' ∉ L) (hi : ItI V z z' it it') (hv : V y a) :
      Ins L₀ L V (.iter b it [.mk z t (.var y)]) (.iter b' it' [.mk z' t' a])
  | cat (h₁ : Ins L₀ L V e₁ e₁') (h₂ : Ins L₀ L V e₂ e₂') : Ins L₀ L V (.cat e₁ e₂) (.cat e₁' e₂')
  | proj (h : Ins L₀ L V e e') : Ins L₀ L V (.acc e (.proj .root m)) (.acc e' (.proj .root m))
  | dot (h : Ins L₀ L V e e') : Ins L₀ L V (.acc e (.dot .root m)) (.acc e' (.dot .root m))
  | idx (h : Ins L₀ L V e e') (h' : Ins L₀ L V i i') : Ins L₀ L V (.acc e (.idx .root i)) (.acc e' (.idx .root i'))
  | sel {n : ℕ} (h : Ins L₀ L V e e') : Ins L₀ L V (.sel e n) (.sel e' n)
  | len (h : Ins L₀ L V e e') : Ins L₀ L V (.len e) (.len e')
  | cmp (h₁ : Ins L₀ L V e₁ e₁') (h₂ : Ins L₀ L V e₂ e₂') : Ins L₀ L V (.cmp op e₁ e₂) (.cmp op e₁' e₂')
  | bin (h₁ : Ins L₀ L V e₁ e₁') (h₂ : Ins L₀ L V e₂ e₂') : Ins L₀ L V (.bin op e₁ e₂) (.bin op e₁' e₂')

/-! ## A test for the covered expressions -/

def bdB (z : Id) : Exp → Bool
  | .var y => y == z
  | .sub (.var y) (.var _ []) (.var _ []) => y == z
  | _ => false

def itB (L : List Id) (z : Id) : Iter → Bool
  | .star | .quest => true
  | .sup i (.var n) => i != z && L.contains n
  | _ => false

mutual
def insB (L : List Id) : Exp → Bool
  | .var y => L.contains y
  | .num _ => true
  | .tup es | .list es => insBs L es
  | .inj (.var _ []) _ e none => insB L e
  | .sub (.var y) (.var _ []) (.var _ []) => L.contains y
  | .iter b it [.mk z _ (.var y)] => (bdB z b && !L.contains z && itB L z it) && L.contains y
  | .cat a b | .cmp _ a b | .bin _ a b => insB L a && insB L b
  | .acc e (.proj .root _) => insB L e
  | .acc e (.dot .root _) => insB L e
  | .acc e (.idx .root i) => insB L e && insB L i
  | .sel e _ | .len e => insB L e
  | _ => false
def insBs (L : List Id) : List Exp → Bool
  | [] => true
  | e :: es => insB L e && insBs L es
end

theorem insBs_iff {L : List Id} : ∀ {es : List Exp}, insBs L es = true → ∀ e ∈ es, insB L e = true
  | [], _, _, h => by cases h
  | a :: es, h, e, hm => by
    simp only [insBs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact insBs_iff h.2 _ hm

theorem ins_refl_aux {L : List Id} : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → insB L e = true →
    Ins L L (fun y a => y ∈ L ∧ a = .var y) e e := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e hn h
    have many : ∀ es : List Exp, sizeOf es ≤ n → insBs L es = true →
        ∀ i (h₁ : i < es.length) (_ : i < es.length), Ins L L (fun y a => y ∈ L ∧ a = .var y) es[i] es[i] := by
      intro es hn h i h₁ _
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      exact ih _ (by omega) (insBs_iff h _ (List.getElem_mem h₁))
    unfold insB at h
    split at h
    all_goals (try simp only [Bool.and_eq_true] at h)
    all_goals (try simp only [Exp.var.sizeOf_spec, Exp.num.sizeOf_spec, Exp.tup.sizeOf_spec, Exp.list.sizeOf_spec,
      Exp.inj.sizeOf_spec, Exp.cat.sizeOf_spec, Exp.cmp.sizeOf_spec, Exp.bin.sizeOf_spec, Exp.acc.sizeOf_spec,
      Exp.sel.sizeOf_spec, Exp.len.sizeOf_spec, Path.idx.sizeOf_spec] at hn)
    · exact .var ⟨by simpa using h, rfl⟩
    · exact .num
    · exact .tup rfl (many _ (by omega) h)
    · exact .list rfl (many _ (by omega) h)
    · exact .inj (ih _ (by omega) h)
    · exact .sub ⟨by simpa using h, rfl⟩
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h2
      refine .iter ?_ h2 h2 ?_ ⟨by simpa using h4, rfl⟩
      · unfold bdB at h1
        split at h1
        · simp at h1; subst h1; exact .var
        · simp at h1; subst h1; exact .sub
        · cases h1
      · unfold itB at h3
        split at h3
        · exact .star
        · exact .quest
        · simp at h3; exact .sup ⟨h3.2, rfl⟩ h3.1 h3.1
        · cases h3
    · exact .cat (ih _ (by omega) h.1) (ih _ (by omega) h.2)
    · exact .cmp (ih _ (by omega) h.1) (ih _ (by omega) h.2)
    · exact .bin (ih _ (by omega) h.1) (ih _ (by omega) h.2)
    · exact .proj (ih _ (by omega) h)
    · exact .dot (ih _ (by omega) h)
    · exact .idx (ih _ (by omega) h.1) (ih _ (by omega) h.2)
    · exact .sel (ih _ (by omega) h)
    · exact .len (ih _ (by omega) h)
    · cases h

theorem ins_refl {L : List Id} {e : Exp} (h : insB L e = true) : Ins L L (fun y a => y ∈ L ∧ a = .var y) e e :=
  ins_refl_aux _ e le_rfl h

/-! ## One substitution -/

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L₀ L L' : List Id} {V V' : Id → Exp → Prop}

theorem subst_nul_inv {s : Subst} (hs : s.typ = []) (h : SubstR Fresh (.typ s (.var y []) t')) : t' = .var y [] := by
  cases h with
  | typ_VAR_subst h _ => rw [hs] at h; cases h
  | typ_VAR _ hl _ => obtain rfl := List.eq_nil_of_length_eq_zero hl.symm; rfl

theorem append_typ (s s' : Subst) : (s ++ s').typ = s.typ ++ s'.typ := rfl
theorem append_exp (s s' : Subst) : (s ++ s').exp = s.exp ++ s'.exp := rfl

theorem ins_step (h : Ins L₀ L V e e') : ∀ {s e''}, SubstR Fresh (.exp s e' e'') → SubOk L L' s →
    (∀ y a a', V y a → SubstR Fresh (.exp s a a') → V' y a') → Ins L₀ L' V' e e'' := by
  induction h with
  | var h => intro s e'' h' _ hV; exact .var (hV _ _ _ h h')
  | num => intro s e'' h' _ _; cases h'; exact .num
  | tup hl _ ih =>
    intro s e'' h' hs hV
    cases h' with
    | exp_TUP hl' h' => exact .tup (hl.trans hl') fun i a b => ih i a (by omega) (h' i (by omega) b) hs hV
  | list hl _ ih =>
    intro s e'' h' hs hV
    cases h' with
    | exp_LIST hl' h' => exact .list (hl.trans hl') fun i a b => ih i a (by omega) (h' i (by omega) b) hs hV
  | inj _ ih =>
    intro s e'' h' hs hV
    cases h' with
    | @exp_INJ _ _ _ _ _ _ _ qp' h₁ h₂ ho _ =>
      rw [Option.isSome_none, eq_comm, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ho
      rw [ho, subst_nul_inv hs.typ h₁]
      exact .inj (ih h₂ hs hV)
  | sub h =>
    intro s e'' h' hs hV
    cases h' with
    | exp_SUB h₁ h₂ h₃ => rw [subst_nul_inv hs.typ h₂, subst_nul_inv hs.typ h₃]; exact .sub (hV _ _ _ h h₁)
  | @iter z z' b b' it it' y a t t' hb hz hz' hi hv =>
    intro s e'' h' hs hV
    cases h' with
    | exp_ITER h₁ h₂ hd hc h₃ h₄ hl h₅ =>
      obtain ⟨z₁, rfl, rfl⟩ := refreshPulls_one h₂
      obtain ⟨ep, rfl, h₆⟩ := one_all2 hl h₅
      obtain ⟨ht, h₁⟩ := refreshIter_inv h₁
      cases h₆ with
      | exppull _ h₇ =>
        have hz₁ : z₁ ∉ L' := by
          intro h
          obtain ⟨u, hu⟩ := hs.rng _ h
          exact hc z₁ (iterVars_mem _) u hu
        have hnz : ∀ e, (z', e) ∉ s.exp := fun e h => hz' (hs.dom _ _ h)
        have hsv : ∀ s' : Subst, (∀ e, (z', e) ∉ s'.exp) → ∀ r,
            SubstR Fresh (.exp (s ++ s' ++ { exp := [(z', .var z₁)] }) (.var z') r) → r = .var z₁ := by
          intro s' hs' r h
          cases h with
          | exp_VAR_subst h _ =>
            simp only [append_exp, List.mem_append, List.mem_singleton, Prod.mk.injEq, true_and] at h
            rcases h with (h | h) | h
            · exact absurd h (hnz _)
            · exact absurd h (hs' _)
            · exact h
          | exp_VAR h => exact absurd (by simp [append_exp]) (h (.var z₁))
        have body : ∀ s' : Subst, s'.typ = [] → (∀ e, (z', e) ∉ s'.exp) → ∀ r,
            SubstR Fresh (.exp (s ++ s' ++ { exp := [(z', .var z₁)] }) b' r) → Bd z z₁ b r := by
          intro s' ht hs' r h
          cases hb with
          | var => rw [hsv s' hs' _ h]; exact .var
          | sub =>
            cases h with
            | exp_SUB h₁ h₂ h₃ =>
              have hty : (s ++ s' ++ ({ exp := [(z', .var z₁)] } : Subst)).typ = [] := by
                simp [append_typ, hs.typ, ht]
              rw [hsv s' hs' _ h₁, subst_nul_inv hty h₂, subst_nul_inv hty h₃]; exact .sub
        cases hi with
        | star =>
          rcases h₁ with ⟨rfl, rfl, -⟩ | ⟨_, _, _, h, -⟩
          · cases h₄; exact .iter (body _ rfl (by simp) _ h₃) hz hz₁ .star (hV _ _ _ hv h₇)
          · cases h
        | quest =>
          rcases h₁ with ⟨rfl, rfl, -⟩ | ⟨_, _, _, h, -⟩
          · cases h₄; exact .iter (body _ rfl (by simp) _ h₃) hz hz₁ .quest (hV _ _ _ hv h₇)
          · cases h
        | sup hn hi hi' =>
          rcases h₁ with ⟨rfl, rfl, h⟩ | ⟨_, i₁, _, h, rfl, rfl⟩
          · exact absurd rfl (h _ _)
          · cases h
            cases h₄ with
            | iter_SUP h₄ =>
              refine .iter (body _ rfl (by simpa using fun h => hi' h.symm) _ h₃) hz hz₁ (.sup (hV _ _ _ hn h₄) hi ?_) (hV _ _ _ hv h₇)
              simp only [iterVars, List.map_cons, List.map_nil, ExpPull.x, List.nodup_cons, List.mem_singleton] at hd
              exact hd.1
  | cat _ _ ih₁ ih₂ =>
    intro s e'' h' hs hV
    cases h' with | exp_CAT h₁ h₂ => exact .cat (ih₁ h₁ hs hV) (ih₂ h₂ hs hV)
  | proj _ ih =>
    intro s e'' h' hs hV
    cases h' with | exp_ACC h₁ h₂ => cases h₂ with | path_PROJ h₂ => cases h₂; exact .proj (ih h₁ hs hV)
  | dot _ ih =>
    intro s e'' h' hs hV
    cases h' with | exp_ACC h₁ h₂ => cases h₂ with | path_DOT h₂ => cases h₂; exact .dot (ih h₁ hs hV)
  | idx _ _ ih₁ ih₂ =>
    intro s e'' h' hs hV
    cases h' with
    | exp_ACC h₁ h₂ => cases h₂ with | path_IDX h₂ h₃ => cases h₂; exact .idx (ih₁ h₁ hs hV) (ih₂ h₃ hs hV)
  | sel _ ih => intro s e'' h' hs hV; cases h' with | exp_SEL h => exact .sel (ih h hs hV)
  | len _ ih => intro s e'' h' hs hV; cases h' with | exp_LEN h => exact .len (ih h hs hV)
  | cmp _ _ ih₁ ih₂ =>
    intro s e'' h' hs hV
    cases h' with | exp_CMP h₁ h₂ => exact .cmp (ih₁ h₁ hs hV) (ih₂ h₂ hs hV)
  | bin _ _ ih₁ ih₂ =>
    intro s e'' h' hs hV
    cases h' with | exp_BIN h₁ h₂ => exact .bin (ih₁ h₁ hs hV) (ih₂ h₂ hs hV)

/-! ## What an instance denotes -/

theorem bd_body (hb : Bd z z' b b') : bodyB z b = true ∧ bodyB z' b' = true ∧
    ∀ c w, BodyR Fresh Bi S z' b' c w → BodyR Fresh Bi S z b c w := by
  cases hb with
  | var => exact ⟨by simp [bodyB], by simp [bodyB], fun c w h => by cases h; exact .var⟩
  | sub => exact ⟨by simp [bodyB], by simp [bodyB], fun c w h => by cases h with | sub h => exact .sub h⟩

theorem ins_den {ρ ρ' : Id → Exp → Prop} (h : Ins L₀ L V e e') (hc : ∀ y a, V y a → core a = true)
    (hV : ∀ y a w, V y a → Den Fresh Bi S L ρ' a w → ρ y w) :
    ∀ w, Den Fresh Bi S L ρ' e' w → Den Fresh Bi S L₀ ρ e w := by
  induction h with
  | var h => intro w hD; exact .var (hV _ _ _ h hD)
  | num => intro w hD; cases hD with
    | other h => simp [known] at h
    | num => exact .num
  | tup hl _ ih =>
    intro w hD
    cases hD with
    | other h => simp [known] at h
    | tup hl' hD => exact .tup (hl.trans hl') fun i a b => ih i a (by omega) _ (hD i (by omega) b)
  | list hl _ ih =>
    intro w hD
    cases hD with
    | other h => simp [known] at h
    | list hl' hD => exact .list (hl.trans hl') fun i a b => ih i a (by omega) _ (hD i (by omega) b)
  | inj _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | inj hD => exact .inj (ih _ hD)
  | sub h => intro w hD; cases hD with
    | other hk => simp [known, hc _ _ h] at hk
    | sub hD hco => exact .sub (.var (hV _ _ _ h hD)) hco
  | iter hb hz hz' hi hv =>
    intro w hD
    obtain ⟨h1, h2, h3⟩ := bd_body (Fresh := Fresh) (Bi := Bi) (S := S) hb
    refine den_iter_sub (L' := L) (ρ' := ρ') ?_ hz' h2 (hc _ _ hv) h3 (fun w hD => .var (hV _ _ _ hv hD)) ?_ hD
    · cases hi <;> simp_all [known, supNe, core]
    · cases hi with
      | star => exact .inl ⟨rfl, by simp⟩
      | quest => exact .inl ⟨rfl, by simp⟩
      | sup hn _ hz' => exact .inr ⟨_, _, _, _, rfl, rfl, hz', fun w hD => .var (hV _ _ _ hn hD)⟩
  | cat _ _ ih₁ ih₂ => intro w hD; cases hD with
    | other h => simp [known] at h
    | cat h1 h2 h3 => exact .cat (ih₁ _ h1) (ih₂ _ h2) h3
  | proj _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | proj h => cases h with
      | other h => simp [known] at h
      | root h => exact .proj (.root (ih _ h))
  | dot _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | dot h hn ha => cases h with
      | other h => simp [known] at h
      | root h => exact .dot (.root (ih _ h)) hn ha
  | idx _ _ ih₁ ih₂ => intro w hD; cases hD with
    | other h => simp [known] at h
    | idx h h' hn => cases h with
      | other h => simp [known] at h
      | root h => exact .idx (.root (ih₁ _ h)) (ih₂ _ h') hn
  | sel _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | sel h hn => exact .sel (ih _ h) hn
  | len _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | len h => exact .len (ih _ h)
  | cmp _ _ ih₁ ih₂ => intro w hD; cases hD with
    | other h => simp [known] at h
    | eq h1 h2 h3 => exact .eq (ih₁ _ h1) (ih₂ _ h2) h3
    | ne h1 h2 h3 => exact .ne (ih₁ _ h1) (ih₂ _ h2) h3
    | cmpNum h1 h2 h3 => exact .cmpNum (ih₁ _ h1) (ih₂ _ h2) h3
  | bin _ _ ih₁ ih₂ => intro w hD; cases hD with
    | other h => simp [known] at h
    | binNum h1 h2 h3 => exact .binNum (ih₁ _ h1) (ih₂ _ h2) h3
    | binBool h1 h2 => exact .binBool (ih₁ _ h1) (ih₂ _ h2)

end

end RuleTr
