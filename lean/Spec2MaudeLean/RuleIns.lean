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

/-- The path `p` with the indices `is` (in the order of `idxs`). -/
def reIdx : Path → List Exp → Path
  | .root, _ => .root
  | .idx p _, i :: is => .idx (reIdx p is) i
  | .slice p _ _, a :: b :: is => .slice (reIdx p is) a b
  | .dot p a, is => .dot (reIdx p is) a
  | .the p, is => .the (reIdx p is)
  | .proj p m, is => .proj (reIdx p is) m
  | p, _ => p

theorem reIdx_self : ∀ p, reIdx p (idxs p) = p
  | .root => rfl
  | .idx p _ | .slice p _ _ | .dot p _ | .the p | .proj p _ => by simp [reIdx, idxs, reIdx_self p]

theorem okPath_reIdx : ∀ {p : Path} {is : List Exp}, is.length = (idxs p).length → okPath (reIdx p is) = okPath p
  | .root, _, _ => rfl
  | .idx p _, i :: is, h => by simpa [reIdx, okPath] using okPath_reIdx (p := p) (by simpa [idxs] using h)
  | .slice p _ _, _ :: _ :: is, h => by simpa [reIdx, okPath] using okPath_reIdx (p := p) (by simpa [idxs] using h)
  | .dot p _, is, h => by simpa [reIdx, okPath] using okPath_reIdx (p := p) (by simpa [idxs] using h)
  | .the p, _, _ | .proj p _, _, _ => rfl
  | .idx .., [], h | .slice .., [], h | .slice .., [_], h => by simp [idxs] at h

/-- Substitution into a path. -/
theorem path_sub {Fresh : Id → Prop} {s : Subst} : ∀ {p : Path} {is : List Exp} {p' : Path}, is.length = (idxs p).length →
    SubstR Fresh (.path s (reIdx p is) p') → ∃ js : List Exp, p' = reIdx p js ∧ js.length = is.length ∧
      ∀ i (a : i < is.length) (b : i < js.length), SubstR Fresh (.exp s is[i] js[i])
  | .root, is, _, hl, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero (by simpa [idxs] using hl)
    cases h; exact ⟨[], rfl, rfl, by simp⟩
  | .idx p _, i :: is, _, hl, h => by
    cases h with
    | path_IDX h h' =>
      obtain ⟨js, rfl, h1, h2⟩ := path_sub (p := p) (by simpa [idxs] using hl) h
      refine ⟨_ :: js, rfl, by simp [h1], fun j a b => ?_⟩
      cases j with
      | zero => exact h'
      | succ j => exact h2 j (by simpa using a) (by simpa using b)
  | .slice p _ _, a :: b :: is, _, hl, h => by
    cases h with
    | path_SLICE h h' h'' =>
      obtain ⟨js, rfl, h1, h2⟩ := path_sub (p := p) (by simpa [idxs] using hl) h
      refine ⟨_ :: _ :: js, rfl, by simp [h1], fun j a b => ?_⟩
      match j with
      | 0 => exact h'
      | 1 => exact h''
      | j + 2 => exact h2 j (by simpa using a) (by simpa using b)
  | .dot p _, is, _, hl, h => by
    cases h with
    | path_DOT h => obtain ⟨js, rfl, h1, h2⟩ := path_sub (p := p) (by simpa [idxs] using hl) h; exact ⟨js, rfl, h1, h2⟩
  | .the p, is, _, hl, h => by
    cases h with
    | path_THE h => obtain ⟨js, rfl, h1, h2⟩ := path_sub (p := p) (by simpa [idxs] using hl) h; exact ⟨js, rfl, h1, h2⟩
  | .proj p _, is, _, hl, h => by
    cases h with
    | path_PROJ h => obtain ⟨js, rfl, h1, h2⟩ := path_sub (p := p) (by simpa [idxs] using hl) h; exact ⟨js, rfl, h1, h2⟩
  | .idx .., [], _, h, _ | .slice .., [], _, h, _ | .slice .., [_], _, h, _ => by simp [idxs] at h

/-- Reading and updating at a path with other indices. -/
theorem path_den {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L L' : List Id} {ρ ρ' : Id → Exp → Prop} {e e' : Exp}
    (he : ∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L ρ e w) : ∀ {p : Path} {is : List Exp}, is.length = (idxs p).length →
    (∀ i (a : i < (idxs p).length) (b : i < is.length), ∀ w, Den Fresh Bi S L' ρ' is[i] w → Den Fresh Bi S L ρ (idxs p)[i] w) →
    (∀ w, Den Fresh Bi S L' ρ' (.acc e' (reIdx p is)) w → Den Fresh Bi S L ρ (.acc e p) w) ∧
      ∀ c w, UD Fresh Bi S L' ρ' e' (reIdx p is) c w → UD Fresh Bi S L ρ e p c w
  | .root, _, _, _ => by
    refine ⟨fun w h => ?_, fun c w h => ud_root.mpr (ud_root.mp h)⟩
    cases h with
    | other h => simp [known, reIdx] at h
    | root h => exact .root (he _ h)
  | .idx p _, i :: is, hl, h => by
    obtain ⟨h1, h2⟩ := path_den he (p := p) (is := is) (by simpa [idxs] using hl) fun j a b => h (j + 1) (by simpa [idxs] using a) (by simpa using b)
    have h0 := h 0 (by simp [idxs]) (by simp)
    refine ⟨fun w h => ?_, fun c w h => ?_⟩
    · cases h with
      | other h => simp [known, reIdx] at h
      | idx h hi hn => exact .idx (h1 _ h) (h0 _ hi) hn
    · obtain ⟨l, n, a, b, c, d⟩ := ud_idx.mp h
      exact ud_idx.mpr ⟨l, n, h1 _ a, h0 _ b, c, h2 _ _ d⟩
  | .slice p _ _, i :: j :: is, hl, h => by
    obtain ⟨h1, h2⟩ := path_den he (p := p) (is := is) (by simpa [idxs] using hl) fun j a b => h (j + 2) (by simpa [idxs] using a) (by simpa using b)
    have h0 := h 0 (by simp [idxs]) (by simp)
    have h0' := h 1 (by simp [idxs]) (by simp)
    refine ⟨fun w h => .other rfl, fun c w h => ?_⟩
    obtain ⟨l, n, m, c', rfl, a, b, b', c, d⟩ := ud_slice.mp h
    exact ud_slice.mpr ⟨l, n, m, c', rfl, h1 _ a, h0 _ b, h0' _ b', c, h2 _ _ d⟩
  | .dot p _, is, hl, h => by
    obtain ⟨h1, h2⟩ := path_den he (p := p) (is := is) (by simpa [idxs] using hl) h
    refine ⟨fun w h => ?_, fun c w h => ?_⟩
    · cases h with
      | other h => simp [known, reIdx] at h
      | dot h hn ha => exact .dot (h1 _ h) hn ha
    · obtain ⟨t, fs, k, f, a, b, c, d⟩ := ud_dot.mp h
      exact ud_dot.mpr ⟨t, fs, k, f, h1 _ a, b, c, h2 _ _ d⟩
  | .the p, is, hl, h => by
    obtain ⟨h1, h2⟩ := path_den he (p := p) (is := is) (by simpa [idxs] using hl) h
    refine ⟨fun w h => ?_, fun c w h => ?_⟩
    · cases h with
      | other h => simp [known, reIdx] at h
      | the h => exact .the (h1 _ h)
    · obtain ⟨_, _, _, _, _, _, h⟩ := h; simp [reIdx, Rb] at h
  | .proj p _, is, hl, h => by
    obtain ⟨h1, h2⟩ := path_den he (p := p) (is := is) (by simpa [idxs] using hl) h
    refine ⟨fun w h => ?_, fun c w h => ?_⟩
    · cases h with
      | other h => simp [known, reIdx] at h
      | proj h => exact .proj (h1 _ h)
    · obtain ⟨_, _, _, _, _, _, h⟩ := h; simp [reIdx, Rb] at h
  | .idx .., [], h, _ | .slice .., [], h, _ | .slice .., [_], h, _ => by simp [idxs] at h

/-- `L₀`: the quantified variables of the rule, `L`: the free names of the instance. -/
inductive Ins (L₀ L : List Id) (V : Id → Exp → Prop) : Exp → Exp → Prop
  | var (h : V y a) : Ins L₀ L V (.var y) a
  | num : Ins L₀ L V (.num n) (.num n)
  | bool : Ins L₀ L V (.bool b) (.bool b)
  | none : Ins L₀ L V (.opt none) (.opt none)
  | some (h : Ins L₀ L V e e') : Ins L₀ L V (.opt (some e)) (.opt (some e'))
  | cvt (h : Ins L₀ L V e e') : Ins L₀ L V (.cvt e nt₁ nt₂) (.cvt e' nt₁ nt₂)
  | un (h : Ins L₀ L V e e') : Ins L₀ L V (.un (.num op) e) (.un (.num op) e')
  | str {fs fs' : List ExpField} (hl : fs.length = fs'.length)
      (ha : ∀ i (h₁ : i < fs.length) (h₂ : i < fs'.length), fs[i].a = fs'[i].a ∧ fs[i].qp = none ∧ fs'[i].qp = none)
      (h : ∀ i (h₁ : i < fs.length) (h₂ : i < fs'.length), Ins L₀ L V fs[i].e fs'[i].e) : Ins L₀ L V (.str (.var y []) fs) (.str (.var y []) fs')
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
  | call {es es' : List Exp} (hl : es.length = es'.length) (h : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), Ins L₀ L V es[i] es'[i]) :
      Ins L₀ L V (.call x (es.map .exp)) (.call x (es'.map .exp))
  | len (h : Ins L₀ L V e e') : Ins L₀ L V (.len e) (.len e')
  | cmp (h₁ : Ins L₀ L V e₁ e₁') (h₂ : Ins L₀ L V e₂ e₂') : Ins L₀ L V (.cmp op e₁ e₂) (.cmp op e₁' e₂')
  | bin (h₁ : Ins L₀ L V e₁ e₁') (h₂ : Ins L₀ L V e₂ e₂') : Ins L₀ L V (.bin op e₁ e₂) (.bin op e₁' e₂')
  | upd (h₁ : Ins L₀ L V e₁ e₁') (h₂ : Ins L₀ L V e₂ e₂') (hl : is.length = (idxs p).length)
      (h : ∀ i (a : i < (idxs p).length) (b : i < is.length), Ins L₀ L V (idxs p)[i] is[i]) :
      Ins L₀ L V (.upd e₁ p e₂) (.upd e₁' (reIdx p is) e₂')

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
  | .bool _ => true
  | .opt none => true
  | .opt (some e) => insB L e
  | .cvt e _ _ => insB L e
  | .un (.num _) e => insB L e
  | .str (.var _ []) fs => insFs L fs
  | .tup es | .list es => insBs L es
  | .inj (.var _ []) _ e none => insB L e
  | .sub (.var y) (.var _ []) (.var _ []) => L.contains y
  | .iter b it [.mk z _ (.var y)] => (bdB z b && !L.contains z && itB L z it) && L.contains y
  | .cat a b | .cmp _ a b | .bin _ a b => insB L a && insB L b
  | .acc e (.proj .root _) => insB L e
  | .acc e (.dot .root _) => insB L e
  | .acc e (.idx .root i) => insB L e && insB L i
  | .sel e _ | .len e => insB L e
  | .upd a p b => insB L a && insP L p && insB L b
  | .call _ as => insAs L as
  | _ => false
def insAs (L : List Id) : List Arg → Bool
  | [] => true
  | .exp e :: as => insB L e && insAs L as
  | _ :: _ => false
def insP (L : List Id) : Path → Bool
  | .root => true
  | .idx p e => insP L p && insB L e
  | .slice p a b => insP L p && insB L a && insB L b
  | .dot p _ | .the p | .proj p _ => insP L p
def insBs (L : List Id) : List Exp → Bool
  | [] => true
  | e :: es => insB L e && insBs L es
def insFs (L : List Id) : List ExpField → Bool
  | [] => true
  | .mk _ e none :: fs => insB L e && insFs L fs
  | _ :: _ => false
end

theorem insFs_iff {L : List Id} : ∀ {fs : List ExpField}, insFs L fs = true → ∀ f ∈ fs, insB L f.e = true ∧ f.qp = none ∧ sizeOf f.e < sizeOf fs
  | [], _, _, h => by cases h
  | .mk a e none :: fs, h, f, hm => by
    simp only [insFs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨h.1, rfl, by simp [ExpField.e]; omega⟩
    · obtain ⟨a, b, c⟩ := insFs_iff h.2 _ hm; exact ⟨a, b, by simp; omega⟩
  | .mk _ _ (some _) :: _, h, _, _ => by simp [insFs] at h

theorem insBs_iff {L : List Id} : ∀ {es : List Exp}, insBs L es = true → ∀ e ∈ es, insB L e = true
  | [], _, _, h => by cases h
  | a :: es, h, e, hm => by
    simp only [insBs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact insBs_iff h.2 _ hm

theorem insAs_iff {L : List Id} : ∀ {as : List Arg}, insAs L as = true → ∃ es : List Exp, as = es.map .exp ∧ ∀ e ∈ es, insB L e = true ∧ sizeOf e < sizeOf as
  | [], _ => ⟨[], rfl, by simp⟩
  | .exp e :: as, h => by
    simp only [insAs, Bool.and_eq_true] at h
    obtain ⟨es, rfl, h2⟩ := insAs_iff h.2
    refine ⟨e :: es, rfl, fun e' hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨h.1, by simp; omega⟩
    · obtain ⟨a, b⟩ := h2 e' hm; exact ⟨a, by simp at b ⊢; omega⟩
  | .typ _ :: _, h | .fun_ _ :: _, h | .gram _ :: _, h => by simp [insAs] at h

theorem insP_iff {L : List Id} : ∀ {p : Path}, insP L p = true → ∀ e ∈ idxs p, insB L e = true ∧ sizeOf e < sizeOf p
  | .root, _ => by simp [idxs]
  | .idx p i, h => by
    simp only [insP, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h.2, by simp <;> omega⟩
    · have := insP_iff h.1 e he; exact ⟨this.1, by simp <;> omega⟩
  | .slice p a b, h => by
    simp only [insP, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h.1.2, by simp <;> omega⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨h.2, by simp <;> omega⟩
      · have := insP_iff h.1.1 e he; exact ⟨this.1, by simp <;> omega⟩
  | .dot p _, h | .the p, h | .proj p _, h => by
    intro e he; have := insP_iff (p := p) h e he; exact ⟨this.1, by simp <;> omega⟩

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
      Exp.sel.sizeOf_spec, Exp.len.sizeOf_spec, Path.idx.sizeOf_spec, Exp.upd.sizeOf_spec] at hn)
    · exact .var ⟨by simpa using h, rfl⟩
    · exact .num
    · exact .bool
    · exact .none
    · exact .some (ih _ (by simp at hn; omega) h)
    · exact .cvt (ih _ (by simp at hn; omega) h)
    · exact .un (ih _ (by simp at hn; omega) h)
    · refine .str rfl (fun i a _ => ?_) fun i a _ => ?_
      all_goals obtain ⟨h1, h2, h3⟩ := insFs_iff h _ (List.getElem_mem a)
      · exact ⟨rfl, h2, h2⟩
      · exact ih _ (by simp at hn; omega) h1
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
    · rename_i a p b
      have := Ins.upd (p := p) (is := idxs p) (ih a (by omega) h.1.1) (ih b (by omega) h.2) rfl fun i a b => by
        obtain ⟨h1, h2⟩ := insP_iff h.1.2 _ (List.getElem_mem a); exact ih _ (by omega) h1
      rwa [reIdx_self] at this
    · obtain ⟨es, rfl, h2⟩ := insAs_iff h
      simp at hn
      exact .call rfl fun i a _ => ih _ (by have := (h2 _ (List.getElem_mem a)).2; omega) (h2 _ (List.getElem_mem a)).1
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

theorem expfield_inv {s : Subst} {f g : ExpField} (h : SubstR Fresh (.expfield s f g)) :
    f.a = g.a ∧ (f.qp = none → g.qp = none) ∧ SubstR Fresh (.exp s f.e g.e) := by
  cases h with
  | expfield h₁ ho _ => exact ⟨rfl, fun h => by
    simp only [ExpField.qp] at h ⊢; subst h; exact Option.not_isSome_iff_eq_none.mp (by rw [← ho]; simp), h₁⟩

theorem ins_step (h : Ins L₀ L V e e') : ∀ {s e''}, SubstR Fresh (.exp s e' e'') → SubOk L L' s →
    (∀ y a a', V y a → SubstR Fresh (.exp s a a') → V' y a') → Ins L₀ L' V' e e'' := by
  induction h with
  | var h => intro s e'' h' _ hV; exact .var (hV _ _ _ h h')
  | num => intro s e'' h' _ _; cases h'; exact .num
  | bool => intro s e'' h' _ _; cases h'; exact .bool
  | none =>
    intro s e'' h' _ _
    cases h' with
    | exp_OPT ho h => clear h; rename_i eo' ; cases eo' with | none => exact .none | some => simp at ho
  | some _ ih =>
    intro s e'' h' hs hV
    cases h' with
    | exp_OPT ho h => rename_i eo'; cases eo' with | none => simp at ho | some => exact .some (ih (h _ _ rfl rfl) hs hV)
  | cvt _ ih => intro s e'' h' hs hV; cases h' with | exp_CVT h => exact .cvt (ih h hs hV)
  | un _ ih => intro s e'' h' hs hV; cases h' with | exp_UN h => exact .un (ih h hs hV)
  | @call _ es es' hl _ ih =>
    intro s e'' h' hs hV
    cases h' with
    | exp_CALL h₁ hl' h₂ =>
      rcases h₁ with ⟨h, -⟩ | ⟨-, rfl⟩
      · rw [hs.fn] at h; cases h
      · rename_i as'
        obtain ⟨es'', rfl, h3⟩ : ∃ es'' : List Exp, as' = es''.map .exp ∧ ∀ i (h₁ : i < es'.length) (h₂ : i < es''.length), SubstR Fresh (.exp s es'[i] es''[i]) := by
          have hx : ∀ i (h : i < as'.length), ∃ e, as'[i] = .exp e ∧ SubstR Fresh (.exp s (es'[i]'(by simp only [List.length_map] at hl'; omega)) e) := by
            intro i h
            have h4 := h₂ i (by rw [hl']; exact h) h
            rw [List.getElem_map] at h4
            generalize as'[i] = a at *
            cases h4 with | arg_EXP h => exact ⟨_, rfl, h⟩
          choose f hf1 hf2 using hx
          refine ⟨List.ofFn fun i : Fin as'.length => f i.1 i.2, List.ext_getElem (by simp) fun i a b => by simp [hf1 i a], fun i a b => ?_⟩
          simp at b; simpa using hf2 i b
        simp only [List.length_map] at hl'
        exact .call (hl.trans hl') fun i a b => ih i a (by omega) (h3 i (by omega) b) hs hV
  | str hl ha _ ih =>
    intro s e'' h' hs hV
    cases h' with
    | @exp_STR _ _ _ _ fs' h₁ hl' h' =>
      rw [subst_nul_inv hs.typ h₁]
      refine .str (hl.trans hl') (fun i a b => ?_) fun i a b => ?_
      · obtain ⟨h1, h2, -⟩ := expfield_inv (h' i (by omega) b)
        obtain ⟨h3, h4, h5⟩ := ha i a (by omega)
        exact ⟨h3.trans h1, h4, h2 h5⟩
      · exact ih i a (by omega) (expfield_inv (h' i (by omega) b)).2.2 hs hV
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
  | upd _ _ hl _ ih₁ ih₂ ih =>
    intro s e'' h' hs hV
    cases h' with
    | exp_UPD h₁ h₂ h₃ =>
      obtain ⟨js, rfl, h4, h5⟩ := path_sub hl h₂
      exact .upd (ih₁ h₁ hs hV) (ih₂ h₃ hs hV) (h4.trans hl) fun i a b => ih i a (by omega) (h5 i (by omega) b) hs hV

theorem nocP_idxs : ∀ {p : Path}, nocP p = true → ∀ e ∈ idxs p, noc e = true
  | .root, _ => by simp [idxs]
  | .idx p i, h => by
    simp only [nocP, Bool.and_eq_true] at h
    intro e he; rcases List.mem_cons.mp he with rfl | he
    exacts [h.2, nocP_idxs h.1 e he]
  | .slice p a b, h => by
    simp only [nocP, Bool.and_eq_true] at h
    intro e he; rcases List.mem_cons.mp he with rfl | he
    · exact h.1.2
    · rcases List.mem_cons.mp he with rfl | he
      exacts [h.2, nocP_idxs h.1.1 e he]
  | .dot p _, h | .the p, h | .proj p _, h => fun e he => nocP_idxs (p := p) h e he

theorem reIdx_noc : ∀ {p : Path} {is : List Exp}, is.length = (idxs p).length → (∀ e ∈ is, noc e = true) → nocP (reIdx p is) = true
  | .root, _, _, _ => rfl
  | .idx p _, i :: is, hl, h => by
    simp only [reIdx, nocP, Bool.and_eq_true]
    exact ⟨reIdx_noc (p := p) (by simpa [idxs] using hl) fun e he => h e (.tail _ he), h i (.head _)⟩
  | .slice p _ _, i :: j :: is, hl, h => by
    simp only [reIdx, nocP, Bool.and_eq_true]
    exact ⟨⟨reIdx_noc (p := p) (by simpa [idxs] using hl) fun e he => h e (.tail _ (.tail _ he)), h i (.head _)⟩, h j (.tail _ (.head _))⟩
  | .dot p _, is, hl, h | .the p, is, hl, h | .proj p _, is, hl, h => reIdx_noc (p := p) hl h
  | .idx .., [], h, _ | .slice .., [], h, _ | .slice .., [_], h, _ => by simp [idxs] at h

/-- Instances contain no calls. -/
theorem ins_noc (h : Ins L₀ L V e e') (hV : ∀ y a, V y a → noc a = true) (he : noc e = true) : noc e' = true := by
  induction h with
  | call => simp [noc] at he
  | var h => exact hV _ _ h
  | num | bool | none => rfl
  | some _ ih | cvt _ ih | un _ ih | inj _ ih | sel _ ih | len _ ih => simp only [noc] at he ⊢; exact ih he
  | sub h => simp only [noc]; exact hV _ _ h
  | tup hl _ ih | list hl _ ih =>
    simp only [noc, nocL_iff] at he ⊢; intro e hm; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm; exact ih i (by omega) hi (he _ (List.getElem_mem _))
  | str hl _ _ ih =>
    simp only [noc, nocF_iff] at he ⊢; intro e hm; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm; exact ih i (by omega) hi (he _ (List.getElem_mem _))
  | iter hb _ _ hi hv =>
    simp only [noc, nocE, Bool.and_eq_true, Bool.and_true]
    refine ⟨⟨by cases hb <;> rfl, ?_⟩, hV _ _ hv⟩
    cases hi with
    | sup hn => simp only [nocI]; exact hV _ _ hn
    | _ => rfl
  | cat _ _ ih₁ ih₂ | cmp _ _ ih₁ ih₂ | bin _ _ ih₁ ih₂ => simp only [noc, Bool.and_eq_true] at he ⊢; exact ⟨ih₁ he.1, ih₂ he.2⟩
  | proj _ ih | dot _ ih => simp only [noc, nocP, Bool.and_true] at he ⊢; exact ih he
  | idx _ _ ih₁ ih₂ => simp only [noc, nocP, Bool.and_eq_true, Bool.true_and] at he ⊢; exact ⟨ih₁ he.1, ih₂ he.2⟩
  | upd _ _ hl _ ih₁ ih₂ ih =>
    simp only [noc, Bool.and_eq_true] at he ⊢
    exact ⟨⟨ih₁ he.1.1, reIdx_noc hl fun e hm => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm; exact ih i (by omega) hi (nocP_idxs he.1.2 _ (List.getElem_mem _))⟩, ih₂ he.2⟩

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
  | bool => intro w hD; cases hD with
    | other h => simp [known] at h
    | bool => exact .bool
  | none => intro w hD; cases hD with
    | other h => simp [known] at h
    | none => exact .none
  | call hl _ ih =>
    intro w hD
    refine call_back (by simp [hl]) (fun i a b e g => ?_) hD
    simp only [List.length_map] at a b
    simp only [List.getElem_map, Arg.exp.injEq] at g; subst g
    exact ⟨_, by simp, ih i a b⟩
  | some _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | some hD => exact .some (ih _ hD)
  | cvt _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | cvt hD h => exact .cvt (ih _ hD) h
  | un _ ih => intro w hD; cases hD with
    | other h => simp [known] at h
    | un hD h => exact .un (ih _ hD) h
  | @str _ fs fs' hl ha _ ih =>
    intro w hD
    cases hD with
    | other h => simp [known] at h
    | @str _ _ ws _ _ hl' hD =>
      have : List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none) fs' ws = List.zipWith (fun f w => .mk f.a w none) fs ws :=
        List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simp at h₁ h₂; simp [(ha i (by omega) (by omega)).1]
      rw [this]
      exact .str (hl.trans hl') fun i a b => ih i a (by omega) _ (hD i (by omega) b)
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
    refine den_iter_sub (L' := L) (ρ' := ρ') ?_ h2 (hc _ _ hv) h3 (fun w hD => .var (hV _ _ _ hv hD)) ?_ hD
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
  | upd _ _ hl _ ih₁ ih₂ ih =>
    intro w hD
    refine den_known fun hk => ?_
    simp only [known] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff (by rw [okPath_reIdx hl]; exact hk)).mp hD
    exact (den_upd_iff hk).mpr ⟨c, ih₂ _ h1, (path_den ih₁ hl fun i a b => ih i a b).2 _ _ h2⟩

end

end RuleTr
