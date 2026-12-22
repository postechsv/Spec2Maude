import Spec2MaudeLean.RelEv

/-!
# What an IL expression denotes (step 13 of `PLAN.md`)

`Den ρ e w`: with the variables read by `ρ`, the expression `e` can only evaluate to a value of
shape `w` (`strip`: without annotations). It is a big-step reading of the formal reduction for
the expressions that occur in rules: data, `++`, comparisons, arithmetic, `|e|`, projections,
coercions `e : t₁ <: t₂` of data and iterations `x*`, `(x : t₁ <: t₂)*`. It says nothing
(`other`) about the rest (calls, updates, ...).

* `den_step`, `den_subst`: a reduction step and a substitution do not add results, so the
  shape of the final value is a denotation of the pattern in the source rule.
* `Co t₁ t₂ c w`: the coercion from `t₁` to `t₂` takes the shape `c` to `w`.
-/

namespace RelEv

open Formal DefIL

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable (Fresh : Id → Prop) (Bi : Builtins) (S : Store)

/-- Coercions, on shapes. The types may be reduced (`st₁`, `st₂`) and renamed (`ren₁`, `ren₂`). -/
inductive Co : Typ → Typ → Exp → Exp → Prop
  | refl : Co t t c c
  | st₁ (h : Holds Fresh Bi (.stepTyp S t₁ (some t₁'))) (h' : Co t₁' t₂ c w) : Co t₁ t₂ c w
  | st₂ (h : Holds Fresh Bi (.stepTyp S t₂ (some t₂'))) (h' : Co t₁ t₂' c w) : Co t₁ t₂ c w
  | ren₁ (hs : s.typ = []) (h : SubstR Fresh (.typ s t₁ t₁')) (h' : Co t₁' t₂ c w) : Co t₁ t₂ c w
  | ren₂ (hs : s.typ = []) (h : SubstR Fresh (.typ s t₂ t₂')) (h' : Co t₁ t₂' c w) : Co t₁ t₂ c w
  | none : Co (.iter t₁ .quest) (.iter t₂ .quest) (.opt none) (.opt none)
  | some (h : Co t₁ t₂ c w) : Co (.iter t₁ .quest) (.iter t₂ .quest) (.opt (some c)) (.opt (some w))
  | list (hl : cs.length = ws.length) (h : ∀ i (h₁ : i < cs.length) (h₂ : i < ws.length), Co t₁ t₂ cs[i] ws[i]) :
      Co (.iter t₁ .star) (.iter t₂ .star) (.list cs) (.list ws)
  | tup (hl₁ : cs.length = tbs₁.length) (hl₂ : cs.length = tbs₂.length) (hl : cs.length = ws.length)
      (h : ∀ i (h₁ : i < cs.length) (h₂ : i < ws.length) (h₃ : i < tbs₁.length) (h₄ : i < tbs₂.length),
        Co tbs₁[i].t tbs₂[i].t cs[i] ws[i]) :
      Co (.tup tbs₁) (.tup tbs₂) (.tup cs) (.tup ws)
  | inj (h₁ : .mk m (.mk t₁' qp₁) ∈ tcs₁) (h₂ : .mk m (.mk t₂' qp₂) ∈ tcs₂) (h : Co t₁' t₂' c w) :
      Co (.match_ x₁ [] [.mk [] [] (.variant tcs₁)]) (.match_ x₂ [] [.mk [] [] (.variant tcs₂)])
        (.inj dT m c none) (.inj dT m w none)
  | str {tfs₁ tfs₂ sel : List TypField} (hl₁ : cs.length = tfs₂.length) (hl₂ : cs.length = sel.length)
      (hl : cs.length = ws.length)
      (hm : ∀ i (h₁ : i < tfs₂.length) (h₂ : i < sel.length), sel[i] ∈ tfs₁ ∧ sel[i].a = tfs₂[i].a)
      (h : ∀ i (h₁ : i < cs.length) (h₂ : i < ws.length) (h₃ : i < sel.length) (h₄ : i < tfs₂.length),
        i < ats.length → Co sel[i].tp.t tfs₂[i].tp.t cs[i] ws[i]) :
      Co (.match_ x₁ [] [.mk [] [] (.struct tfs₁)]) (.match_ x₂ [] [.mk [] [] (.struct tfs₂)])
        (.str dT (List.zipWith (fun a c => .mk a c none) ats cs))
        (.str dT (List.zipWith (fun tf w => .mk tf.a w none) tfs₂ ws))

/-- The body of an iteration over `x`, for one value. -/
inductive BodyR (x : Id) : Exp → Exp → Exp → Prop
  | var : BodyR x (.var x) c c
  | sub (h : Co Fresh Bi S t₁ t₂ c w) : BodyR x (.sub (.var x) t₁ t₂) c w

end

/-- Data or a variable. -/
def core : Exp → Bool
  | .var _ => true
  | e => isData e

def bodyB (x : Id) : Exp → Bool
  | .var y => y == x
  | .sub (.var y) _ _ => y == x
  | _ => false

def supNe (x : Id) : Iter → Bool
  | .sup y _ => y != x
  | _ => true

/-- Paths of fields, indices and slices. -/
def okPath : Path → Bool
  | .root => true
  | .idx p _ | .slice p _ _ | .dot p _ => okPath p
  | .the _ | .proj .. => false

/-- The prefixes of a path that are read when it is updated, from the longest. -/
def prefs : Path → List Path
  | .root => []
  | .idx p _ | .slice p _ _ | .dot p _ | .the p | .proj p _ => p :: prefs p

/-- The indices of a path, from the last. -/
def idxs : Path → List Exp
  | .root => []
  | .idx p i => i :: idxs p
  | .slice p a b => a :: b :: idxs p
  | .dot p _ | .the p | .proj p _ => idxs p

/-- `w`: the value after replacing the part at `p` by `c`. `ws`: the values at `prefs p`, `ns`: the
values of `idxs p`. -/
def Rb : Path → List Exp → List ℕ → Exp → Exp → Prop
  | .root, _, _, c, w => w = c
  | .idx p _, .list l :: ws, n :: ns, c, w => n < l.length ∧ Rb p ws ns (.list (l.set n c)) w
  | .slice p _ _, .list l :: ws, n :: m :: ns, .list c, w => n + m ≤ l.length ∧ Rb p ws ns (.list (l.take n ++ c ++ l.drop (n + m))) w
  | .dot p a, .str _ fs :: ws, ns, c, w => ∃ k f, fs[k]? = some f ∧ f.a = a ∧ Rb p ws ns (.str dT (fs.set k (.mk a c none))) w
  | _, _, _, _, _ => False

/-- The expressions that `Den` describes (by their outermost constructor). `L` are the names of
the quantified variables; an iteration binds another name. -/
def known (L : List Id) : Exp → Bool
  | .num _ | .bool _ | .text _ | .var _ | .tup _ | .list _ | .opt _ | .inj .. | .str .. | .cat .. | .cmp .. |
    .len _ | .sel .. | .bin .. => true
  | .acc _ (.slice ..) => false
  | .acc .. => true
  | .upd _ p _ | .ext _ p _ => okPath p
  | .sub e _ _ => core e
  | .iter b it [.mk x _ e] => !L.contains x && bodyB x b && supNe x it && core e
  | _ => false

def CatW : Exp → Exp → Exp → Prop
  | .list a, .list b, w => w = .list (a ++ b)
  | .opt a, .opt b, w => (b = none ∧ w = .opt a) ∨ (a = none ∧ w = .opt b)
  | .str .., .str .., w => ∃ t fs, w = .str t fs
  | _, _, _ => False

section
variable (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L : List Id)

inductive Den (ρ : Id → Exp → Prop) : Exp → Exp → Prop
  | other (h : known L e = false) : Den ρ e w
  | num : Den ρ (.num n) (.num n)
  | bool : Den ρ (.bool b) (.bool b)
  | text : Den ρ (.text t) (.text t)
  | var (h : ρ x w) : Den ρ (.var x) w
  | tup (hl : es.length = ws.length) (h : ∀ i (h₁ : i < es.length) (h₂ : i < ws.length), Den ρ es[i] ws[i]) :
      Den ρ (.tup es) (.tup ws)
  | list (hl : es.length = ws.length) (h : ∀ i (h₁ : i < es.length) (h₂ : i < ws.length), Den ρ es[i] ws[i]) :
      Den ρ (.list es) (.list ws)
  | none : Den ρ (.opt none) (.opt none)
  | some (h : Den ρ e w) : Den ρ (.opt (some e)) (.opt (some w))
  | inj (h : Den ρ e w) : Den ρ (.inj t m e qp) (.inj dT m w none)
  | str {efs : List ExpField} (hl : efs.length = ws.length)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < ws.length), Den ρ efs[i].e ws[i]) :
      Den ρ (.str t efs) (.str dT (List.zipWith (fun f w => .mk f.a w none) efs ws))
  | cat (h₁ : Den ρ e₁ w₁) (h₂ : Den ρ e₂ w₂) (h : CatW w₁ w₂ w) : Den ρ (.cat e₁ e₂) w
  | eq (h₁ : Den ρ e₁ w₁) (h₂ : Den ρ e₂ w₂) (h : b = true ↔ w₁ = w₂) : Den ρ (.cmp (.poly .eq) e₁ e₂) (.bool b)
  | ne (h₁ : Den ρ e₁ w₁) (h₂ : Den ρ e₂ w₂) (h : b = true ↔ w₁ ≠ w₂) : Den ρ (.cmp (.poly .ne) e₁ e₂) (.bool b)
  | cmpNum (h₁ : Den ρ e₁ (.num n₁)) (h₂ : Den ρ e₂ (.num n₂)) (h : numcmp op n₁ n₂ = some b) :
      Den ρ (.cmp (.num op) e₁ e₂) (.bool b)
  | binNum (h₁ : Den ρ e₁ (.num n₁)) (h₂ : Den ρ e₂ (.num n₂)) (h : numbin op n₁ n₂ = some n) :
      Den ρ (.bin (.num op) e₁ e₂) (.num n)
  | binBool (h₁ : Den ρ e₁ (.bool b₁)) (h₂ : Den ρ e₂ (.bool b₂)) :
      Den ρ (.bin (.bool op) e₁ e₂) (.bool (boolbin op b₁ b₂))
  | len (h : Den ρ e (.list ws)) : Den ρ (.len e) (.num (.nat ws.length))
  | sel {n : ℕ} (h : Den ρ e (.tup ws)) (hn : ws[n]? = some w) : Den ρ (.sel e n) w
  | root (h : Den ρ e w) : Den ρ (.acc e .root) w
  | the (h : Den ρ (.acc e p) (.opt (some w))) : Den ρ (.acc e (.the p)) w
  | idx {n : ℕ} (h : Den ρ (.acc e p) (.list ws)) (hi : Den ρ i (.num (.nat n))) (hn : ws[n]? = some w) :
      Den ρ (.acc e (.idx p i)) w
  | dot {f : ExpField} {fs : List ExpField} {n : ℕ} (h : Den ρ (.acc e p) (.str dT fs)) (hn : fs[n]? = some f) (ha : f.a = a) :
      Den ρ (.acc e (.dot p a)) f.e
  | proj (h : Den ρ (.acc e p) (.inj dT m w none)) : Den ρ (.acc e (.proj p m)) w
  | sub (h : Den ρ e c) (hc : Co Fresh Bi S t₁ t₂ c w) : Den ρ (.sub e t₁ t₂) w
  | quest0 (h : Den ρ e (.opt none)) : Den ρ (.iter b .quest [.mk x t e]) (.opt none)
  | quest1 (h : Den ρ e (.opt (some c))) (hb : BodyR Fresh Bi S x b c w) :
      Den ρ (.iter b .quest [.mk x t e]) (.opt (some w))
  | star (hi : it = .star ∨ it = .plus) (h : Den ρ e (.list cs)) (hl : cs.length = ws.length)
      (hb : ∀ i (h₁ : i < cs.length) (h₂ : i < ws.length), BodyR Fresh Bi S x b cs[i] ws[i]) :
      Den ρ (.iter b it [.mk x t e]) (.list ws)
  | sup (hn : Den ρ n (.num (.nat cs.length))) (h : Den ρ e (.list cs)) (hl : cs.length = ws.length)
      (hb : ∀ i (h₁ : i < cs.length) (h₂ : i < ws.length), BodyR Fresh Bi S x b cs[i] ws[i]) :
      Den ρ (.iter b (.sup y n) [.mk x t e]) (.list ws)
  | upd (hp : okPath p = true) (h₂ : Den ρ e₂ c) (hl : ws.length = (prefs p).length) (hl' : ns.length = (idxs p).length)
      (h : ∀ i (h₁ : i < (prefs p).length) (h₂ : i < ws.length), Den ρ (.acc e₁ (prefs p)[i]) ws[i])
      (hi : ∀ i (h₁ : i < (idxs p).length) (h₂ : i < ns.length), Den ρ (idxs p)[i] (.num (.nat ns[i])))
      (hr : Rb p ws ns c w) : Den ρ (.upd e₁ p e₂) w
  | ext (hp : okPath p = true) (h : Den ρ (.upd e₁ p (.cat (.acc e₁ p) e₂)) w) : Den ρ (.ext e₁ p e₂) w

end

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {ρ : Id → Exp → Prop}

/-! ## Data denotes its shape -/

theorem stripF_zip : ∀ (fs : List ExpField), stripF fs = List.zipWith (fun f w => .mk f.a w none) fs (fs.map fun f => strip f.e)
  | [] => rfl
  | .mk a e qp :: fs => by simp [stripF, stripF_zip fs, ExpField.a, ExpField.e]

theorem den_data : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → isData e = true → Den Fresh Bi S L ρ e (strip e) := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e h hd
    cases e with
    | num => exact .num
    | bool => exact .bool
    | text => exact .text
    | tup es =>
      simp only [strip, stripL_eq]
      simp only [isData, isDataL_iff] at hd
      refine .tup (by simp) fun i h₁ h₂ => ?_
      have hm := List.getElem_mem h₁
      have := List.sizeOf_lt_of_mem hm
      simp at h
      rw [List.getElem_map]; exact ih _ (by omega) (hd _ hm)
    | list es =>
      simp only [strip, stripL_eq]
      simp only [isData, isDataL_iff] at hd
      refine .list (by simp) fun i h₁ h₂ => ?_
      have hm := List.getElem_mem h₁
      have := List.sizeOf_lt_of_mem hm
      simp at h
      rw [List.getElem_map]; exact ih _ (by omega) (hd _ hm)
    | inj t m e qp => simp at h; exact .inj (ih _ (by omega) (by simpa [isData] using hd))
    | opt o =>
      cases o with
      | none => exact .none
      | some e => simp at h; exact .some (ih _ (by omega) (by simpa [isData] using hd))
    | str t fs =>
      simp only [strip, stripF_zip]
      simp only [isData, isDataF_iff] at hd
      refine .str (by simp) fun i h₁ h₂ => ?_
      have hm := List.getElem_mem h₁
      have := List.sizeOf_lt_of_mem hm
      have h3 : sizeOf fs[i].e < sizeOf fs[i] := by
        generalize fs[i] = f; cases f; simp [ExpField.e]; omega
      simp at h
      rw [List.getElem_map]; exact ih _ (by omega) (hd _ hm)
    | _ => simp [isData] at hd

theorem Den.data (hd : isData e = true) : Den Fresh Bi S L ρ e (strip e) := den_data _ e le_rfl hd

theorem den_data_inv : ∀ (n : ℕ) (e w : Exp), sizeOf e ≤ n → isData e = true → Den Fresh Bi S L ρ e w → w = strip e := by
  intro n
  induction n with
  | zero => intro e w h; cases e <;> simp at h
  | succ n ih =>
    intro e w h hd hD
    cases hD with
    | other hk => cases e <;> simp [known, isData] at hk hd
    | num | bool | text | none => rfl
    | tup hl hi =>
      simp only [isData, isDataL_iff] at hd
      simp only [strip, stripL_eq, Exp.tup.injEq]
      refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
      simp at h h₂
      have hm := List.getElem_mem h₂
      have := List.sizeOf_lt_of_mem hm
      rw [List.getElem_map]; exact ih _ _ (by omega) (hd _ hm) (hi i h₂ h₁)
    | list hl hi =>
      simp only [isData, isDataL_iff] at hd
      simp only [strip, stripL_eq, Exp.list.injEq]
      refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
      simp at h h₂
      have hm := List.getElem_mem h₂
      have := List.sizeOf_lt_of_mem hm
      rw [List.getElem_map]; exact ih _ _ (by omega) (hd _ hm) (hi i h₂ h₁)
    | some h' => simp at h; simp only [strip]; rw [ih _ _ (by omega) (by simpa [isData] using hd) h']
    | inj h' => simp at h; simp only [strip]; rw [ih _ _ (by omega) (by simpa [isData] using hd) h']
    | @str _ _ efs hl hi =>
      simp only [isData, isDataF_iff] at hd
      simp only [strip, stripF_zip, Exp.str.injEq, true_and]
      congr 1
      refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
      simp at h h₂
      have hm := List.getElem_mem h₂
      have := List.sizeOf_lt_of_mem hm
      have h3 : sizeOf efs[i].e < sizeOf efs[i] := by
        generalize efs[i] = f; cases f; simp [ExpField.e]; omega
      rw [List.getElem_map]; exact ih _ _ (by omega) (hd _ hm) (hi i h₂ h₁)
    | _ => simp [isData] at hd

theorem Den.data_eq (hd : isData e = true) (h : Den Fresh Bi S L ρ e w) : w = strip e :=
  den_data_inv _ e w le_rfl hd h

theorem core_cases (h : core e = true) : (∃ x, e = .var x) ∨ isData e = true := by
  cases e <;> simp_all [core]

theorem known_of_data (h : isData e = true) : known L e = true := by cases e <;> simp_all [known, isData]

/-! ## A reduction step adds no results -/

theorem CatW.list_inv (h : CatW w₁ w₂ (.list ws)) : ∃ a b, w₁ = .list a ∧ w₂ = .list b ∧ ws = a ++ b := by
  cases w₁ <;> cases w₂ <;> simp_all [CatW]

theorem body_back (hb : bodyB x b = true) (h : Holds Fresh Bi (.stepExp S b (some b')))
    (hr : BodyR Fresh Bi S x b' c w) : BodyR Fresh Bi S x b c w := by
  cases b with
  | var => cases h
  | sub e t₁ t₂ =>
    cases e with
    | var y =>
      simp [bodyB] at hb; subst hb
      cases h with
      | stepExp_SUB_refl => cases hr; exact .sub .refl
      | stepExp_SUB_ctx1 h => cases h
      | stepExp_SUB_ctx2 h => cases hr with | sub hc => exact .sub (.st₁ h hc)
      | stepExp_SUB_ctx3 h => cases hr with | sub hc => exact .sub (.st₂ h hc)
    | _ => simp [bodyB] at hb
  | _ => simp [bodyB] at hb

theorem bodyB_step (hb : bodyB x b = true) (h : Holds Fresh Bi (.stepExp S b (some b'))) : bodyB x b' = true := by
  cases b with
  | var => cases h
  | sub e t₁ t₂ =>
    cases e with
    | var y =>
      cases h with
      | stepExp_SUB_refl => exact hb
      | stepExp_SUB_ctx1 h => cases h
      | stepExp_SUB_ctx2 | stepExp_SUB_ctx3 => exact hb
    | _ => simp [bodyB] at hb
  | _ => simp [bodyB] at hb

theorem core_step (hc : core e = true) (h : Holds Fresh Bi (.stepExp S e (some e'))) : core e' = true := by
  rcases core_cases hc with ⟨x, rfl⟩ | hd
  · cases h
  · have := (data_step h hd).1
    cases e' <;> simp_all [core]

theorem core_of_data (h : isData e = true) : core e = true := by cases e <;> simp_all [core, isData]

/-- The instance of a body for the data `d`. -/
theorem body_subst {s : Subst} {r : Exp} (hb : bodyB x b = true) (hs : s.typ = []) (hm : (x, d) ∈ s.exp)
    (hu : ∀ d', (x, d') ∈ s.exp → d' = d) (h : SubstR Fresh (.exp s b r)) (hd : isData d = true)
    (hr : Den Fresh Bi S L ρ r w) : BodyR Fresh Bi S x b (strip d) w := by
  have hv : ∀ r, SubstR Fresh (.exp s (.var x) r) → r = d := by
    intro r h
    cases h with
    | exp_VAR_subst h _ => exact hu _ h
    | exp_VAR h => exact absurd hm (h _)
  cases b with
  | var y =>
    simp [bodyB] at hb; subst hb
    obtain rfl := hv _ h
    rw [hr.data_eq hd]; exact .var
  | sub e t₁ t₂ =>
    cases e with
    | var y =>
      simp [bodyB] at hb; subst hb
      cases h with
      | exp_SUB h h₁ h₂ =>
        obtain rfl := hv _ h
        cases hr with
        | other hk => simp [known, core_of_data hd] at hk
        | sub hD hc => rw [hD.data_eq hd] at hc; exact .sub (.ren₁ hs h₁ (.ren₂ hs h₂ hc))
    | _ => simp [bodyB] at hb
  | _ => simp [bodyB] at hb

/-! ## Updates -/

/-- The part of `Den.upd` about the path. -/
def UD (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L : List Id) (ρ : Id → Exp → Prop) (e₁ : Exp) (p : Path) (c w : Exp) : Prop :=
  ∃ ws : List Exp, ∃ ns : List ℕ, ws.length = (prefs p).length ∧ ns.length = (idxs p).length ∧
    (∀ i (h₁ : i < (prefs p).length) (h₂ : i < ws.length), Den Fresh Bi S L ρ (.acc e₁ (prefs p)[i]) ws[i]) ∧
    (∀ i (h₁ : i < (idxs p).length) (h₂ : i < ns.length), Den Fresh Bi S L ρ (idxs p)[i] (.num (.nat ns[i]))) ∧ Rb p ws ns c w

theorem den_upd_iff (hp : okPath p = true) : Den Fresh Bi S L ρ (.upd e₁ p e₂) w ↔ ∃ c, Den Fresh Bi S L ρ e₂ c ∧ UD Fresh Bi S L ρ e₁ p c w := by
  constructor
  · intro h
    cases h with
    | other h => simp [known, hp] at h
    | upd _ h₂ hl hl' h hi hr => exact ⟨_, h₂, _, _, hl, hl', h, hi, hr⟩
  · rintro ⟨c, h₂, ws, ns, hl, hl', h, hi, hr⟩; exact .upd hp h₂ hl hl' h hi hr

theorem den_ext_iff (hp : okPath p = true) : Den Fresh Bi S L ρ (.ext e₁ p e₂) w ↔ Den Fresh Bi S L ρ (.upd e₁ p (.cat (.acc e₁ p) e₂)) w := by
  constructor
  · intro h
    cases h with
    | other h => simp [known, hp] at h
    | ext _ h => exact h
  · exact .ext hp

theorem ud_root : UD Fresh Bi S L ρ e₁ .root c w ↔ w = c :=
  ⟨fun ⟨_, _, _, _, _, _, h⟩ => h, fun h => ⟨[], [], rfl, rfl, by simp [prefs], by simp [idxs], h⟩⟩

theorem ud_idx : UD Fresh Bi S L ρ e₁ (.idx p i) c w ↔ ∃ l n, Den Fresh Bi S L ρ (.acc e₁ p) (.list l) ∧ Den Fresh Bi S L ρ i (.num (.nat n)) ∧
    n < l.length ∧ UD Fresh Bi S L ρ e₁ p (.list (l.set n c)) w := by
  constructor
  · rintro ⟨ws, ns, hl, hl', h, hi, hr⟩
    match ws, ns, hl, hl' with
    | v :: ws, n :: ns, hl, hl' =>
      cases v with
      | list l =>
        obtain ⟨h1, h2⟩ := hr
        exact ⟨l, n, h 0 (by simp [prefs]) (by simp), hi 0 (by simp [idxs]) (by simp), h1, ws, ns, by simpa [prefs] using hl, by simpa [idxs] using hl',
          fun j a b => h (j + 1) (by simpa [prefs] using a) (by simpa using b), fun j a b => hi (j + 1) (by simpa [idxs] using a) (by simpa using b), h2⟩
      | _ => simp [Rb] at hr
    | [], _, hl, _ => simp [prefs] at hl
    | _ :: _, [], _, hl' => simp [idxs] at hl'
  · rintro ⟨l, n, h1, h2, h3, ws, ns, hl, hl', h, hi, hr⟩
    refine ⟨.list l :: ws, n :: ns, by simp [prefs, hl], by simp [idxs, hl'], fun j a b => ?_, fun j a b => ?_, h3, hr⟩
    · cases j with
      | zero => exact h1
      | succ j => exact h j (by simpa [prefs] using a) (by simpa using b)
    · cases j with
      | zero => exact h2
      | succ j => exact hi j (by simpa [idxs] using a) (by simpa using b)

theorem ud_slice : UD Fresh Bi S L ρ e₁ (.slice p i j) c w ↔ ∃ l n m c', c = .list c' ∧ Den Fresh Bi S L ρ (.acc e₁ p) (.list l) ∧
    Den Fresh Bi S L ρ i (.num (.nat n)) ∧ Den Fresh Bi S L ρ j (.num (.nat m)) ∧
    n + m ≤ l.length ∧ UD Fresh Bi S L ρ e₁ p (.list (l.take n ++ c' ++ l.drop (n + m))) w := by
  constructor
  · rintro ⟨ws, ns, hl, hl', h, hi, hr⟩
    match ws, ns, hl, hl' with
    | v :: ws, n :: m :: ns, hl, hl' =>
      cases v with
      | list l =>
        cases c with
        | list c =>
          obtain ⟨h1, h2⟩ := hr
          exact ⟨l, n, m, c, rfl, h 0 (by simp [prefs]) (by simp), hi 0 (by simp [idxs]) (by simp), hi 1 (by simp [idxs]) (by simp), h1, ws, ns,
            by simpa [prefs] using hl, by simpa [idxs] using hl',
            fun j a b => h (j + 1) (by simpa [prefs] using a) (by simpa using b), fun j a b => hi (j + 2) (by simpa [idxs] using a) (by simpa using b), h2⟩
        | _ => simp [Rb] at hr
      | _ => simp [Rb] at hr
    | [], _, hl, _ => simp [prefs] at hl
    | _ :: _, [], _, hl' => simp [idxs] at hl'
    | _ :: _, [_], _, hl' => simp [idxs] at hl'
  · rintro ⟨l, n, m, c, rfl, h1, h2, h2', h3, ws, ns, hl, hl', h, hi, hr⟩
    refine ⟨.list l :: ws, n :: m :: ns, by simp [prefs, hl], by simp [idxs, hl'], fun j a b => ?_, fun j a b => ?_, h3, hr⟩
    · cases j with
      | zero => exact h1
      | succ j => exact h j (by simpa [prefs] using a) (by simpa using b)
    · match j with
      | 0 => exact h2
      | 1 => exact h2'
      | j + 2 => exact hi j (by simpa [idxs] using a) (by simpa using b)

theorem ud_dot : UD Fresh Bi S L ρ e₁ (.dot p a) c w ↔ ∃ t fs k f, Den Fresh Bi S L ρ (.acc e₁ p) (.str t fs) ∧ fs[k]? = some f ∧ f.a = a ∧
    UD Fresh Bi S L ρ e₁ p (.str dT (fs.set k (.mk a c none))) w := by
  constructor
  · rintro ⟨ws, ns, hl, hl', h, hi, hr⟩
    match ws, hl with
    | v :: ws, hl =>
      cases v with
      | str t fs =>
        obtain ⟨k, f, h1, h2, h3⟩ := hr
        exact ⟨t, fs, k, f, h 0 (by simp [prefs]) (by simp), h1, h2, ws, ns, by simpa [prefs] using hl, hl',
          fun j a b => h (j + 1) (by simpa [prefs] using a) (by simpa using b), hi, h3⟩
      | _ => simp [Rb] at hr
    | [], hl => simp [prefs] at hl
  · rintro ⟨t, fs, k, f, h1, h2, h3, ws, ns, hl, hl', h, hi, hr⟩
    refine ⟨.str t fs :: ws, ns, by simp [prefs, hl], hl', fun j a b => ?_, hi, k, f, h2, h3, hr⟩
    cases j with
    | zero => exact h1
    | succ j => exact h j (by simpa [prefs] using a) (by simpa using b)

theorem ud_mono {S' : Store} {L' : List Id} {ρ' : Id → Exp → Prop} {e₁' : Exp} (h : UD Fresh Bi S L ρ e₁ p c w)
    (ha : ∀ q w, Den Fresh Bi S L ρ (.acc e₁ q) w → Den Fresh Bi S' L' ρ' (.acc e₁' q) w)
    (hi : ∀ i ∈ idxs p, ∀ w, Den Fresh Bi S L ρ i w → Den Fresh Bi S' L' ρ' i w) : UD Fresh Bi S' L' ρ' e₁' p c w := by
  obtain ⟨ws, ns, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ws, ns, h1, h2, fun j a b => ha _ _ (h3 j a b), fun j a b => hi _ (List.getElem_mem _) _ (h4 j a b), h5⟩

/-- What the parts of a step preserve. -/
def DenJ (Fresh : Id → Prop) (Bi : Builtins) (L : List Id) (ρ : Id → Exp → Prop) : J → Prop
  | .stepExp S e (some e') => ∀ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L ρ e w
  | .stepPath S p (some p') => (∀ e w, Den Fresh Bi S L ρ (.acc e p') w → Den Fresh Bi S L ρ (.acc e p) w) ∧
      (okPath p = true → okPath p' = true) ∧ ∀ e c w, UD Fresh Bi S L ρ e p' c w → UD Fresh Bi S L ρ e p c w
  | .stepExpfield S f (some f') => f'.a = f.a ∧ ∀ w, Den Fresh Bi S L ρ f'.e w → Den Fresh Bi S L ρ f.e w
  | .stepExppull S f (some f') => f'.x = f.x ∧ (core f.e = true → core f'.e = true) ∧
      ∀ w, Den Fresh Bi S L ρ f'.e w → Den Fresh Bi S L ρ f.e w
  | .stepIter S it (some it') => ∃ y n n', it = .sup y n ∧ it' = .sup y n' ∧
      ∀ w, Den Fresh Bi S L ρ n' w → Den Fresh Bi S L ρ n w
  | _ => True

theorem den_set {es ws : List Exp} {n : ℕ} (hn : es[n]? = some e) 
    (_ : (es.set n e').length = ws.length) (hi : ∀ i (h₁ : i < (es.set n e').length) (h₂ : i < ws.length), Den Fresh Bi S L ρ (es.set n e')[i] ws[i])
    (ih : ∀ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L ρ e w) :
    ∀ i (h₁ : i < es.length) (h₂ : i < ws.length), Den Fresh Bi S L ρ es[i] ws[i] := by
  intro i h₁ h₂
  have h := hi i (by simpa using h₁) h₂
  rw [List.getElem_set] at h
  obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp hn
  split at h
  · rename_i hq; subst hq; exact ih _ h
  · exact h

theorem Den.opt_inv (h : Den Fresh Bi S L ρ (.opt o) w) : ∃ o', w = .opt o' := by
  cases h with
  | other h => simp [known] at h
  | none => exact ⟨_, rfl⟩
  | some => exact ⟨_, rfl⟩

theorem den_sub_inv (h : Den Fresh Bi S L ρ (.sub e t₁ t₂) w) (hd : isData e = true) :
    Co Fresh Bi S t₁ t₂ (strip e) w := by
  cases h with
  | other hk => cases e <;> simp_all [known, core, isData]
  | sub hD hc => rwa [hD.data_eq hd] at hc

theorem getElem_val {vs : List Exp} {n : ℕ} (h : vs[n]? = some v) : (vs.map strip)[n]? = some (strip v) := by simp [h]

theorem den_list_data {l : List Exp} (h : isData (.list l) = true) (hD : Den Fresh Bi S L ρ (.list l) w) :
    w = .list (l.map strip) := by rw [hD.data_eq h]; simp [strip, stripL_eq]

theorem zip₃_getElem {α β γ δ : Type} (f : α → β → γ → δ) : ∀ (as : List α) (bs : List β) (cs : List γ)
    (i : ℕ) (h : i < (List.zipWith₃ f as bs cs).length) (h₁ : i < as.length) (h₂ : i < bs.length) (h₃ : i < cs.length),
    (List.zipWith₃ f as bs cs)[i] = f as[i] bs[i] cs[i]
  | [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, h => by simp at h
  | a :: as, b :: bs, c :: cs, 0, _, _, _, _ => rfl
  | a :: as, b :: bs, c :: cs, i + 1, h, h₁, h₂, h₃ => by
    simp only [List.zipWith₃, List.getElem_cons_succ]
    exact zip₃_getElem f as bs cs i _ _ _ _

theorem zip₃_length {α β γ δ : Type} (f : α → β → γ → δ) (as : List α) (bs : List β) (cs : List γ)
    (h₁ : as.length = bs.length) (h₂ : as.length = cs.length) : (List.zipWith₃ f as bs cs).length = as.length :=
  (zipWith₃_spec f as bs cs h₁ h₂).1

theorem den_iter_back {it' : Iter} (hk : known L (.iter b it [.mk x t e]) = true)
    (hb : bodyB x b' = true) (hn : supNe x it' = true) (hc : core e' = true)
    (h : Den Fresh Bi S L ρ (.iter b' it' [.mk x t' e']) w) :
    (∀ c w, BodyR Fresh Bi S x b' c w → BodyR Fresh Bi S x b c w) →
    (∀ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L ρ e w) →
    (it' = it ∨ (∃ y n n', it = .sup y n ∧ it' = .sup y n' ∧ ∀ w, Den Fresh Bi S L ρ n' w → Den Fresh Bi S L ρ n w) ∨
      ((it = .star ∨ it = .plus) ∧ (it' = .star ∨ ∃ y n, it' = .sup y n))) →
    Den Fresh Bi S L ρ (.iter b it [.mk x t e]) w := by
  intro h1 h2 h3
  cases h with
  | other hk' =>
    simp only [known, Bool.and_eq_true] at hk
    simp [known, hb, hn, hc] at hk'
    simp [hk'] at hk
  | quest0 h =>
    rcases h3 with rfl | ⟨_, _, _, _, h, _⟩ | ⟨_, h | ⟨_, _, h⟩⟩ <;> first | exact .quest0 (h2 _ ‹_›) | cases h
  | quest1 h hb =>
    rcases h3 with rfl | ⟨_, _, _, _, h, _⟩ | ⟨_, h | ⟨_, _, h⟩⟩ <;>
      first | exact .quest1 (h2 _ ‹_›) (h1 _ _ ‹_›) | cases h
  | star hi h hl hb =>
    rcases h3 with rfl | ⟨_, _, _, _, h', _⟩ | ⟨hi', _⟩
    · exact .star hi (h2 _ h) hl fun i a b => h1 _ _ (hb i a b)
    · subst h'; simp at hi
    · exact .star hi' (h2 _ h) hl fun i a b => h1 _ _ (hb i a b)
  | sup hn' h hl hb =>
    rcases h3 with rfl | ⟨_, _, _, rfl, h', h4⟩ | ⟨hi', _⟩
    · exact .sup hn' (h2 _ h) hl fun i a b => h1 _ _ (hb i a b)
    · cases h'; exact .sup (h4 _ hn') (h2 _ h) hl fun i a b => h1 _ _ (hb i a b)
    · exact .star hi' (h2 _ h) hl fun i a b => h1 _ _ (hb i a b)

theorem Den.data' (hd : isData e = true) (h : strip e = w) : Den Fresh Bi S L ρ e w := h ▸ .data hd

theorem den_acc_back (ih : ∀ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L ρ e w) :
    ∀ {p : Path} {w}, Den Fresh Bi S L ρ (.acc e' p) w → Den Fresh Bi S L ρ (.acc e p) w
  | .root, _, h => by cases h with
    | other h => simp [known] at h
    | root h => exact .root (ih _ h)
  | .the p, _, h => by cases h with
    | other h => simp [known] at h
    | the h => exact .the (den_acc_back ih h)
  | .idx p i, _, h => by cases h with
    | other h => simp [known] at h
    | idx h hi hn => exact .idx (den_acc_back ih h) hi hn
  | .slice .., _, _ => .other rfl
  | .dot p a, _, h => by cases h with
    | other h => simp [known] at h
    | dot h hn ha => exact .dot (den_acc_back ih h) hn ha
  | .proj p m, _, h => by cases h with
    | other h => simp [known] at h
    | proj h => exact .proj (den_acc_back ih h)

/-- The outermost constructor decides: outside `known`, everything is a denotation. -/
theorem den_known (h : known L e = true → Den Fresh Bi S L ρ e w) : Den Fresh Bi S L ρ e w := by
  cases hk : known L e with
  | true => exact h hk
  | false => exact .other hk

theorem iter_shape {eps : List ExpPull} (h : known L (.iter b it eps) = true) :
    ∃ x t e, eps = [.mk x t e] ∧ x ∉ L ∧ bodyB x b = true ∧ supNe x it = true ∧ core e = true := by
  match eps, h with
  | [.mk x t e], h =>
    simp only [known, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact ⟨x, t, e, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | [], h => simp [known] at h
  | _ :: _ :: _, h => simp [known] at h

set_option maxHeartbeats 1000000 in
theorem den_stepJ {j : J} (h : Holds Fresh Bi j) : DenJ Fresh Bi L ρ j := by
  induction h
  all_goals try exact trivial
  all_goals simp only [DenJ] at *
  all_goals try (intro w h; exact .other rfl)
  case stepIter_SUP_ctx ih => exact ⟨_, _, _, rfl, rfl, ih⟩
  case stepExppull_ctx1 => exact ⟨rfl, id, fun _ h => h⟩
  case stepExppull_ctx2 h ih => exact ⟨rfl, fun hc => core_step hc h, ih⟩
  case stepExp_BIN_BOOL => intro w h; cases h with | other h => simp [known] at h | bool => exact .binBool .bool .bool
  case stepExp_BIN_NUM h => intro w h'; cases h' with | other h => simp [known] at h | num => exact .binNum .num .num h
  case stepExp_CMP_EQ_true h₁ h₂ h =>
    intro w h'; cases h' with
    | other h => simp [known] at h
    | bool => exact .eq (.data (isVal_data h₁)) (.data (isVal_data h₂)) (by simp [sameVal_strip h])
  case stepExp_CMP_EQ_false h₁ h₂ h =>
    intro w h'; cases h' with
    | other h => simp [known] at h
    | bool => exact .eq (.data (isVal_data h₁)) (.data (isVal_data h₂)) (by simp [strip_eq_iff h₁ h₂, h])
  case stepExp_CMP_NE_true h₁ h₂ h =>
    intro w h'; cases h' with
    | other h => simp [known] at h
    | bool => exact .ne (.data (isVal_data h₁)) (.data (isVal_data h₂)) (by simp [strip_eq_iff h₁ h₂, h])
  case stepExp_CMP_NE_false h₁ h₂ h =>
    intro w h'; cases h' with
    | other h => simp [known] at h
    | bool => exact .ne (.data (isVal_data h₁)) (.data (isVal_data h₂)) (by simp [sameVal_strip h])
  case stepExp_CMP_NUM h =>
    intro w h'; cases h' with
    | other h => simp [known] at h
    | bool => exact .cmpNum .num .num h
  case stepExp_SEL_tup hv _ h =>
    intro w h'
    have hd := isVal_data (hv _ (List.mem_of_getElem? h))
    rw [h'.data_eq hd]
    refine .sel (ws := _) (.data (isVal_data (.tup _ hv))) ?_
    all_goals simp [stripL_eq, h]
  case stepExp_LEN_list hv =>
    intro w h'
    have := h'.data_eq rfl
    subst this
    have h := Den.data (Fresh := Fresh) (Bi := Bi) (S := ‹Store›) (L := L) (ρ := ρ) (isVal_data (.list _ hv))
    simp only [strip, stripL_eq] at h
    simpa [strip] using Den.len h
  case stepExp_CAT_opt1 =>
    intro w h; obtain ⟨o, rfl⟩ := h.opt_inv; exact .cat h .none (.inl ⟨rfl, rfl⟩)
  case stepExp_CAT_opt2 =>
    intro w h; obtain ⟨o, rfl⟩ := h.opt_inv; exact .cat .none h (.inr ⟨rfl, rfl⟩)
  case stepExp_CAT_list es₁ es₂ =>
    intro w h
    cases h with
    | other h => simp [known] at h
    | @list _ ws hl hi =>
      simp at hl
      refine .cat (w₁ := .list (ws.take es₁.length)) (w₂ := .list (ws.drop es₁.length))
        (.list (by simp; omega) fun i h₁ h₂ => ?_) (.list (by simp; omega) fun i h₁ h₂ => ?_) (by simp [CatW])
      · have := hi i (by simp; omega) (by omega)
        rw [List.getElem_append_left h₁] at this
        simpa using this
      · have := hi (es₁.length + i) (by simp; omega) (by omega)
        rw [List.getElem_append_right (by omega)] at this
        simpa using this
  case stepExp_CAT_str as es₁ es₂ hl₁ hl₂ =>
    intro w h
    cases h with
    | other h => simp [known] at h
    | @str ws _ _ hl hi =>
      have hl' : as.length = ws.length := by simpa [fieldsT, ← hl₁, ← hl₂] using hl
      have key : ∀ i : Fin as.length, ∃ w₁ w₂, Den Fresh Bi ‹Store› L ρ (es₁[i.1]'(by omega)) w₁ ∧
          Den Fresh Bi ‹Store› L ρ (es₂[i.1]'(by omega)) w₂ := by
        intro i
        have := hi i.1 (by simp [fieldsT, ← hl₁, ← hl₂]) (by omega)
        simp only [fieldsT, List.getElem_zipWith, ExpField.e] at this
        cases this with
        | other h => simp [known] at h
        | cat h₁ h₂ _ => exact ⟨_, _, h₁, h₂⟩
      choose f g hf hg using key
      refine .cat (.str (ws := List.ofFn f) (by simp [fieldsT, ← hl₁]) fun i h₁ h₂ => ?_)
        (.str (ws := List.ofFn g) (by simp [fieldsT, ← hl₂]) fun i h₁ h₂ => ?_) ⟨_, _, rfl⟩
      · simp only [fieldsT, List.getElem_zipWith, ExpField.e, List.getElem_ofFn]
        exact hf ⟨i, by simpa using h₂⟩
      · simp only [fieldsT, List.getElem_zipWith, ExpField.e, List.getElem_ofFn]
        exact hg ⟨i, by simpa using h₂⟩
  case stepExp_STR efs qps _ _ hl' _ _ _ =>
    intro w h
    cases h with
    | other h => simp [known] at h
    | @str ws _ _ hl hi =>
      simp [← hl'] at hl
      have : List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none)
          (List.zipWith (fun ef qp => ExpField.mk ef.a ef.e (some qp)) efs qps) ws =
          List.zipWith (fun f w => .mk f.a w none) efs ws := by
        refine List.ext_getElem (by simp [← hl']) fun i h₁ h₂ => by simp [ExpField.a]
      rw [this]
      refine .str hl fun i h₁ h₂ => ?_
      simpa [ExpField.e] using hi i (by simp [← hl', h₁]) h₂
  case stepExp_INJ =>
    intro w h
    cases h with
    | other h => simp [known] at h
    | inj h => exact .inj h
  case stepExp_ITER_SUP_good hl hp ht hr hs =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    obtain ⟨l, rfl, he⟩ := one_all2 hl hp
    simp only [ExpPull.e] at he; subst he
    obtain ⟨hln, hcl, hcs⟩ := transpose_one ht
    simp only [core, isData, isDataL_iff] at hc
    cases h with
    | other h => simp [known] at h
    | list hl' hi =>
      refine .sup (cs := l.map strip) (by simpa [hln] using Den.num) (.data' ?_ ?_) (by simp; omega) ?_
      · simpa [isData, isDataL_iff] using hc
      · simp [strip, stripL_eq]
      · intro i h₁ h₂
        simp at h₁
        have h3 := hs i (by omega) (by omega)
        rw [hcs i (by omega) h₁] at h3
        have h4 := hi i (by omega) h₂
        simp only [List.getElem_map]
        simp only [supNe, bne_iff_ne, ne_eq] at hx
        refine body_subst hb rfl (by simp [ExpPull.x]) ?_ h3 (hc _ (List.getElem_mem h₁)) h4
        intro d' hd'
        simp [ExpPull.x, Ne.symm hx] at hd'
        exact hd'
  case stepExp_ITER_QUEST_some hl hp ht hs =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    obtain ⟨o, rfl, he⟩ := one_all2 hl hp
    simp only [ExpPull.e] at he; subst he
    cases o with
    | none => simp [transposeOpt] at ht
    | some d =>
      simp [transposeOpt] at ht; subst ht
      simp only [core, isData] at hc
      cases h with
      | other h => simp [known] at h
      | some h =>
        exact .quest1 (.data' (by simpa [isData] using hc) (by simp [strip]))
          (body_subst hb rfl (by simp [ExpPull.x]) (by simp [ExpPull.x]) hs hc h)
  case stepExp_ITER_QUEST_none hl hp ht =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    obtain ⟨o, rfl, he⟩ := one_all2 hl hp
    simp only [ExpPull.e] at he; subst he
    cases o with
    | some d => simp [transposeOpt] at ht
    | none =>
      obtain rfl := h.data_eq rfl
      exact .quest0 .none
  case stepExp_ITER_PLUS =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    exact den_iter_back hk hb rfl hc h (fun _ _ h => h) (fun _ h => h) (.inr (.inr ⟨.inr rfl, .inl rfl⟩))
  case stepExp_ITER_STAR hyp =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    exact den_iter_back hk hb (by simpa [supNe, ExpPull.x] using hyp) hc h (fun _ _ h => h) (fun _ h => h)
      (.inr (.inr ⟨.inl rfl, .inr ⟨_, _, rfl⟩⟩))
  case stepExp_ITER_ctx1 h _ =>
    intro w h'
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    exact den_iter_back hk (bodyB_step hb h) hx hc h' (fun _ _ => body_back hb h) (fun _ h => h) (.inl rfl)
  case stepExp_ITER_ctx2 ih =>
    intro w h'
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    obtain ⟨y, n, n', rfl, rfl, ih⟩ := ih
    exact den_iter_back (it' := .sup y n') hk hb hx hc h' (fun _ _ h => h) (fun _ h => h) (.inr (.inl ⟨_, _, _, rfl, rfl, ih⟩))
  case stepExp_ITER_ctx3 n hn h ih =>
    intro w h'
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hc⟩ := iter_shape hk
    cases n with
    | succ n => simp at hn
    | zero =>
      simp at hn; subst hn
      simp only [List.set_cons_zero] at h'
      obtain ⟨x', t', e', hq⟩ : ∃ x t e, ‹ExpPull› = .mk x t e := by
        cases ‹ExpPull›; exact ⟨_, _, _, rfl⟩
      subst hq
      simp only [ExpPull.x, ExpPull.e] at ih
      obtain ⟨rfl, h1, h2⟩ := ih
      exact den_iter_back hk hb hx (h1 hc) h' (fun _ _ h => h) h2 (.inl rfl)
  case stepExp_SUB_refl => intro w h; exact den_known fun hk => .sub h .refl
  case stepExp_SUB_TUP hl₁ hl₂ hl₃ hl₄ h₁ h₂ =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core] at hk
    refine .sub (.data hk) ?_
    simp only [strip, stripL_eq]
    simp only [isData, isDataL_iff] at hk
    cases h with
    | other h => simp [known] at h
    | tup hl hi =>
      have hz := zip₃_length (fun e a b => Exp.sub e a b) _ _ _ hl₃ hl₄
      rw [hz] at hl
      refine .tup (by simpa using hl₁) (by simpa using hl₂) (by simpa using hl) fun i i₁ i₂ i₃ i₄ => ?_
      simp at i₁
      have := hi i (by omega) i₂
      rw [zip₃_getElem _ _ _ _ i _ i₁ (by omega) (by omega)] at this
      simp only [List.getElem_map]
      exact .ren₁ rfl (h₁ i i₃ (by omega)) (.ren₂ rfl (h₂ i i₄ (by omega))
        (den_sub_inv this (hk _ (List.getElem_mem i₁))))
  case stepExp_SUB_OPT eo _ _ =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core] at hk
    refine .sub (.data hk) ?_
    cases eo with
    | none => obtain rfl := h.data_eq rfl; exact .none
    | some e =>
      simp only [isData] at hk
      cases h with
      | other h => simp [known] at h
      | some h => exact .some (den_sub_inv h hk)
  case stepExp_SUB_LIST =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core] at hk
    refine .sub (.data hk) ?_
    simp only [strip, stripL_eq]
    simp only [isData, isDataL_iff] at hk
    cases h with
    | other h => simp [known] at h
    | list hl hi =>
      refine .list (by simpa using hl) fun i i₁ i₂ => ?_
      simp at i₁
      have := hi i (by simpa using i₁) i₂
      simp only [List.getElem_map] at this ⊢
      exact den_sub_inv this (hk _ (List.getElem_mem i₁))
  case stepExp_SUB_STR tfs₂ tfs₁' _ ats es _ _ ht₁ ht₂ hl hl' hm =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core] at hk
    have hs : ∀ t, strip (.str t (fieldsT ats es)) =
        .str dT (List.zipWith (fun a c => .mk a c none) ats (es.map strip)) := by
      intro t
      simp only [strip, stripF_eq, Exp.str.injEq, true_and]
      refine List.ext_getElem (by simp [fieldsT]) fun i h₁ h₂ => by
        simp [fieldsT, stripFd, ExpField.a, ExpField.e]
    refine .sub (.data hk) ?_
    rw [hs]
    simp only [isData, isDataF_iff] at hk
    subst ht₁ ht₂
    cases h with
    | other h => simp [known] at h
    | @str ws _ _ hw hi =>
      have hz := zip₃_length (fun (tf₂ tf₁ : TypField) e => ExpField.mk tf₂.a (Exp.sub e tf₁.tp.t tf₂.tp.t) none) tfs₂ tfs₁' es
        (by omega) (by omega)
      rw [hz] at hw
      have : List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none)
          (List.zipWith₃ (fun tf₂ tf₁ e => ExpField.mk tf₂.a (e.sub tf₁.tp.t tf₂.tp.t) none) tfs₂ tfs₁' es) ws =
          List.zipWith (fun (tf : TypField) w => .mk tf.a w none) tfs₂ ws := by
        refine List.ext_getElem (by simp [zip₃_length _ _ _ _ (show tfs₂.length = tfs₁'.length by omega) (show tfs₂.length = es.length by omega)]) fun i h₁ h₂ => ?_
        simp at h₂
        simp only [List.getElem_zipWith]
        rw [zip₃_getElem _ _ _ _ i _ (by omega) (by omega) (by omega)]; rfl
      rw [this]
      refine .str (sel := tfs₁') (by simpa using hl) (by simpa using hl') (by simp; omega)
        (fun i i₁ i₂ => hm i i₁ i₂) fun i i₁ i₂ i₃ i₄ i₅ => ?_
      simp at i₁
      have := hi i (by omega) i₂
      rw [zip₃_getElem _ _ _ _ i _ (by omega) (by omega) (by omega)] at this
      simp only [List.getElem_map]
      refine den_sub_inv this ?_
      have hm : ExpField.mk ats[i] es[i] (some trueqpr) ∈ fieldsT ats es := by
        have : (fieldsT ats es)[i]'(by simp [fieldsT]; omega) = ExpField.mk ats[i] es[i] (some trueqpr) := by simp [fieldsT]
        rw [← this]; exact List.getElem_mem _
      exact hk _ hm
  case stepExp_SUB_INJ ht₁ ht₂ h₁ h₂ =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core] at hk
    refine .sub (.data hk) ?_
    simp only [isData] at hk
    subst ht₁ ht₂
    cases h with
    | other h => simp [known] at h
    | inj h => exact .inj h₁ h₂ (den_sub_inv h hk)
  case stepExp_ACC_ROOT => intro w h; exact .root h
  case stepExp_ACC_THE_some ih => intro w h; exact .the (ih _ (.some h))
  case stepExp_ACC_IDX_inb hv _ _ h' ih =>
    intro w h
    have hd := isVal_data (hv _ (List.mem_of_getElem? h'))
    obtain rfl := h.data_eq hd
    exact .idx (ih _ (.data (isVal_data (.list _ hv)))) .num (by simp [stripL_eq, h'])
  case stepExp_ACC_DOT f a h hq hv n hn ha ih =>
    intro w h
    have hd := isVal_data (hv _ (List.mem_of_getElem? hn))
    obtain rfl := h.data_eq hd
    have := ih _ (.data (by simp only [isData, isDataF_iff]; exact fun f hf => isVal_data (hv f hf)))
    simp only [strip, stripF_eq] at this
    exact .dot (f := stripFd f) (n := n) this (by simp [hn]) (by simpa [stripFd, ExpField.a] using ha)
  case stepExp_ACC_PROJ_good ih => intro w h; exact .proj (ih _ (.inj h))
  case stepExp_BIN_ctx1 ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | binNum h₁ h₂ h => exact .binNum (ih _ h₁) h₂ h
    | binBool h₁ h₂ => exact .binBool (ih _ h₁) h₂
  case stepExp_BIN_ctx2 ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | binNum h₁ h₂ h => exact .binNum h₁ (ih _ h₂) h
    | binBool h₁ h₂ => exact .binBool h₁ (ih _ h₂)
  case stepExp_CMP_ctx1 ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | eq h₁ h₂ h => exact .eq (ih _ h₁) h₂ h
    | ne h₁ h₂ h => exact .ne (ih _ h₁) h₂ h
    | cmpNum h₁ h₂ h => exact .cmpNum (ih _ h₁) h₂ h
  case stepExp_CMP_ctx2 ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | eq h₁ h₂ h => exact .eq h₁ (ih _ h₂) h
    | ne h₁ h₂ h => exact .ne h₁ (ih _ h₂) h
    | cmpNum h₁ h₂ h => exact .cmpNum h₁ (ih _ h₂) h
  case stepExp_OPT_ctx ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | some h => exact .some (ih _ h)
  case stepExp_LIST_ctx hn _ ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | list hl hi => exact .list (by simpa using hl) (den_set hn hl hi ih)
  case stepExp_TUP_ctx hn _ ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | tup hl hi => exact .tup (by simpa using hl) (den_set hn hl hi ih)
  case stepExp_STR_ctx1 =>
    intro w h; cases h with
    | other h => simp [known] at h
    | str hl hi => exact .str hl hi
  case stepExp_STR_ctx2 efs ef _ ef' _ n hn _ ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | @str ws _ _ hl hi =>
      obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp hn
      have : List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none) (efs.set n ef') ws =
          List.zipWith (fun f w => .mk f.a w none) efs ws := by
        refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
        simp only [List.getElem_zipWith, List.getElem_set]
        split
        · rename_i h; subst h; rw [ih.1]
        · rfl
      rw [this]
      refine .str (by simpa using hl) fun i h₁ h₂ => ?_
      have h := hi i (by simpa using h₁) h₂
      rw [List.getElem_set] at h
      split at h
      · rename_i hq; subst hq; exact ih.2 _ h
      · exact h
  case stepExp_INJ_ctx1 =>
    intro w h; cases h with
    | other h => simp [known] at h
    | inj h => exact .inj h
  case stepExp_INJ_ctx2 ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | inj h => exact .inj (ih _ h)
  case stepExp_INJ_ctx3 =>
    intro w h; cases h with
    | other h => simp [known] at h
    | inj h => exact .inj h
  case stepExp_LEN_ctx ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | len h => exact .len (ih _ h)
  case stepExp_CAT_ctx1 ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | cat h₁ h₂ h => exact .cat (ih _ h₁) h₂ h
  case stepExp_CAT_ctx2 ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | cat h₁ h₂ h => exact .cat h₁ (ih _ h₂) h
  case stepExp_SEL_ctx ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | sel h hn => exact .sel (ih _ h) hn
  case stepExp_ACC_ctx1 ih => intro w h; exact den_acc_back ih h
  case stepExp_ACC_ctx2 ih => intro w h; exact ih.1 _ _ h
  case stepExp_UPD_ROOT => intro w h; exact (den_upd_iff rfl).mpr ⟨w, h, ud_root.mpr rfl⟩
  case stepExp_UPD_IDX_inb p vs n e₂ _ hv hn ih =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, okPath] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff hk).mp h
    cases h1 with
    | other h => simp [known] at h
    | @list _ cs hl hi =>
      have hn' : n < cs.length := by rw [← hl]; simpa using hn
      refine (den_upd_iff (by simpa [okPath] using hk)).mpr ⟨cs[n], by have := hi n (by simpa using hn) hn'; rwa [List.getElem_set_self] at this, ud_idx.mpr ⟨vs.map strip, n, ?_, .num, by simpa using hn, ?_⟩⟩
      · have := ih _ (.data (isVal_data (.list _ hv)))
        simpa [strip, stripL_eq] using this
      · have : (vs.map strip).set n cs[n] = cs := by
          refine List.ext_getElem (by simpa using hl) fun j a b => ?_
          rw [List.getElem_set]
          split
          · rename_i hq; subst hq; rfl
          · rename_i hq
            have := hi j (by simpa using a) b
            rw [List.getElem_set_ne hq] at this
            rw [List.getElem_map, this.data_eq (isVal_data (hv _ (List.getElem_mem _)))]
        rw [this]; exact h2
  case stepExp_UPD_SLICE_inb _ p vs n m es₂ _ hv hn ih =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, okPath] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff hk).mp h
    cases h1 with
    | other h => simp [known] at h
    | @list _ cs hl hi =>
      have hl' : cs.length = n + es₂.length + (vs.length - (n + m)) := by
        rw [← hl]; simp only [List.length_append, List.length_take, List.length_drop]; omega
      have hv' : ∀ j (a : j < vs.length), ∀ w, Den Fresh Bi ‹Store› L ρ vs[j] w → w = strip vs[j] := fun j a w h => h.data_eq (isVal_data (hv _ (List.getElem_mem _)))
      have hcs : (vs.map strip).take n ++ (cs.drop n).take es₂.length ++ (vs.map strip).drop (n + m) = cs := by
        refine List.ext_getElem ?_ fun j a b => ?_
        · simp only [List.length_append, List.length_take, List.length_drop, List.length_map]; omega
        · have h3 := hi j (by omega) b
          simp only [List.getElem_append, List.length_append, List.length_take, List.length_map, List.length_drop, List.getElem_take, List.getElem_drop, List.getElem_map] at h3 ⊢
          split
          · rename_i h4
            rw [dif_pos (by omega)] at h3
            split
            · rename_i h5
              rw [dif_pos (by omega)] at h3; exact (hv' _ _ _ h3).symm
            · congr 1; omega
          · rename_i h4
            rw [dif_neg (by omega)] at h3
            have h6 := hv' _ _ _ h3
            rw [h6]; congr 2; omega
      refine (den_upd_iff (by simpa [okPath] using hk)).mpr ⟨.list ((cs.drop n).take es₂.length), ?_, ud_slice.mpr ⟨vs.map strip, n, m, _, rfl, ?_, .num, .num, by simpa using hn, ?_⟩⟩
      · refine .list (by simp only [List.length_take, List.length_drop]; omega) fun j a b => ?_
        have h3 := hi (n + j) (by omega) (by omega)
        simp only [List.getElem_take, List.getElem_drop]
        convert h3 using 1
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega), List.getElem_append_right (by simp only [List.length_take]; omega)]
        congr 1; simp only [List.length_take]; omega
      · have := ih _ (.data (isVal_data (.list _ hv)))
        simpa [strip, stripL_eq] using this
      · rw [hcs]; exact h2
  case stepExp_UPD_DOT p t fs f a e₂ _ hq hv n hn ha ih =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, okPath] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff hk).mp h
    obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp hn
    cases h1 with
    | other h => simp [known] at h
    | str hl hi =>
      rename_i ws
      have hl' : fs.length = ws.length := by simpa using hl
      have hd : Den Fresh Bi ‹Store› L ρ e₂ (ws[n]'(by omega)) := by
        have := hi n (by simpa using hn') (by omega)
        simpa [ExpField.e] using this
      have := ih _ (.data (by simp only [isData, isDataF_iff]; exact fun f hf => isVal_data (hv f hf)))
      simp only [strip, stripF_eq] at this
      refine (den_upd_iff (by simpa [okPath] using hk)).mpr ⟨_, hd, ud_dot.mpr ⟨_, fs.map stripFd, n, stripFd fs[n], this, by simp [hn'], by simpa [stripFd, ExpField.a] using ha, ?_⟩⟩
      convert h2 using 2
      refine List.ext_getElem (by simp; omega) fun j a' b => ?_
      simp only [List.length_set, List.length_map] at a'
      simp only [List.getElem_set, List.getElem_zipWith, List.getElem_map]
      split
      · rename_i hj; subst hj; simp [ExpField.a]
      · rename_i hj
        have h3 := hi j (by simpa using a') (by omega)
        rw [List.getElem_set_ne hj] at h3
        rw [h3.data_eq (isVal_data (hv _ (List.getElem_mem _)))]; rfl
  case stepExp_UPD_ctx1 p _ _ ih =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff hk).mp h
    exact (den_upd_iff hk).mpr ⟨c, h1, ud_mono h2 (fun q w h => den_acc_back ih h) fun _ _ _ h => h⟩
  case stepExp_UPD_ctx2 ih =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff (ih.2.1 hk)).mp h
    exact (den_upd_iff hk).mpr ⟨c, h1, ih.2.2 _ _ _ h2⟩
  case stepExp_UPD_ctx3 ih =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff hk).mp h
    exact (den_upd_iff hk).mpr ⟨c, ih _ h1, h2⟩
  case stepExp_EXT =>
    intro w h
    refine den_known fun hk => ?_
    exact .ext (by simpa [known] using hk) h
  case stepExp_SUB_ctx1 h ih =>
    intro w h'
    refine den_known fun hk => ?_
    simp only [known] at hk
    cases h' with
    | other h' => simp [known, core_step hk h] at h'
    | sub hD hc => exact .sub (ih _ hD) hc
  case stepExp_SUB_ctx2 h ih =>
    intro w h'
    cases h' with
    | other h' => exact .other h'
    | sub hD hc => exact .sub hD (.st₁ h hc)
  case stepExp_SUB_ctx3 h ih =>
    intro w h'
    cases h' with
    | other h' => exact .other h'
    | sub hD hc => exact .sub hD (.st₂ h hc)
  case stepExpfield_ctx1 ih => exact ⟨rfl, ih⟩
  case stepExpfield_ctx2 => exact ⟨rfl, fun _ h => h⟩
  case stepPath_THE_ctx ih =>
    refine ⟨fun e w h => ?_, by simp [okPath], fun e c w h => ?_⟩
    · cases h with
      | other h => simp [known] at h
      | the h => exact .the (ih.1 _ _ h)
    · obtain ⟨_, _, _, _, _, _, h⟩ := h; simp [Rb] at h
  case stepPath_IDX_ctx1 ih =>
    refine ⟨fun e w h => ?_, ih.2.1, fun e c w h => ?_⟩
    · cases h with
      | other h => simp [known] at h
      | idx h hi hn => exact .idx (ih.1 _ _ h) hi hn
    · obtain ⟨l, n, h1, h2, h3, h4⟩ := ud_idx.mp h
      exact ud_idx.mpr ⟨l, n, ih.1 _ _ h1, h2, h3, ih.2.2 _ _ _ h4⟩
  case stepPath_IDX_ctx2 ih =>
    refine ⟨fun e w h => ?_, id, fun e c w h => ?_⟩
    · cases h with
      | other h => simp [known] at h
      | idx h hi hn => exact .idx h (ih _ hi) hn
    · obtain ⟨l, n, h1, h2, h3, h4⟩ := ud_idx.mp h
      exact ud_idx.mpr ⟨l, n, h1, ih _ h2, h3, h4⟩
  case stepPath_SLICE_ctx1 ih =>
    refine ⟨fun e w _ => .other rfl, ih.2.1, fun e c w h => ?_⟩
    obtain ⟨l, n, m, c', rfl, h1, h2, h3, h4, h5⟩ := ud_slice.mp h
    exact ud_slice.mpr ⟨l, n, m, c', rfl, ih.1 _ _ h1, h2, h3, h4, ih.2.2 _ _ _ h5⟩
  case stepPath_SLICE_ctx2 ih =>
    refine ⟨fun e w _ => .other rfl, id, fun e c w h => ?_⟩
    obtain ⟨l, n, m, c', rfl, h1, h2, h3, h4, h5⟩ := ud_slice.mp h
    exact ud_slice.mpr ⟨l, n, m, c', rfl, h1, ih _ h2, h3, h4, h5⟩
  case stepPath_SLICE_ctx3 ih =>
    refine ⟨fun e w _ => .other rfl, id, fun e c w h => ?_⟩
    obtain ⟨l, n, m, c', rfl, h1, h2, h3, h4, h5⟩ := ud_slice.mp h
    exact ud_slice.mpr ⟨l, n, m, c', rfl, h1, h2, ih _ h3, h4, h5⟩
  case stepPath_DOT_ctx ih =>
    refine ⟨fun e w h => ?_, ih.2.1, fun e c w h => ?_⟩
    · cases h with
      | other h => simp [known] at h
      | dot h hn ha => exact .dot (ih.1 _ _ h) hn ha
    · obtain ⟨t, fs, k, f, h1, h2, h3, h4⟩ := ud_dot.mp h
      exact ud_dot.mpr ⟨t, fs, k, f, ih.1 _ _ h1, h2, h3, ih.2.2 _ _ _ h4⟩
  case stepPath_PROJ_ctx ih =>
    refine ⟨fun e w h => ?_, by simp [okPath], fun e c w h => ?_⟩
    · cases h with
      | other h => simp [known] at h
      | proj h => exact .proj (ih.1 _ _ h)
    · obtain ⟨_, _, _, _, _, _, h⟩ := h; simp [Rb] at h

/-- A reduction step adds no denotations. -/
theorem den_step (h : Holds Fresh Bi (.stepExp S e (some e'))) (hD : Den Fresh Bi S L ρ e' w) : Den Fresh Bi S L ρ e w :=
  den_stepJ h _ hD

/-! ## Substitution -/

/-- What `Den` needs of a substitution from the names `L` to the names `L'`. -/
structure SubOk (L L' : List Id) (s : Subst) : Prop where
  typ : s.typ = []
  core : ∀ x e, (x, e) ∈ s.exp → core e = true
  dom : ∀ x e, (x, e) ∈ s.exp → x ∈ L
  rng : ∀ y ∈ L', ∃ z, (z, Exp.var y) ∈ s.exp

/-- The variables before the substitution. -/
def pull (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L' : List Id) (s : Subst) (ρ' : Id → Exp → Prop) :
    Id → Exp → Prop :=
  fun x w => (∃ e, (x, e) ∈ s.exp ∧ Den Fresh Bi S L' ρ' e w) ∨ ((∀ e, (x, e) ∉ s.exp) ∧ ρ' x w)

def DenS (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L L' : List Id) (ρ' : Id → Exp → Prop) : SJ → Prop
  | .exp s e e' => SubOk L L' s →
      (core e = true → core e' = true) ∧
      ∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w
  | .path s p p' => SubOk L L' s → (okPath p = true → okPath p' = true) ∧ ∀ e e',
      (∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w) →
      (∀ w, Den Fresh Bi S L' ρ' (.acc e' p') w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') (.acc e p) w) ∧
      ∀ c w, UD Fresh Bi S L' ρ' e' p' c w → UD Fresh Bi S L (pull Fresh Bi S L' s ρ') e p c w
  | .expfield s f f' => SubOk L L' s → f'.a = f.a ∧ (isData f.e = true → isData f'.e = true) ∧
      ∀ w, Den Fresh Bi S L' ρ' f'.e w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') f.e w
  | .exppull s f f' => SubOk L L' s → f'.x = f.x ∧ (core f.e = true → core f'.e = true) ∧
      ∀ w, Den Fresh Bi S L' ρ' f'.e w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') f.e w
  | .iter s it it' => SubOk L L' s → (it' = it ∧ ∀ y n, it ≠ .sup y n) ∨ ∃ y n n', it = .sup y n ∧ it' = .sup y n' ∧
      ∀ w, Den Fresh Bi S L' ρ' n' w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') n w
  | _ => True

theorem core_subst_data (h : SubstR Fresh (.exp s e e')) (hd : isData e = true) : core e' = true :=
  core_of_data (data_subst h hd).1

theorem refreshIter_inv (h : RefreshIter Fresh it it' s) :
    s.typ = [] ∧ ((it' = it ∧ s = {} ∧ ∀ y n, it ≠ .sup y n) ∨
      ∃ y y' n, it = .sup y n ∧ it' = .sup y' n ∧ s = { exp := [(y, .var y')] }) := by
  cases it <;> simp only [RefreshIter] at h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .inl ⟨rfl, rfl, by simp⟩⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .inl ⟨rfl, rfl, by simp⟩⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .inl ⟨rfl, rfl, by simp⟩⟩
  · obtain ⟨x', ⟨_, rfl⟩, rfl⟩ := h; exact ⟨rfl, .inr ⟨_, _, _, rfl, rfl, rfl⟩⟩

theorem refreshPulls_one (h : RefreshExppulls Fresh [.mk x t e] eps' s) :
    ∃ x', eps' = [.mk x' t e] ∧ s = { exp := [(x, .var x')] } := by
  obtain ⟨ss, hl, hl', h, rfl⟩ := h
  match eps', ss, hl, hl', h with
  | [e'], [s], _, _, h =>
    obtain ⟨x', ⟨_, hs⟩, he⟩ := h 0 (by simp) (by simp) (by simp)
    simp at hs he; subst hs he
    exact ⟨x', rfl, rfl⟩

/-- The body of an iteration under the renaming of its variable. -/
theorem body_rename {s : Subst} (hb : bodyB x b = true) (hs : s.typ = [])
    (hx : ∀ e, (x, e) ∈ s.exp ↔ e = .var x') (h : SubstR Fresh (.exp s b b')) :
    bodyB x' b' = true ∧ ∀ c w, BodyR Fresh Bi S x' b' c w → BodyR Fresh Bi S x b c w := by
  have hv : ∀ r, SubstR Fresh (.exp s (.var x) r) → r = .var x' := by
    intro r h
    cases h with
    | exp_VAR_subst h _ => exact (hx _).mp h
    | exp_VAR h => exact absurd ((hx _).mpr rfl) (h _)
  cases b with
  | var y =>
    simp [bodyB] at hb; subst hb
    obtain rfl := hv _ h
    exact ⟨by simp [bodyB], fun c w h => by cases h; exact .var⟩
  | sub e t₁ t₂ =>
    cases e with
    | var y =>
      simp [bodyB] at hb; subst hb
      cases h with
      | exp_SUB h h₁ h₂ =>
        obtain rfl := hv _ h
        exact ⟨by simp [bodyB], fun c w h => by cases h with | sub hc => exact .sub (.ren₁ hs h₁ (.ren₂ hs h₂ hc))⟩
    | _ => simp [bodyB] at hb
  | _ => simp [bodyB] at hb

theorem iterVars_mem {x : Id} (it : Iter) : x ∈ iterVars it [.mk x t e] := by
  cases it <;> simp [iterVars, ExpPull.x]

theorem den_iter_sub {it' : Iter} (hk : known L (.iter b it [.mk x t e]) = true) (hL : x' ∉ L')
    (hb : bodyB x' b' = true) (hc : core e' = true)
    (h1 : ∀ c w, BodyR Fresh Bi S x' b' c w → BodyR Fresh Bi S x b c w)
    (h2 : ∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L ρ e w)
    (h3 : (it' = it ∧ ∀ y n, it ≠ .sup y n) ∨ ∃ y y' n n', it = .sup y n ∧ it' = .sup y' n' ∧ y' ≠ x' ∧
      ∀ w, Den Fresh Bi S L' ρ' n' w → Den Fresh Bi S L ρ n w)
    (h : Den Fresh Bi S L' ρ' (.iter b' it' [.mk x' t' e']) w) : Den Fresh Bi S L ρ (.iter b it [.mk x t e]) w := by
  cases h with
  | other hk' =>
    have : supNe x' it' = true := by
      rcases h3 with ⟨rfl, hn⟩ | ⟨_, _, _, _, rfl, rfl, hn, _⟩
      · cases it' <;> first | rfl | exact absurd rfl (hn _ _)
      · simpa [supNe] using hn
    simp [known, hb, hc, hL, this] at hk'
  | quest0 h =>
    rcases h3 with ⟨rfl, hn⟩ | ⟨_, _, _, _, rfl, h', hn, _⟩
    · exact .quest0 (h2 _ h)
    · cases h'
  | quest1 h hb =>
    rcases h3 with ⟨rfl, hn⟩ | ⟨_, _, _, _, rfl, h', hn, _⟩
    · exact .quest1 (h2 _ h) (h1 _ _ hb)
    · cases h'
  | star hi h hl hb =>
    rcases h3 with ⟨rfl, hn⟩ | ⟨_, _, _, _, rfl, rfl, hn, _⟩
    · exact .star hi (h2 _ h) hl fun i a b => h1 _ _ (hb i a b)
    · simp at hi
  | sup hn' h hl hb =>
    rcases h3 with ⟨rfl, hn⟩ | ⟨_, _, _, _, rfl, h', hn, h4⟩
    · exact absurd rfl (hn _ _)
    · cases h'; exact .sup (h4 _ hn') (h2 _ h) hl fun i a b => h1 _ _ (hb i a b)

theorem den_all2 {es es' ws : List Exp} (hl : es.length = es'.length)
    (h : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), ∀ w, Den Fresh Bi S L' ρ' es'[i] w → Den Fresh Bi S L ρ es[i] w)
    (hw : es'.length = ws.length) (hi : ∀ i (h₁ : i < es'.length) (h₂ : i < ws.length), Den Fresh Bi S L' ρ' es'[i] ws[i]) :
    es.length = ws.length ∧ ∀ i (h₁ : i < es.length) (h₂ : i < ws.length), Den Fresh Bi S L ρ es[i] ws[i] :=
  ⟨hl.trans hw, fun i h₁ h₂ => h i h₁ (by omega) _ (hi i (by omega) h₂)⟩

set_option maxHeartbeats 1000000 in
theorem den_substS {j : SJ} (h : SubstR Fresh j) : DenS Fresh Bi S L L' ρ' j := by
  induction h
  all_goals try exact trivial
  all_goals simp only [DenS] at *
  case exp_VAR_subst h _ => intro hs; exact ⟨fun _ => hs.core _ _ h, fun w hD => .var (.inl ⟨_, h, hD⟩)⟩
  case exp_VAR h =>
    intro hs
    refine ⟨id, fun w hD => ?_⟩
    cases hD with
    | other h => simp [known] at h
    | var hD => exact .var (.inr ⟨h, hD⟩)
  case exp_num => intro _; exact ⟨id, fun w h => by obtain rfl := h.data_eq rfl; exact .num⟩
  case exp_BOOL => intro _; exact ⟨id, fun w h => by obtain rfl := h.data_eq rfl; exact .bool⟩
  case exp_TEXT => intro _; exact ⟨id, fun w h => by obtain rfl := h.data_eq rfl; exact .text⟩
  case exp_BIN ih₁ ih₂ =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | binNum h₁ h₂ h => exact .binNum ((ih₁ hs).2 _ h₁) ((ih₂ hs).2 _ h₂) h
    | binBool h₁ h₂ => exact .binBool ((ih₁ hs).2 _ h₁) ((ih₂ hs).2 _ h₂)
  case exp_CMP ih₁ ih₂ =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | eq h₁ h₂ h => exact .eq ((ih₁ hs).2 _ h₁) ((ih₂ hs).2 _ h₂) h
    | ne h₁ h₂ h => exact .ne ((ih₁ hs).2 _ h₁) ((ih₂ hs).2 _ h₂) h
    | cmpNum h₁ h₂ h => exact .cmpNum ((ih₁ hs).2 _ h₁) ((ih₂ hs).2 _ h₂) h
  case exp_TUP hl h ih =>
    intro hs
    refine ⟨fun hc => core_subst_data (.exp_TUP hl h) (by simpa [core] using hc), fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | tup hw hi =>
      obtain ⟨h1, h2⟩ := den_all2 hl (fun i h₁ h₂ => (ih i h₁ h₂ hs).2) hw hi
      exact .tup h1 h2
  case exp_LIST hl h ih =>
    intro hs
    refine ⟨fun hc => core_subst_data (.exp_LIST hl h) (by simpa [core] using hc), fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | list hw hi =>
      obtain ⟨h1, h2⟩ := den_all2 hl (fun i h₁ h₂ => (ih i h₁ h₂ hs).2) hw hi
      exact .list h1 h2
  case exp_INJ h₁ h₂ ho h₃ _ ih _ =>
    intro hs
    refine ⟨fun hc => core_of_data (by
      simp only [core, isData] at hc ⊢; exact (data_subst h₂ hc).1), fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | inj h => exact .inj ((ih hs).2 _ h)
  case exp_OPT ho h ih =>
    intro hs
    refine ⟨fun hc => core_subst_data (.exp_OPT ho h) (by simpa [core] using hc), fun w h' => ?_⟩
    cases h' with
    | other h => simp [known] at h
    | none =>
      obtain rfl := Option.not_isSome_iff_eq_none.mp (by rw [ho]; simp)
      exact .none
    | some h' =>
      obtain ⟨e, rfl⟩ := Option.isSome_iff_exists.mp (ho.trans rfl)
      exact .some ((ih _ _ rfl rfl hs).2 _ h')
  case exp_STR h₁ hl h₂ _ ih =>
    intro hs
    refine ⟨fun hc => core_subst_data (.exp_STR h₁ hl h₂) (by simpa [core, isData] using hc), fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | @str ws _ _ hw hi =>
      rename_i efs efs' _
      have : List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none) efs' ws =
          List.zipWith (fun f w => .mk f.a w none) efs ws := by
        refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
        simp at h₁ h₂
        simp only [List.getElem_zipWith]
        rw [(ih i (by omega) (by omega) hs).1]
      rw [this]
      exact .str (hl.trans hw) fun i h₁ h₂ => (ih i h₁ (by omega) hs).2.2 _ (hi i (by omega) h₂)
  case expfield ih _ =>
    intro hs
    exact ⟨rfl, fun hd => (data_subst ‹_› hd).1, (ih hs).2⟩
  case exp_SEL ih =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | sel h hn => exact .sel ((ih hs).2 _ h) hn
  case exp_LEN ih =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | len h => exact .len ((ih hs).2 _ h)
  case exp_CAT ih₁ ih₂ =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | cat h₁ h₂ h => exact .cat ((ih₁ hs).2 _ h₁) ((ih₂ hs).2 _ h₂) h
  case exp_ACC ih₁ ih₂ => intro hs; exact ⟨by simp [core, isData], ((ih₂ hs).2 _ _ (ih₁ hs).2).1⟩
  case exp_UPD ih₁ ih₂ ih₃ =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => den_known fun hk => ?_⟩
    simp only [known] at hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff ((ih₂ hs).1 hk)).mp h
    exact (den_upd_iff hk).mpr ⟨c, (ih₃ hs).2 _ h1, ((ih₂ hs).2 _ _ (ih₁ hs).2).2 _ _ h2⟩
  case exp_EXT ih₁ ih₂ ih₃ =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => den_known fun hk => ?_⟩
    simp only [known] at hk
    have hk' := (ih₂ hs).1 hk
    obtain ⟨c, h1, h2⟩ := (den_upd_iff hk').mp ((den_ext_iff hk').mp h)
    refine (den_ext_iff hk).mpr ((den_upd_iff hk).mpr ⟨c, ?_, ((ih₂ hs).2 _ _ (ih₁ hs).2).2 _ _ h2⟩)
    cases h1 with
    | other h => simp [known] at h
    | cat h3 h4 h5 => exact .cat (((ih₂ hs).2 _ _ (ih₁ hs).2).1 _ h3) ((ih₃ hs).2 _ h4) h5
  case exp_SUB h₁ h₂ ih _ _ =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => ?_⟩
    refine den_known fun hk => ?_
    simp only [known] at hk
    cases h with
    | other h => simp [known, (ih hs).1 hk] at h
    | sub hD hc => exact .sub ((ih hs).2 _ hD) (.ren₁ hs.typ h₁ (.ren₂ hs.typ h₂ hc))
  case exp_ITER s'' _ _ _ _ _ _ h₁ h₂ hd hc h₃ h₄ hl h₅ _ ihI ihP =>
    intro hs
    refine ⟨by simp [core, isData], fun w h => ?_⟩
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hL, hb, hx, hco⟩ := iter_shape hk
    obtain ⟨x', rfl, rfl⟩ := refreshPulls_one h₂
    obtain ⟨ht', h₁⟩ := refreshIter_inv h₁
    rename_i eps₂ _ _
    obtain ⟨ep, rfl⟩ : ∃ ep, eps₂ = [ep] := by
      match eps₂, hl with
      | [ep], _ => exact ⟨ep, rfl⟩
      | [], h => simp at h
      | _ :: _ :: _, h => simp at h
    have hp := ihP 0 (by simp) (by simp) hs
    obtain ⟨x'', t'', e''⟩ := ep
    simp only [List.getElem_cons_zero, ExpPull.x, ExpPull.e] at hp
    obtain ⟨rfl, hp1, hp2⟩ := hp
    have hsx : ∀ e, (x, e) ∉ (‹Subst› : Subst).exp := fun e h => hL (hs.dom _ _ h)
    have hI := ihI hs
    obtain ⟨hb', hB⟩ : bodyB x'' _ = true ∧ ∀ c w, BodyR Fresh Bi S x'' _ c w → BodyR Fresh Bi S x _ c w := by
      refine body_rename hb ?_ ?_ h₃
      · show _ ++ _ ++ _ = _
        rw [hs.typ, ht']; rfl
      · intro e
        show (x, e) ∈ _ ++ _ ++ _ ↔ _
        rcases h₁ with ⟨_, rfl, _⟩ | ⟨y, y', n, rfl, _, rfl⟩
        · simp [hsx]
        · simp only [supNe, bne_iff_ne, ne_eq] at hx
          simp [hsx, Ne.symm hx]
    have hL' : x'' ∉ L' := fun h => by
      obtain ⟨z, hz⟩ := hs.rng _ h
      exact hc x'' (iterVars_mem _) z hz
    refine den_iter_sub hk hL' hb' (hp1 hco) hB hp2 ?_ h
    rcases h₁ with ⟨rfl, _, hn⟩ | ⟨y, y', n, rfl, rfl, _⟩
    · rcases hI with ⟨rfl, _⟩ | ⟨_, _, _, h, _⟩
      · exact .inl ⟨rfl, hn⟩
      · exact absurd h (hn _ _)
    · rcases hI with ⟨_, h⟩ | ⟨y₁, n₁, n', hq, rfl, h'⟩
      · exact absurd rfl (h _ _)
      · obtain ⟨rfl, rfl⟩ : y' = y₁ ∧ n = n₁ := by simpa using hq
        refine .inr ⟨_, _, n, n', rfl, rfl, ?_, h'⟩
        simp only [iterVars, ExpPull.x, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hd
        exact hd.1
  case exppull ih => intro hs; exact ⟨rfl, ih hs⟩
  case iter_QUEST => intro _; exact .inl ⟨trivial, by simp⟩
  case iter_STAR => intro _; exact .inl ⟨trivial, by simp⟩
  case iter_PLUS => intro _; exact .inl ⟨trivial, by simp⟩
  case iter_SUP ih => intro hs; exact .inr ⟨_, _, _, rfl, rfl, (ih hs).2⟩
  case path_ROOT =>
    intro hs
    refine ⟨id, fun e e' h => ⟨fun w h' => ?_, fun c w h' => ud_root.mpr (ud_root.mp h')⟩⟩
    cases h' with
    | other h => simp [known] at h
    | root h' => exact .root (h _ h')
  case path_THE ih =>
    intro hs
    refine ⟨by simp [okPath], fun e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | the h' => exact .the (((ih hs).2 _ _ h).1 _ h')
    · obtain ⟨_, _, _, _, _, _, h⟩ := h'; simp [Rb] at h
  case path_IDX ih₁ ih₂ =>
    intro hs
    refine ⟨(ih₁ hs).1, fun e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | idx h' hi hn => exact .idx (((ih₁ hs).2 _ _ h).1 _ h') ((ih₂ hs).2 _ hi) hn
    · obtain ⟨l, n, h1, h2, h3, h4⟩ := ud_idx.mp h'
      exact ud_idx.mpr ⟨l, n, ((ih₁ hs).2 _ _ h).1 _ h1, (ih₂ hs).2 _ h2, h3, ((ih₁ hs).2 _ _ h).2 _ _ h4⟩
  case path_SLICE ih₁ ih₂ ih₃ =>
    intro hs
    refine ⟨(ih₁ hs).1, fun e e' h => ⟨fun w h' => .other rfl, fun c w h' => ?_⟩⟩
    obtain ⟨l, n, m, c', rfl, h1, h2, h3, h4, h5⟩ := ud_slice.mp h'
    exact ud_slice.mpr ⟨l, n, m, c', rfl, ((ih₁ hs).2 _ _ h).1 _ h1, (ih₂ hs).2 _ h2, (ih₃ hs).2 _ h3, h4, ((ih₁ hs).2 _ _ h).2 _ _ h5⟩
  case path_DOT ih =>
    intro hs
    refine ⟨(ih hs).1, fun e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | dot h' hn ha => exact .dot (((ih hs).2 _ _ h).1 _ h') hn ha
    · obtain ⟨t, fs, k, f, h1, h2, h3, h4⟩ := ud_dot.mp h'
      exact ud_dot.mpr ⟨t, fs, k, f, ((ih hs).2 _ _ h).1 _ h1, h2, h3, ((ih hs).2 _ _ h).2 _ _ h4⟩
  case path_PROJ ih =>
    intro hs
    refine ⟨by simp [okPath], fun e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | proj h' => exact .proj (((ih hs).2 _ _ h).1 _ h')
    · obtain ⟨_, _, _, _, _, _, h⟩ := h'; simp [Rb] at h
  all_goals intro _; exact ⟨by simp [core, isData], fun w _ => .other rfl⟩

/-- A denotation of the instance is a denotation of the pattern. -/
theorem den_subst (h : SubstR Fresh (.exp s e e')) (hs : SubOk L L' s) (hD : Den Fresh Bi S L' ρ' e' w) :
    Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w := (den_substS h hs).2 _ hD

theorem Den.mono (h : Den Fresh Bi S L ρ e w) (hρ : ∀ x w, ρ x w → ρ' x w) : Den Fresh Bi S L ρ' e w := by
  induction h with
  | other h => exact .other h
  | num => exact .num
  | bool => exact .bool
  | text => exact .text
  | var h => exact .var (hρ _ _ h)
  | tup hl _ ih => exact .tup hl ih
  | list hl _ ih => exact .list hl ih
  | none => exact .none
  | some _ ih => exact .some ih
  | inj _ ih => exact .inj ih
  | str hl _ ih => exact .str hl ih
  | cat _ _ h ih₁ ih₂ => exact .cat ih₁ ih₂ h
  | eq _ _ h ih₁ ih₂ => exact .eq ih₁ ih₂ h
  | ne _ _ h ih₁ ih₂ => exact .ne ih₁ ih₂ h
  | cmpNum _ _ h ih₁ ih₂ => exact .cmpNum ih₁ ih₂ h
  | binNum _ _ h ih₁ ih₂ => exact .binNum ih₁ ih₂ h
  | binBool _ _ ih₁ ih₂ => exact .binBool ih₁ ih₂
  | len _ ih => exact .len ih
  | sel _ h ih => exact .sel ih h
  | root _ ih => exact .root ih
  | the _ ih => exact .the ih
  | idx _ _ h ih₁ ih₂ => exact .idx ih₁ ih₂ h
  | dot _ h h' ih => exact .dot ih h h'
  | proj _ ih => exact .proj ih
  | sub _ h ih => exact .sub ih h
  | quest0 _ ih => exact .quest0 ih
  | quest1 _ h ih => exact .quest1 ih h
  | star hi _ hl hb ih => exact .star hi ih hl hb
  | sup _ _ hl hb ih₁ ih₂ => exact .sup ih₁ ih₂ hl hb
  | upd hp _ hl hl' _ _ hr ih₂ ih ihi => exact .upd hp ih₂ hl hl' ih ihi hr
  | ext hp _ ih => exact .ext hp ih

/-- A value reached by reduction is a denotation. -/
theorem den_reduce {j : J} (h : Holds Fresh Bi j) : ∀ e v, j = .reduceExp S e (some v) →
    Den Fresh Bi S L ρ v w → Den Fresh Bi S L ρ e w := by
  induction h with
  | reduceExp_refl => intro e v h hD; cases h; exact hD
  | reduceExp_step h₁ _ _ ih => intro e v h hD; cases h; exact den_step h₁ (ih _ _ rfl hD)
  | _ => intro _ _ h; cases h

/-- A premise that holds denotes `true`. -/
theorem den_evalTrue (h : EvalTrue Fresh Bi S e) : Den Fresh Bi S [] (fun _ _ => False) e (.bool true) := by
  induction h with
  | tt => exact .bool
  | step h _ ih => exact den_step h ih
  | ren h _ ih =>
    refine (den_subst h ⟨rfl, by simp, by simp, by simp⟩ ih).mono ?_
    rintro x w (⟨e, h, _⟩ | ⟨_, h⟩)
    · simp at h
    · exact h

end

end RelEv
