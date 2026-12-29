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

mutual
/-- Data, in which variables may occur. -/
def core : Exp → Bool
  | .var _ | .num _ | .bool _ | .text _ | .opt none => true
  | .tup es | .list es => coreL es
  | .inj _ _ e _ | .opt (some e) => core e
  | .str _ fs => coreF fs
  | _ => false
def coreL : List Exp → Bool
  | [] => true
  | e :: es => core e && coreL es
def coreF : List ExpField → Bool
  | [] => true
  | .mk _ e _ :: fs => core e && coreF fs
end

theorem coreL_iff : ∀ {es : List Exp}, coreL es = true ↔ ∀ e ∈ es, core e = true
  | [] => by simp [coreL]
  | e :: es => by simp [coreL, coreL_iff]

theorem coreF_iff : ∀ {fs : List ExpField}, coreF fs = true ↔ ∀ f ∈ fs, core f.e = true
  | [] => by simp [coreF]
  | .mk a e q :: fs => by simp [coreF, coreF_iff, ExpField.e]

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
    .len _ | .sel .. | .bin .. | .cvt .. | .call .. | .match_ .. | .un (.num _) _ => true
  | .acc _ (.slice ..) => false
  | .acc .. => true
  | .upd _ p _ | .ext _ p _ => okPath p
  | .sub e _ _ => core e
  | .iter b it [.mk x _ e] => bodyB x b && supNe x it && core e
  | _ => false

theorem known_un {L L' : List Id} {op : Unop} {e e' : Exp} : known L (.un op e) = known L' (.un op e') := by cases op <;> rfl

def CatW : Exp → Exp → Exp → Prop
  | .list a, .list b, w => w = .list (a ++ b)
  | .opt a, .opt b, w => (b = none ∧ w = .opt a) ∨ (a = none ∧ w = .opt b)
  | .str .., .str .., w => ∃ t fs, w = .str t fs
  | _, _, _ => False

section
variable (Fresh : Id → Prop) (Bi : Builtins) (S : Store)

inductive Den : List Id → (Id → Exp → Prop) → Exp → Exp → Prop
  | other (h : known L e = false) : Den L ρ e w
  | num : Den L ρ (.num n) (.num n)
  | bool : Den L ρ (.bool b) (.bool b)
  | text : Den L ρ (.text t) (.text t)
  | var (h : ρ x w) : Den L ρ (.var x) w
  | tup (hl : es.length = ws.length) (h : ∀ i (h₁ : i < es.length) (h₂ : i < ws.length), Den L ρ es[i] ws[i]) :
      Den L ρ (.tup es) (.tup ws)
  | list (hl : es.length = ws.length) (h : ∀ i (h₁ : i < es.length) (h₂ : i < ws.length), Den L ρ es[i] ws[i]) :
      Den L ρ (.list es) (.list ws)
  | none : Den L ρ (.opt none) (.opt none)
  | some (h : Den L ρ e w) : Den L ρ (.opt (some e)) (.opt (some w))
  | inj (h : Den L ρ e w) : Den L ρ (.inj t m e qp) (.inj dT m w none)
  | str {efs : List ExpField} (hl : efs.length = ws.length)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < ws.length), Den L ρ efs[i].e ws[i]) :
      Den L ρ (.str t efs) (.str dT (List.zipWith (fun f w => .mk f.a w none) efs ws))
  | cat (h₁ : Den L ρ e₁ w₁) (h₂ : Den L ρ e₂ w₂) (h : CatW w₁ w₂ w) : Den L ρ (.cat e₁ e₂) w
  | eq (h₁ : Den L ρ e₁ w₁) (h₂ : Den L ρ e₂ w₂) (h : b = true ↔ w₁ = w₂) : Den L ρ (.cmp (.poly .eq) e₁ e₂) (.bool b)
  | ne (h₁ : Den L ρ e₁ w₁) (h₂ : Den L ρ e₂ w₂) (h : b = true ↔ w₁ ≠ w₂) : Den L ρ (.cmp (.poly .ne) e₁ e₂) (.bool b)
  | cmpNum (h₁ : Den L ρ e₁ (.num n₁)) (h₂ : Den L ρ e₂ (.num n₂)) (h : numcmp op n₁ n₂ = some b) :
      Den L ρ (.cmp (.num op) e₁ e₂) (.bool b)
  | binNum (h₁ : Den L ρ e₁ (.num n₁)) (h₂ : Den L ρ e₂ (.num n₂)) (h : numbin op n₁ n₂ = some n) :
      Den L ρ (.bin (.num op) e₁ e₂) (.num n)
  | binBool (h₁ : Den L ρ e₁ (.bool b₁)) (h₂ : Den L ρ e₂ (.bool b₂)) :
      Den L ρ (.bin (.bool op) e₁ e₂) (.bool (boolbin op b₁ b₂))
  | len (h : Den L ρ e (.list ws)) : Den L ρ (.len e) (.num (.nat ws.length))
  | cvt (h : Den L ρ e (.num n)) (h' : numcvt nt₂ n = some n') : Den L ρ (.cvt e nt₁ nt₂) (.num n')
  | un (h : Den L ρ e (.num n)) (h' : numun op n = some n') : Den L ρ (.un (.num op) e) (.num n')
  | sel {n : ℕ} (h : Den L ρ e (.tup ws)) (hn : ws[n]? = some w) : Den L ρ (.sel e n) w
  | root (h : Den L ρ e w) : Den L ρ (.acc e .root) w
  | the (h : Den L ρ (.acc e p) (.opt (some w))) : Den L ρ (.acc e (.the p)) w
  | idx {n : ℕ} (h : Den L ρ (.acc e p) (.list ws)) (hi : Den L ρ i (.num (.nat n))) (hn : ws[n]? = some w) :
      Den L ρ (.acc e (.idx p i)) w
  | dot {f : ExpField} {fs : List ExpField} {n : ℕ} (h : Den L ρ (.acc e p) (.str dT fs)) (hn : fs[n]? = some f) (ha : f.a = a) :
      Den L ρ (.acc e (.dot p a)) f.e
  | proj (h : Den L ρ (.acc e p) (.inj dT m w none)) : Den L ρ (.acc e (.proj p m)) w
  | sub (h : Den L ρ e c) (hc : Co Fresh Bi S t₁ t₂ c w) : Den L ρ (.sub e t₁ t₂) w
  | quest0 (h : Den L ρ e (.opt none)) : Den L ρ (.iter b .quest [.mk x t e]) (.opt none)
  | quest1 (h : Den L ρ e (.opt (some c))) (hb : BodyR Fresh Bi S x b c w) :
      Den L ρ (.iter b .quest [.mk x t e]) (.opt (some w))
  | star (hi : it = .star ∨ it = .plus) (h : Den L ρ e (.list cs)) (hl : cs.length = ws.length)
      (hb : ∀ i (h₁ : i < cs.length) (h₂ : i < ws.length), BodyR Fresh Bi S x b cs[i] ws[i]) :
      Den L ρ (.iter b it [.mk x t e]) (.list ws)
  | sup (hn : Den L ρ n (.num (.nat cs.length))) (h : Den L ρ e (.list cs)) (hl : cs.length = ws.length)
      (hb : ∀ i (h₁ : i < cs.length) (h₂ : i < ws.length), BodyR Fresh Bi S x b cs[i] ws[i]) :
      Den L ρ (.iter b (.sup y n) [.mk x t e]) (.list ws)
  | upd (hp : okPath p = true) (h₂ : Den L ρ e₂ c) (hl : ws.length = (prefs p).length) (hl' : ns.length = (idxs p).length)
      (h : ∀ i (h₁ : i < (prefs p).length) (h₂ : i < ws.length), Den L ρ (.acc e₁ (prefs p)[i]) ws[i])
      (hi : ∀ i (h₁ : i < (idxs p).length) (h₂ : i < ns.length), Den L ρ (idxs p)[i] (.num (.nat ns[i])))
      (hr : Rb p ws ns c w) : Den L ρ (.upd e₁ p e₂) w
  | ext (hp : okPath p = true) (h : Den L ρ (.upd e₁ p (.cat (.acc e₁ p) e₂)) w) : Den L ρ (.ext e₁ p e₂) w
  /- A call: the arguments denote values, and the clauses of the definition give `w` for them. -/
  | call {as vs : List Arg} (hl : as.length = vs.length)
      (ha : ∀ i (h₁ : i < as.length) (h₂ : i < vs.length) e v, as[i] = .exp e → vs[i] = .exp v → Den L ρ e (strip v))
      (hd : ∀ v, Arg.exp v ∈ vs → IsVal v)
      (hv : ∀ i (h₁ : i < as.length) (h₂ : i < vs.length), (∃ e, as[i] = .exp e) → ∃ v, vs[i] = .exp v)
      (hx : lookupFun S x = some ⟨ps, t, cls⟩) (h : Den L' ρ' (.match_ vs cls) w) : Den L ρ (.call x as) w
  | callB {as vs : List Arg} (hl : as.length = vs.length)
      (ha : ∀ i (h₁ : i < as.length) (h₂ : i < vs.length) e v, as[i] = .exp e → vs[i] = .exp v → Den L ρ e (strip v))
      (hd : ∀ v, Arg.exp v ∈ vs → IsVal v)
      (hv : ∀ i (h₁ : i < as.length) (h₂ : i < vs.length), (∃ e, as[i] = .exp e) → ∃ v, vs[i] = .exp v)
      (hx : lookupFun S x = some ⟨ps, t, []⟩) (hb : Bi x vs r) (hr : IsVal r) : Den L ρ (.call x as) (strip r)
  | mt (h : Holds Fresh Bi (.stepExp S (.match_ as cls) (some e'))) (h' : Den L' ρ' e' w) : Den L ρ (.match_ as cls) w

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
    | @str _ _ _ _ efs hl hi =>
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

theorem core_of_dataN : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → isData e = true → core e = true := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e h hd
    cases e with
    | tup es | list es =>
      simp only [isData, isDataL_iff] at hd; simp only [core, coreL_iff]
      intro e he; have := List.sizeOf_lt_of_mem he; simp at h; exact ih e (by omega) (hd e he)
    | inj t m e q => simp at h; simp only [core]; exact ih e (by omega) (by simpa [isData] using hd)
    | opt o => cases o with
      | none => rfl
      | some e => simp at h; simp only [core]; exact ih e (by omega) (by simpa [isData] using hd)
    | str t fs =>
      simp only [isData, isDataF_iff] at hd; simp only [core, coreF_iff]
      intro f hf; have := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at h; exact ih _ (by omega) (hd f hf)
    | num | bool | text => rfl
    | _ => simp [isData] at hd

theorem core_of_data (h : isData e = true) : core e = true := core_of_dataN _ e le_rfl h

theorem core_stepN : ∀ (n : ℕ) (e e' : Exp), sizeOf e ≤ n → core e = true → Holds Fresh Bi (.stepExp S e (some e')) → core e' = true := by
  intro n
  induction n with
  | zero => intro e _ h; cases e <;> simp at h
  | succ n ih =>
    intro e e' hn hc h
    cases e with
    | var | num | bool | text => cases h
    | tup es =>
      simp only [core, coreL_iff] at hc
      cases h with
      | stepExp_TUP_ctx hg h =>
        have hm := List.mem_of_getElem? hg
        have := List.sizeOf_lt_of_mem hm; simp at hn
        simp only [core, coreL_iff]
        intro e he
        rcases List.mem_or_eq_of_mem_set he with he | rfl
        exacts [hc e he, ih _ _ (by omega) (hc _ hm) h]
    | list es =>
      simp only [core, coreL_iff] at hc
      cases h with
      | stepExp_LIST_ctx hg h =>
        have hm := List.mem_of_getElem? hg
        have := List.sizeOf_lt_of_mem hm; simp at hn
        simp only [core, coreL_iff]
        intro e he
        rcases List.mem_or_eq_of_mem_set he with he | rfl
        exacts [hc e he, ih _ _ (by omega) (hc _ hm) h]
    | inj t m e q =>
      simp only [core] at hc; simp at hn
      cases h with
      | stepExp_INJ | stepExp_INJ_ctx1 | stepExp_INJ_ctx3 => simpa only [core] using hc
      | stepExp_INJ_ctx2 h => simp only [core]; exact ih _ _ (by omega) hc h
    | opt o =>
      cases h with
      | stepExp_OPT_ctx h => simp only [core] at hc ⊢; simp at hn; exact ih _ _ (by omega) hc h
    | str t fs =>
      simp only [core, coreF_iff] at hc
      cases h with
      | stepExp_STR =>
        simp only [core, coreF_iff]
        intro f hf; obtain ⟨g, hg, b, rfl⟩ := mem_zipWith_left hf; exact hc g hg
      | stepExp_STR_ctx1 => simpa only [core, coreF_iff] using hc
      | stepExp_STR_ctx2 hg h =>
        have hm := List.mem_of_getElem? hg
        have h2 := List.sizeOf_lt_of_mem hm; simp at hn
        simp only [core, coreF_iff]
        intro f hf
        rcases List.mem_or_eq_of_mem_set hf with hf | rfl
        · exact hc f hf
        · have h1 := hc _ hm
          cases h with
          | stepExpfield_ctx1 h => simp at h2; simp only [ExpField.e] at h1 ⊢; exact ih _ _ (by omega) h1 h
          | stepExpfield_ctx2 => exact h1
    | _ => simp [core] at hc

theorem core_step (hc : core e = true) (h : Holds Fresh Bi (.stepExp S e (some e'))) : core e' = true := core_stepN _ e e' le_rfl hc h

/-- The instance of a body for `d`. -/
theorem body_subst {s : Subst} {r : Exp} (hb : bodyB x b = true) (hs : s.typ = []) (hm : (x, d) ∈ s.exp)
    (hu : ∀ d', (x, d') ∈ s.exp → d' = d) (h : SubstR Fresh (.exp s b r)) (hd : core d = true)
    (hr : Den Fresh Bi S L ρ r w) : ∃ c, Den Fresh Bi S L ρ d c ∧ BodyR Fresh Bi S x b c w := by
  have hv : ∀ r, SubstR Fresh (.exp s (.var x) r) → r = d := by
    intro r h
    cases h with
    | exp_VAR_subst h _ => exact hu _ h
    | exp_VAR h => exact absurd hm (h _)
  cases b with
  | var y =>
    simp [bodyB] at hb; subst hb
    obtain rfl := hv _ h
    exact ⟨w, hr, .var⟩
  | sub e t₁ t₂ =>
    cases e with
    | var y =>
      simp [bodyB] at hb; subst hb
      cases h with
      | exp_SUB h h₁ h₂ =>
        obtain rfl := hv _ h
        cases hr with
        | other hk => simp [known, hd] at hk
        | sub hD hc => exact ⟨_, hD, .sub (.ren₁ hs h₁ (.ren₂ hs h₂ hc))⟩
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
  | .stepArg S (.exp e) (some a) => ∃ e', a = .exp e' ∧ ∀ w, Den Fresh Bi S L ρ e' w → Den Fresh Bi S L ρ e w
  | .stepPath S p (some p') => (∀ e w, Den Fresh Bi S L ρ (.acc e p') w → Den Fresh Bi S L ρ (.acc e p) w) ∧
      (okPath p = true → okPath p' = true) ∧ ∀ e c w, UD Fresh Bi S L ρ e p' c w → UD Fresh Bi S L ρ e p c w
  | .stepExpfield S f (some f') => f'.a = f.a ∧ ∀ w, Den Fresh Bi S L ρ f'.e w → Den Fresh Bi S L ρ f.e w
  | .stepExppull S f (some f') => f'.x = f.x ∧ (core f.e = true → core f'.e = true) ∧
      ∀ w, Den Fresh Bi S L ρ f'.e w → Den Fresh Bi S L ρ f.e w
  | .stepIter S it (some it') => ∃ y n n', it = .sup y n ∧ it' = .sup y n' ∧
      ∀ w, Den Fresh Bi S L ρ n' w → Den Fresh Bi S L ρ n w
  | _ => True

theorem choose_list' {β : Type} {n : ℕ} {P : ℕ → β → Prop} (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List β, ys.length = n ∧ ∀ i (hi : i < ys.length), P i ys[i] := by
  classical
  exact ⟨List.ofFn fun i : Fin n => Classical.choose (h i i.2), by simp, fun i hi => by
    simp only [List.getElem_ofFn]; exact Classical.choose_spec (h i (by simpa using hi))⟩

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

theorem den_sub_inv (h : Den Fresh Bi S L ρ (.sub e t₁ t₂) w) (hd : core e = true) :
    ∃ c, Den Fresh Bi S L ρ e c ∧ Co Fresh Bi S t₁ t₂ c w := by
  cases h with
  | other hk => simp [known, hd] at hk
  | sub hD hc => exact ⟨_, hD, hc⟩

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
    ∃ x t e, eps = [.mk x t e] ∧ bodyB x b = true ∧ supNe x it = true ∧ core e = true := by
  match eps, h with
  | [.mk x t e], h =>
    simp only [known, Bool.and_eq_true] at h
    exact ⟨x, t, e, rfl, h.1.1, h.1.2, h.2⟩
  | [], h => simp [known] at h
  | _ :: _ :: _, h => simp [known] at h

theorem known_any (L L' : List Id) (e : Exp) : known L e = known L' e := by
  cases e with
  | acc e p => cases p <;> rfl
  | iter b it eps => match eps with | [] => rfl | [.mk _ _ _] => rfl | _ :: _ :: _ => rfl
  | _ => rfl

/-- Arguments that denote less make a call denote less. -/
theorem call_back {S : Store} {L L' : List Id} {ρ ρ' : Id → Exp → Prop} {x : Id} {as bs : List Arg} {w : Exp} (hl : as.length = bs.length)
    (h : ∀ i (h₁ : i < as.length) (h₂ : i < bs.length) e, as[i] = .exp e → ∃ e', bs[i] = .exp e' ∧ ∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L ρ e w)
    (hD : Den Fresh Bi S L' ρ' (.call x bs) w) : Den Fresh Bi S L ρ (.call x as) w := by
  have key : ∀ (vs : List Arg), bs.length = vs.length →
      (∀ i (h₁ : i < bs.length) (h₂ : i < vs.length) e v, bs[i] = .exp e → vs[i] = .exp v → Den Fresh Bi S L' ρ' e (strip v)) →
      (∀ i (h₁ : i < bs.length) (h₂ : i < vs.length), (∃ e, bs[i] = .exp e) → ∃ v, vs[i] = .exp v) →
      (∀ i (h₁ : i < as.length) (h₂ : i < vs.length) e v, as[i] = .exp e → vs[i] = .exp v → Den Fresh Bi S L ρ e (strip v)) ∧
      (∀ i (h₁ : i < as.length) (h₂ : i < vs.length), (∃ e, as[i] = .exp e) → ∃ v, vs[i] = .exp v) := by
    intro vs hl' ha hv
    refine ⟨fun i h₁ h₂ e v g1 g2 => ?_, fun i h₁ h₂ ⟨e, g1⟩ => ?_⟩
    · obtain ⟨e', g3, g4⟩ := h i h₁ (by omega) e g1
      exact g4 _ (ha i (by omega) h₂ e' v g3 g2)
    · obtain ⟨e', g3, -⟩ := h i h₁ (by omega) e g1
      exact hv i (by omega) h₂ ⟨e', g3⟩
  cases hD with
  | other h => simp [known] at h
  | call hl' ha hd hv hx h => obtain ⟨a, b⟩ := key _ hl' ha hv; exact .call (hl.trans hl') a hd b hx h
  | callB hl' ha hd hv hx hb hr => obtain ⟨a, b⟩ := key _ hl' ha hv; exact .callB (hl.trans hl') a hd b hx hb hr

set_option maxHeartbeats 1000000 in
theorem den_stepJ {j : J} (h : Holds Fresh Bi j) : DenJ Fresh Bi L ρ j := by
  induction h
  all_goals try exact trivial
  all_goals simp only [DenJ] at *
  all_goals try (intro w h; exact .other rfl)
  case stepArg_EXP_ctx ih => exact ⟨_, rfl, ih⟩
  case stepExp_CALL_apply h ha =>
    intro w hD
    refine .call (vs := _) rfl (fun i a _ e v h₁ h₂ => ?_) ha (fun i a _ h => h) h hD
    rw [h₁] at h₂; cases h₂; exact .data (isVal_data (ha e (h₁ ▸ List.getElem_mem a)))
  case stepExp_CALL_builtin h ha hb hr =>
    intro w hD
    have hv : ∀ v, Arg.exp v ∈ _ → IsVal v := fun v hv => by obtain ⟨e, h1, h2⟩ := ha _ hv; cases h1; exact h2
    rw [hD.data_eq (isVal_data hr)]
    refine .callB (vs := _) rfl (fun i a _ e v h₁ h₂ => ?_) hv (fun i a _ h => h) h hb hr
    rw [h₁] at h₂; cases h₂; exact .data (isVal_data (hv e (h₁ ▸ List.getElem_mem a)))
  case stepExp_CALL_ctx hn h ih =>
    refine fun w hD => call_back (by simp) (fun i h₁ h₂ e g1 => ?_) hD
    rw [List.getElem_set]; split
    · rename_i hin; subst hin
      obtain ⟨h₁, h₃⟩ := List.getElem?_eq_some_iff.mp hn
      rw [← h₃, g1] at ih; exact ih
    · exact ⟨e, g1, fun _ h => h⟩
  case stepExp_MATCH_match h₁ h₂ h₃ _ => exact fun w hD => .mt (.stepExp_MATCH_match h₁ h₂ h₃) hD
  case stepExp_MATCH_match_fail h₁ h₂ _ => exact fun w hD => .mt (.stepExp_MATCH_match_fail h₁ h₂) hD
  case stepExp_MATCH_guess => intro w hD; refine .mt ?_ hD; apply Holds.stepExp_MATCH_guess <;> assumption
  case stepExp_MATCH_true => exact fun w hD => .mt .stepExp_MATCH_true hD
  case stepExp_MATCH_false => exact fun w hD => .mt .stepExp_MATCH_false hD
  case stepExp_MATCH_ctx1 h₁ h₂ _ => exact fun w hD => .mt (.stepExp_MATCH_ctx1 h₁ h₂) hD
  case stepExp_MATCH_ctx2 h₁ h₂ _ => exact fun w hD => .mt (.stepExp_MATCH_ctx2 h₁ h₂) hD
  case stepIter_SUP_ctx ih => exact ⟨_, _, _, rfl, rfl, ih⟩
  case stepExppull_ctx1 => exact ⟨rfl, id, fun _ h => h⟩
  case stepExppull_ctx2 h ih => exact ⟨rfl, fun hc => core_step hc h, ih⟩
  case stepExp_BIN_BOOL => intro w h; cases h with | other h => simp [known] at h | bool => exact .binBool .bool .bool
  case stepExp_UN_NUM h => intro w h'; cases h' with | other h => simp [known] at h | num => exact .un .num h
  case stepExp_CVT_NUM_good h => intro w h'; cases h' with | other h => simp [known] at h | num => exact .cvt .num h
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
    | @list _ _ _ ws hl hi =>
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
    | @str _ _ ws _ _ hl hi =>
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
  case stepExp_STR efs qps _ _ hl' _ _ _ _ =>
    intro w h
    cases h with
    | other h => simp [known] at h
    | @str _ _ ws _ _ hl hi =>
      simp [← hl'] at hl
      have : List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none)
          (List.zipWith (fun ef qp => ExpField.mk ef.a ef.e (some (ef.qp.getD qp))) efs qps) ws =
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
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
    obtain ⟨l, rfl, he⟩ := one_all2 hl hp
    simp only [ExpPull.e] at he; subst he
    obtain ⟨hln, hcl, hcs⟩ := transpose_one ht
    simp only [core, coreL_iff] at hc
    cases h with
    | other h => simp [known] at h
    | @list _ _ _ ws hl' hi =>
      rename_i b res S
      simp only [supNe, bne_iff_ne, ne_eq] at hx
      have key : ∀ i, i < l.length → ∃ c, ∀ (h₁ : i < l.length) (h₂ : i < ws.length), Den Fresh Bi S L ρ l[i] c ∧ BodyR Fresh Bi S x b c ws[i] := by
        intro i h₁
        have h3 := hs i (by omega) (by omega)
        rw [hcs i (by omega) h₁] at h3
        obtain ⟨c, h5, h6⟩ := body_subst hb rfl (by simp [ExpPull.x]) (fun d' hd' => by
          simp [ExpPull.x, Ne.symm hx] at hd'; exact hd') h3 (hc _ (List.getElem_mem h₁)) (hi i (by omega) (by omega))
        exact ⟨c, fun _ _ => ⟨h5, h6⟩⟩
      obtain ⟨cs, h1, h2⟩ := choose_list' key
      refine .sup (cs := cs) (by simpa [h1, hln] using Den.num) (.list h1.symm fun i a b => (h2 i b (by omega) (by omega)).1) (by omega) fun i a b => (h2 i a (by omega) b).2
  case stepExp_ITER_QUEST_some hl hp ht hs =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
    obtain ⟨o, rfl, he⟩ := one_all2 hl hp
    simp only [ExpPull.e] at he; subst he
    cases o with
    | none => simp [transposeOpt] at ht
    | some d =>
      simp [transposeOpt] at ht; subst ht
      simp only [core] at hc
      cases h with
      | other h => simp [known] at h
      | some h =>
        obtain ⟨c, h5, h6⟩ := body_subst hb rfl (by simp [ExpPull.x]) (by simp [ExpPull.x]) hs hc h
        exact .quest1 (.some h5) h6
  case stepExp_ITER_QUEST_none hl hp ht =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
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
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
    exact den_iter_back hk hb rfl hc h (fun _ _ h => h) (fun _ h => h) (.inr (.inr ⟨.inr rfl, .inl rfl⟩))
  case stepExp_ITER_STAR hyp =>
    intro w h
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
    exact den_iter_back hk hb (by simpa [supNe, ExpPull.x] using hyp) hc h (fun _ _ h => h) (fun _ h => h)
      (.inr (.inr ⟨.inl rfl, .inr ⟨_, _, rfl⟩⟩))
  case stepExp_ITER_ctx1 h _ =>
    intro w h'
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
    exact den_iter_back hk (bodyB_step hb h) hx hc h' (fun _ _ => body_back hb h) (fun _ h => h) (.inl rfl)
  case stepExp_ITER_ctx2 ih =>
    intro w h'
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
    obtain ⟨y, n, n', rfl, rfl, ih⟩ := ih
    exact den_iter_back (it' := .sup y n') hk hb hx hc h' (fun _ _ h => h) (fun _ h => h) (.inr (.inl ⟨_, _, _, rfl, rfl, ih⟩))
  case stepExp_ITER_ctx3 n hn h ih =>
    intro w h'
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hb, hx, hc⟩ := iter_shape hk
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
    simp only [known, core, coreL_iff] at hk
    cases h with
    | other h => simp [known] at h
    | @tup _ _ _ ws hl hi =>
      rename_i tbs₁ ts₁ tbs₂ ts₂ S es
      have hz := zip₃_length (fun e a b => Exp.sub e a b) _ _ _ hl₃ hl₄
      rw [hz] at hl
      have key : ∀ i, i < es.length → ∃ c, ∀ (i₁ : i < es.length) (i₂ : i < ws.length) (i₃ : i < tbs₁.length) (i₄ : i < tbs₂.length), Den Fresh Bi S L ρ es[i] c ∧
          Co Fresh Bi S tbs₁[i].t tbs₂[i].t c ws[i] := by
        intro i i₁
        have := hi i (by omega) (by omega)
        rw [zip₃_getElem _ _ _ _ i _ i₁ (by omega) (by omega)] at this
        obtain ⟨c, h5, h6⟩ := den_sub_inv this (hk _ (List.getElem_mem i₁))
        exact ⟨c, fun _ _ _ _ => ⟨h5, .ren₁ rfl (h₁ i (by omega) (by omega)) (.ren₂ rfl (h₂ i (by omega) (by omega)) h6)⟩⟩
      obtain ⟨cs, k1, k2⟩ := choose_list' key
      exact .sub (.tup k1.symm fun i a b => (k2 i b a (by omega) (by omega) (by omega)).1)
        (.tup (by omega) (by omega) (by omega) fun i a b c d => (k2 i a (by omega) b c d).2)
  case stepExp_SUB_OPT eo _ _ =>
    intro w h
    refine den_known fun hk => ?_
    cases eo with
    | none => obtain rfl := h.data_eq rfl; exact .sub .none .none
    | some e =>
      simp only [known, core] at hk
      cases h with
      | other h => simp [known] at h
      | some h => obtain ⟨c, h5, h6⟩ := den_sub_inv h hk; exact .sub (.some h5) (.some h6)
  case stepExp_SUB_LIST =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core, coreL_iff] at hk
    cases h with
    | other h => simp [known] at h
    | @list _ _ _ ws hl hi =>
      rename_i S es t₁ t₂
      simp only [List.length_map] at hl
      have key : ∀ i, i < es.length → ∃ c, ∀ (i₁ : i < es.length) (i₂ : i < ws.length), Den Fresh Bi S L ρ es[i] c ∧ Co Fresh Bi S t₁ t₂ c ws[i] := by
        intro i i₁
        have := hi i (by simpa using i₁) (by omega)
        simp only [List.getElem_map] at this
        obtain ⟨c, h5, h6⟩ := den_sub_inv this (hk _ (List.getElem_mem i₁))
        exact ⟨c, fun _ _ => ⟨h5, h6⟩⟩
      obtain ⟨cs, k1, k2⟩ := choose_list' key
      exact .sub (.list k1.symm fun i a b => (k2 i b a (by omega)).1) (.list (by omega) fun i a b => (k2 i a (by omega) b).2)
  case stepExp_SUB_STR tfs₂ tfs₁' _ ats es _ _ ht₁ ht₂ hl hl' hm _ =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core, coreF_iff] at hk
    subst ht₁ ht₂
    cases h with
    | other h => simp [known] at h
    | @str _ _ ws _ _ hw hi =>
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
      have key : ∀ i, i < es.length → ∃ c, ∀ (_ : i < es.length) (_ : i < ws.length) (_ : i < tfs₁'.length) (_ : i < tfs₂.length), i < ats.length →
          Den Fresh Bi ‹Store› L ρ es[i] c ∧ Co Fresh Bi ‹Store› tfs₁'[i].tp.t tfs₂[i].tp.t c ws[i] := by
        intro i i₁
        by_cases i₅ : i < ats.length
        · have := hi i (by omega) (by omega)
          rw [zip₃_getElem _ _ _ _ i _ (by omega) (by omega) (by omega)] at this
          have hm : ExpField.mk ats[i] es[i] (some trueqpr) ∈ fieldsT ats es := by
            have : (fieldsT ats es)[i]'(by simp [fieldsT]; omega) = ExpField.mk ats[i] es[i] (some trueqpr) := by simp [fieldsT]
            rw [← this]; exact List.getElem_mem _
          obtain ⟨c, h5, h6⟩ := den_sub_inv this (hk _ hm)
          exact ⟨c, fun _ _ _ _ _ => ⟨h5, h6⟩⟩
        · exact ⟨.bool true, fun _ _ _ _ h => (i₅ h).elim⟩
      obtain ⟨cs, k1, k2⟩ := choose_list' key
      have hc : ∀ t, Den Fresh Bi ‹Store› L ρ (.str t (fieldsT ats es)) (.str dT (List.zipWith (fun a c => .mk a c none) ats cs)) := by
        intro t
        have : List.zipWith (fun a c => ExpField.mk a c none) ats cs =
            List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none) (fieldsT ats es) (cs.take ats.length) := by
          refine List.ext_getElem (by simp [fieldsT]; omega) fun i h₁ h₂ => ?_
          simp [fieldsT, ExpField.a]
        rw [this]
        refine .str (by simp [fieldsT]; omega) fun i a b => ?_
        simp only [fieldsT, List.length_zipWith] at a
        simp only [fieldsT, List.getElem_zipWith, ExpField.e, List.getElem_take]
        exact (k2 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1
      exact .sub (hc _) (.str (sel := tfs₁') (by omega) (by omega) (by omega) (fun i i₁ i₂ => hm i i₁ i₂) fun i i₁ i₂ i₃ i₄ i₅ => (k2 i i₁ (by omega) i₂ i₃ i₄ i₅).2)
  case stepExp_SUB_INJ ht₁ ht₂ h₁ h₂ =>
    intro w h
    refine den_known fun hk => ?_
    simp only [known, core] at hk
    subst ht₁ ht₂
    cases h with
    | other h => simp [known] at h
    | inj h => obtain ⟨c, h5, h6⟩ := den_sub_inv h hk; exact .sub (.inj h5) (.inj h₁ h₂ h6)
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
    | @str _ _ ws _ _ hl hi =>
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
  case stepExp_CVT_ctx ih =>
    intro w h; cases h with
    | other h => simp [known] at h
    | cvt h h' => exact .cvt (ih _ h) h'
  case stepExp_UN_ctx ih =>
    intro w h; cases h with
    | other h => exact .other (known_un.trans h)
    | un h h' => exact .un (ih _ h) h'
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
    | @list _ _ _ cs hl hi =>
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
    | @list _ _ _ cs hl hi =>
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
structure SubD (s : Subst) : Prop where
  typ : s.typ = []
  fn : s.fun_ = []
  core : ∀ x e, (x, e) ∈ s.exp → core e = true

structure SubOk (L L' : List Id) (s : Subst) : Prop where
  typ : s.typ = []
  fn : s.fun_ = []
  core : ∀ x e, (x, e) ∈ s.exp → core e = true
  dom : ∀ x e, (x, e) ∈ s.exp → x ∈ L
  rng : ∀ y ∈ L', ∃ z, (z, Exp.var y) ∈ s.exp

/-- The variables before the substitution. -/
def pull (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L' : List Id) (s : Subst) (ρ' : Id → Exp → Prop) :
    Id → Exp → Prop :=
  fun x w => (∃ e, (x, e) ∈ s.exp ∧ Den Fresh Bi S L' ρ' e w) ∨ ((∀ e, (x, e) ∉ s.exp) ∧ ρ' x w)

mutual
/-- No `MATCH` where the denotation looks. -/
def nom : Exp → Bool
  | .match_ .. => false
  | .tup es | .list es => nomL es
  | .un _ e | .inj _ _ e _ | .opt (some e) | .len e | .sel e _ | .cvt e _ _ | .sub e _ _ => nom e
  | .bin _ a b | .cmp _ a b | .cat a b => nom a && nom b
  | .str _ fs => nomF fs
  | .acc e p => nom e && nomP p
  | .upd a p b | .ext a p b => nom a && nomP p && nom b
  | .iter _ it eps => nomI it && nomE eps
  | .call _ as => nomA as
  | _ => true
def nomL : List Exp → Bool
  | [] => true
  | e :: es => nom e && nomL es
def nomF : List ExpField → Bool
  | [] => true
  | .mk _ e _ :: fs => nom e && nomF fs
def nomE : List ExpPull → Bool
  | [] => true
  | .mk _ _ e :: eps => nom e && nomE eps
def nomA : List Arg → Bool
  | [] => true
  | .exp e :: as => nom e && nomA as
  | _ :: as => nomA as
def nomI : Iter → Bool
  | .sup _ n => nom n
  | _ => true
def nomP : Path → Bool
  | .root => true
  | .the p | .dot p _ | .proj p _ => nomP p
  | .idx p i => nomP p && nom i
  | .slice p a b => nomP p && nom a && nom b
end

theorem nomL_iff : ∀ {es : List Exp}, nomL es = true ↔ ∀ e ∈ es, nom e = true
  | [] => by simp [nomL]
  | e :: es => by simp [nomL, nomL_iff]
theorem nomF_iff : ∀ {fs : List ExpField}, nomF fs = true ↔ ∀ f ∈ fs, nom f.e = true
  | [] => by simp [nomF]
  | .mk a e q :: fs => by simp [nomF, nomF_iff, ExpField.e]
theorem nomA_iff : ∀ {as : List Arg}, nomA as = true ↔ ∀ e, Arg.exp e ∈ as → nom e = true
  | [] => by simp [nomA]
  | .exp e :: as => by simp [nomA, nomA_iff]
  | .typ _ :: as | .fun_ _ :: as | .gram _ :: as => by simp [nomA, nomA_iff]

def DenS (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L L' : List Id) (ρ' : Id → Exp → Prop) : SJ → Prop
  | .exp s e e' => SubD s →
      (core e = true → core e' = true) ∧
      (nom e = true → ∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w)
  | .arg s (.exp e) a => SubD s → ∃ e', a = .exp e' ∧ (nom e = true → ∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w)
  | .path s p p' => SubD s → (okPath p = true → okPath p' = true) ∧ (nomP p = true → ∀ e e',
      (∀ w, Den Fresh Bi S L' ρ' e' w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w) →
      (∀ w, Den Fresh Bi S L' ρ' (.acc e' p') w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') (.acc e p) w) ∧
      ∀ c w, UD Fresh Bi S L' ρ' e' p' c w → UD Fresh Bi S L (pull Fresh Bi S L' s ρ') e p c w)
  | .expfield s f f' => SubD s → f'.a = f.a ∧ (core f.e = true → core f'.e = true) ∧
      (nom f.e = true → ∀ w, Den Fresh Bi S L' ρ' f'.e w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') f.e w)
  | .exppull s f f' => SubD s → f'.x = f.x ∧ (core f.e = true → core f'.e = true) ∧
      (nom f.e = true → ∀ w, Den Fresh Bi S L' ρ' f'.e w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') f.e w)
  | .iter s it it' => SubD s → (it' = it ∧ ∀ y n, it ≠ .sup y n) ∨ ∃ y n n', it = .sup y n ∧ it' = .sup y n' ∧
      (nom n = true → ∀ w, Den Fresh Bi S L' ρ' n' w → Den Fresh Bi S L (pull Fresh Bi S L' s ρ') n w)
  | _ => True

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
    (hx : ∀ e, Last s.exp x e → e = .var x') (hx' : ∃ e, (x, e) ∈ s.exp) (h : SubstR Fresh (.exp s b b')) :
    bodyB x' b' = true ∧ ∀ c w, BodyR Fresh Bi S x' b' c w → BodyR Fresh Bi S x b c w := by
  have hv : ∀ r, SubstR Fresh (.exp s (.var x) r) → r = .var x' := by
    intro r h
    cases h with
    | exp_VAR_subst _ h => exact hx _ h
    | exp_VAR h => obtain ⟨e, h'⟩ := hx'; exact absurd h' (h _)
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

theorem den_iter_sub {it' : Iter} (hk : known L (.iter b it [.mk x t e]) = true)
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
    simp [known, hb, hc, this] at hk'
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
  case exp_VAR_subst h _ => intro hs; exact ⟨fun _ => hs.core _ _ h, fun hn w hD => .var (.inl ⟨_, h, hD⟩)⟩
  case exp_VAR h =>
    intro hs
    refine ⟨id, fun hn w hD => ?_⟩
    cases hD with
    | other h => simp [known] at h
    | var hD => exact .var (.inr ⟨h, hD⟩)
  case exp_num => intro _; exact ⟨id, fun hn w h => by obtain rfl := h.data_eq rfl; exact .num⟩
  case exp_BOOL => intro _; exact ⟨id, fun hn w h => by obtain rfl := h.data_eq rfl; exact .bool⟩
  case exp_TEXT => intro _; exact ⟨id, fun hn w h => by obtain rfl := h.data_eq rfl; exact .text⟩
  case exp_BIN ih₁ ih₂ =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | binNum h₁ h₂ h => simp only [nom, Bool.and_eq_true] at hn; exact .binNum ((ih₁ hs).2 hn.1 _ h₁) ((ih₂ hs).2 hn.2 _ h₂) h
    | binBool h₁ h₂ => simp only [nom, Bool.and_eq_true] at hn; exact .binBool ((ih₁ hs).2 hn.1 _ h₁) ((ih₂ hs).2 hn.2 _ h₂)
  case exp_CMP ih₁ ih₂ =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | eq h₁ h₂ h => simp only [nom, Bool.and_eq_true] at hn; exact .eq ((ih₁ hs).2 hn.1 _ h₁) ((ih₂ hs).2 hn.2 _ h₂) h
    | ne h₁ h₂ h => simp only [nom, Bool.and_eq_true] at hn; exact .ne ((ih₁ hs).2 hn.1 _ h₁) ((ih₂ hs).2 hn.2 _ h₂) h
    | cmpNum h₁ h₂ h => simp only [nom, Bool.and_eq_true] at hn; exact .cmpNum ((ih₁ hs).2 hn.1 _ h₁) ((ih₂ hs).2 hn.2 _ h₂) h
  case exp_TUP hl h ih =>
    intro hs
    refine ⟨fun hc => ?_, fun hn w h => ?_⟩
    · simp only [core, coreL_iff] at hc ⊢
      intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (ih i (by omega) hi hs).1 (hc _ (List.getElem_mem _))
    cases h with
    | other h => simp [known] at h
    | tup hw hi =>
      obtain ⟨h1, h2⟩ := den_all2 hl (fun i h₁ h₂ => (ih i h₁ h₂ hs).2 (nomL_iff.mp (by simpa only [nom] using hn) _ (List.getElem_mem h₁))) hw hi
      exact .tup h1 h2
  case exp_LIST hl h ih =>
    intro hs
    refine ⟨fun hc => ?_, fun hn w h => ?_⟩
    · simp only [core, coreL_iff] at hc ⊢
      intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (ih i (by omega) hi hs).1 (hc _ (List.getElem_mem _))
    cases h with
    | other h => simp [known] at h
    | list hw hi =>
      obtain ⟨h1, h2⟩ := den_all2 hl (fun i h₁ h₂ => (ih i h₁ h₂ hs).2 (nomL_iff.mp (by simpa only [nom] using hn) _ (List.getElem_mem h₁))) hw hi
      exact .list h1 h2
  case exp_INJ h₁ h₂ ho h₃ _ ih _ =>
    intro hs
    refine ⟨fun hc => by simp only [core] at hc ⊢; exact (ih hs).1 hc, fun hn w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | inj h => exact .inj ((ih hs).2 (by simpa only [nom] using hn) _ h)
  case exp_OPT ho h ih =>
    intro hs
    refine ⟨fun hc => ?_, fun hn w h' => ?_⟩
    · rename_i s eo eo'
      cases eo' with
      | none => rfl
      | some e' => cases eo with
        | none => simp at ho
        | some e => simp only [core] at hc ⊢; exact (ih _ _ rfl rfl hs).1 hc
    cases h' with
    | other h => simp [known] at h
    | none =>
      obtain rfl := Option.not_isSome_iff_eq_none.mp (by rw [ho]; simp)
      exact .none
    | some h' =>
      obtain ⟨e, rfl⟩ := Option.isSome_iff_exists.mp (ho.trans rfl)
      exact .some ((ih _ _ rfl rfl hs).2 (by simpa only [nom] using hn) _ h')
  case exp_STR h₁ hl h₂ _ ih =>
    intro hs
    refine ⟨fun hc => ?_, fun hn w h => ?_⟩
    · simp only [core, coreF_iff] at hc ⊢
      intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (ih i (by omega) hi hs).2.1 (hc _ (List.getElem_mem _))
    cases h with
    | other h => simp [known] at h
    | @str _ _ ws _ _ hw hi =>
      rename_i efs efs' _
      have : List.zipWith (fun (f : ExpField) w => ExpField.mk f.a w none) efs' ws =
          List.zipWith (fun f w => .mk f.a w none) efs ws := by
        refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
        simp at h₁ h₂
        simp only [List.getElem_zipWith]
        rw [(ih i (by omega) (by omega) hs).1]
      rw [this]
      exact .str (hl.trans hw) fun i h₁ h₂ => (ih i h₁ (by omega) hs).2.2 (nomF_iff.mp (by simpa only [nom] using hn) _ (List.getElem_mem h₁)) _ (hi i (by omega) h₂)
  case expfield ih _ =>
    intro hs
    exact ⟨rfl, ih hs⟩
  case exp_SEL ih =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | sel h hk => exact .sel ((ih hs).2 (by simpa only [nom] using hn) _ h) hk
  case exp_CVT ih =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | cvt h h' => exact .cvt ((ih hs).2 (by simpa only [nom] using hn) _ h) h'
  case exp_UN ih =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    cases h with
    | other h => exact .other (known_un.trans h)
    | un h h' => exact .un ((ih hs).2 (by simpa only [nom] using hn) _ h) h'
  case exp_LEN ih =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | len h => exact .len ((ih hs).2 (by simpa only [nom] using hn) _ h)
  case exp_CAT ih₁ ih₂ =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    cases h with
    | other h => simp [known] at h
    | cat h₁ h₂ h => simp only [nom, Bool.and_eq_true] at hn; exact .cat ((ih₁ hs).2 hn.1 _ h₁) ((ih₂ hs).2 hn.2 _ h₂) h
  case exp_ACC ih₁ ih₂ => intro hs; exact ⟨by simp [core], fun hn => by simp only [nom, Bool.and_eq_true] at hn; exact ((ih₂ hs).2 hn.2 _ _ ((ih₁ hs).2 hn.1)).1⟩
  case exp_UPD ih₁ ih₂ ih₃ =>
    intro hs
    refine ⟨by simp [core], fun hn w h => den_known fun hk => ?_⟩
    simp only [known] at hk
    simp only [nom, Bool.and_eq_true] at hn
    obtain ⟨c, h1, h2⟩ := (den_upd_iff ((ih₂ hs).1 hk)).mp h
    exact (den_upd_iff hk).mpr ⟨c, (ih₃ hs).2 hn.2 _ h1, ((ih₂ hs).2 hn.1.2 _ _ ((ih₁ hs).2 hn.1.1)).2 _ _ h2⟩
  case exp_EXT ih₁ ih₂ ih₃ =>
    intro hs
    refine ⟨by simp [core], fun hn w h => den_known fun hk => ?_⟩
    simp only [known] at hk
    have hk' := (ih₂ hs).1 hk
    simp only [nom, Bool.and_eq_true] at hn
    obtain ⟨c, h1, h2⟩ := (den_upd_iff hk').mp ((den_ext_iff hk').mp h)
    refine (den_ext_iff hk).mpr ((den_upd_iff hk).mpr ⟨c, ?_, ((ih₂ hs).2 hn.1.2 _ _ ((ih₁ hs).2 hn.1.1)).2 _ _ h2⟩)
    cases h1 with
    | other h => simp [known] at h
    | cat h3 h4 h5 => exact .cat (((ih₂ hs).2 hn.1.2 _ _ ((ih₁ hs).2 hn.1.1)).1 _ h3) ((ih₃ hs).2 hn.2 _ h4) h5
  case exp_SUB h₁ h₂ ih _ _ =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    refine den_known fun hk => ?_
    simp only [known] at hk
    cases h with
    | other h => simp [known, (ih hs).1 hk] at h
    | sub hD hc => exact .sub ((ih hs).2 (by simpa only [nom] using hn) _ hD) (.ren₁ hs.typ h₁ (.ren₂ hs.typ h₂ hc))
  case exp_ITER s'' _ _ _ _ _ _ h₁ h₂ hd hc h₃ h₄ hl h₅ _ ihI ihP =>
    intro hs
    refine ⟨by simp [core], fun hn w h => ?_⟩
    refine den_known fun hk => ?_
    obtain ⟨x, t, e₀, rfl, hb, hx, hco⟩ := iter_shape hk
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
    have hI := ihI hs
    obtain ⟨hb', hB⟩ : bodyB x'' _ = true ∧ ∀ c w, BodyR Fresh Bi S x'' _ c w → BodyR Fresh Bi S x _ c w := by
      refine body_rename hb ?_ (fun e he => ?_) ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩ h₃
      · show _ ++ _ ++ _ = _
        rw [hs.typ, ht']; rfl
      · rcases Last.append he with h | ⟨h, -⟩
        · simpa using h.mem
        · exact absurd (List.mem_singleton.mpr rfl) (h _)
    simp only [nom, nomE, Bool.and_eq_true] at hn
    obtain ⟨hn1, hn2, -⟩ := hn
    refine den_iter_sub hk hb' (hp1 hco) hB (hp2 hn2) ?_ h
    rcases h₁ with ⟨rfl, _, hn⟩ | ⟨y, y', n, rfl, rfl, _⟩
    · rcases hI with ⟨rfl, _⟩ | ⟨_, _, _, h, _⟩
      · exact .inl ⟨rfl, hn⟩
      · exact absurd h (hn _ _)
    · rcases hI with ⟨_, h⟩ | ⟨y₁, n₁, n', hq, rfl, h'⟩
      · exact absurd rfl (h _ _)
      · obtain ⟨rfl, rfl⟩ : y' = y₁ ∧ n = n₁ := by simpa using hq
        refine .inr ⟨_, _, n, n', rfl, rfl, ?_, h' (by simpa only [nomI] using hn1)⟩
        simp only [iterVars, ExpPull.x, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hd
        exact hd.1
  case exppull ih => intro hs; exact ⟨rfl, ih hs⟩
  case iter_QUEST => intro _; exact .inl ⟨trivial, by simp⟩
  case iter_STAR => intro _; exact .inl ⟨trivial, by simp⟩
  case iter_PLUS => intro _; exact .inl ⟨trivial, by simp⟩
  case iter_SUP ih => intro hs; exact .inr ⟨_, _, _, rfl, rfl, (ih hs).2⟩
  case path_ROOT =>
    intro hs
    refine ⟨id, fun _ e e' h => ⟨fun w h' => ?_, fun c w h' => ud_root.mpr (ud_root.mp h')⟩⟩
    cases h' with
    | other h => simp [known] at h
    | root h' => exact .root (h _ h')
  case path_THE ih =>
    intro hs
    refine ⟨by simp [okPath], fun hn e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | the h' => exact .the (((ih hs).2 (by simpa only [nomP] using hn) _ _ h).1 _ h')
    · obtain ⟨_, _, _, _, _, _, h⟩ := h'; simp [Rb] at h
  case path_IDX ih₁ ih₂ =>
    intro hs
    refine ⟨(ih₁ hs).1, fun hn e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | idx h' hi hk => simp only [nomP, Bool.and_eq_true] at hn; exact .idx (((ih₁ hs).2 hn.1 _ _ h).1 _ h') ((ih₂ hs).2 hn.2 _ hi) hk
    · simp only [nomP, Bool.and_eq_true] at hn
      obtain ⟨l, n, h1, h2, h3, h4⟩ := ud_idx.mp h'
      exact ud_idx.mpr ⟨l, n, ((ih₁ hs).2 hn.1 _ _ h).1 _ h1, (ih₂ hs).2 hn.2 _ h2, h3, ((ih₁ hs).2 hn.1 _ _ h).2 _ _ h4⟩
  case path_SLICE ih₁ ih₂ ih₃ =>
    intro hs
    refine ⟨(ih₁ hs).1, fun hn e e' h => ⟨fun w h' => .other rfl, fun c w h' => ?_⟩⟩
    simp only [nomP, Bool.and_eq_true] at hn
    obtain ⟨l, n, m, c', rfl, h1, h2, h3, h4, h5⟩ := ud_slice.mp h'
    exact ud_slice.mpr ⟨l, n, m, c', rfl, ((ih₁ hs).2 hn.1.1 _ _ h).1 _ h1, (ih₂ hs).2 hn.1.2 _ h2, (ih₃ hs).2 hn.2 _ h3, h4, ((ih₁ hs).2 hn.1.1 _ _ h).2 _ _ h5⟩
  case path_DOT ih =>
    intro hs
    refine ⟨(ih hs).1, fun hn e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | dot h' hk ha => exact .dot (((ih hs).2 (by simpa only [nomP] using hn) _ _ h).1 _ h') hk ha
    · obtain ⟨t, fs, k, f, h1, h2, h3, h4⟩ := ud_dot.mp h'
      exact ud_dot.mpr ⟨t, fs, k, f, ((ih hs).2 (by simpa only [nomP] using hn) _ _ h).1 _ h1, h2, h3, ((ih hs).2 (by simpa only [nomP] using hn) _ _ h).2 _ _ h4⟩
  case path_PROJ ih =>
    intro hs
    refine ⟨by simp [okPath], fun hn e e' h => ⟨fun w h' => ?_, fun c w h' => ?_⟩⟩
    · cases h' with
      | other h => simp [known] at h
      | proj h' => exact .proj (((ih hs).2 (by simpa only [nomP] using hn) _ _ h).1 _ h')
    · obtain ⟨_, _, _, _, _, _, h⟩ := h'; simp [Rb] at h
  case arg_EXP ih => exact fun hs => ⟨_, rfl, (ih hs).2⟩
  case exp_CALL h₁ hl _ ih =>
    intro hs
    refine ⟨by simp [core], fun hn w hD => ?_⟩
    rcases h₁ with ⟨h, -⟩ | ⟨-, rfl⟩
    · rw [hs.fn] at h; cases h
    · refine call_back hl (fun i a b e g => ?_) hD
      have := ih i a b
      rw [g] at this; obtain ⟨e', h1, h2⟩ := this hs
      exact ⟨e', h1, h2 (nomA_iff.mp (by simpa only [nom] using hn) e (g ▸ List.getElem_mem a))⟩
  case exp_MATCH => exact fun hs => ⟨by simp [core], fun hn => by simp [nom] at hn⟩
  all_goals intro _; exact ⟨by simp [core], fun _ w _ => .other rfl⟩

/-- A denotation of the instance is a denotation of the pattern. -/
theorem den_subst (h : SubstR Fresh (.exp s e e')) (hs : SubOk L L' s) (hn : nom e = true) (hD : Den Fresh Bi S L' ρ' e' w) :
    Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w := (den_substS h ⟨hs.typ, hs.fn, hs.core⟩).2 hn _ hD

theorem den_subst' (h : SubstR Fresh (.exp s e e')) (hs : SubD s) (hn : nom e = true) (hD : Den Fresh Bi S L' ρ' e' w) :
    Den Fresh Bi S L (pull Fresh Bi S L' s ρ') e w := (den_substS h hs).2 hn _ hD

theorem Den.mono (h : Den Fresh Bi S L ρ e w) (hρ : ∀ x w, ρ x w → ρ' x w) : Den Fresh Bi S L ρ' e w := by
  induction h generalizing ρ' with
  | other h => exact .other h
  | num => exact .num
  | bool => exact .bool
  | text => exact .text
  | var h => exact .var (hρ _ _ h)
  | tup hl _ ih => exact .tup hl (fun i a b => ih i a b hρ)
  | list hl _ ih => exact .list hl (fun i a b => ih i a b hρ)
  | none => exact .none
  | some _ ih => exact .some (ih hρ)
  | inj _ ih => exact .inj (ih hρ)
  | str hl _ ih => exact .str hl (fun i a b => ih i a b hρ)
  | cat _ _ h ih₁ ih₂ => exact .cat (ih₁ hρ) (ih₂ hρ) h
  | eq _ _ h ih₁ ih₂ => exact .eq (ih₁ hρ) (ih₂ hρ) h
  | ne _ _ h ih₁ ih₂ => exact .ne (ih₁ hρ) (ih₂ hρ) h
  | cmpNum _ _ h ih₁ ih₂ => exact .cmpNum (ih₁ hρ) (ih₂ hρ) h
  | binNum _ _ h ih₁ ih₂ => exact .binNum (ih₁ hρ) (ih₂ hρ) h
  | binBool _ _ ih₁ ih₂ => exact .binBool (ih₁ hρ) (ih₂ hρ)
  | len _ ih => exact .len (ih hρ)
  | cvt _ h ih => exact .cvt (ih hρ) h
  | un _ h ih => exact .un (ih hρ) h
  | sel _ h ih => exact .sel (ih hρ) h
  | root _ ih => exact .root (ih hρ)
  | the _ ih => exact .the (ih hρ)
  | idx _ _ h ih₁ ih₂ => exact .idx (ih₁ hρ) (ih₂ hρ) h
  | dot _ h h' ih => exact .dot (ih hρ) h h'
  | proj _ ih => exact .proj (ih hρ)
  | sub _ h ih => exact .sub (ih hρ) h
  | quest0 _ ih => exact .quest0 (ih hρ)
  | quest1 _ h ih => exact .quest1 (ih hρ) h
  | star hi _ hl hb ih => exact .star hi (ih hρ) hl hb
  | sup _ _ hl hb ih₁ ih₂ => exact .sup (ih₁ hρ) (ih₂ hρ) hl hb
  | upd hp _ hl hl' _ _ hr ih₂ ih ihi => exact .upd hp (ih₂ hρ) hl hl' (fun i a b => ih i a b hρ) (fun i a b => ihi i a b hρ) hr
  | ext hp _ ih => exact .ext hp (ih hρ)
  | call hl _ hd hv hx h ih _ => exact .call hl (fun i a b e v h₁ h₂ => ih i a b e v h₁ h₂ hρ) hd hv hx h
  | callB hl _ hd hv hx hb hr ih => exact .callB hl (fun i a b e v h₁ h₂ => ih i a b e v h₁ h₂ hρ) hd hv hx hb hr
  | mt h h' _ => exact .mt h h'

/-- The names `L` do not matter. -/
theorem Den.anyL (h : Den Fresh Bi S L ρ e w) (L' : List Id) : Den Fresh Bi S L' ρ e w := by
  induction h with
  | other h => exact .other ((known_any _ _ _).trans h)
  | num => exact .num
  | bool => exact .bool
  | text => exact .text
  | var h => exact .var h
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
  | cvt _ h ih => exact .cvt ih h
  | un _ h ih => exact .un ih h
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
  | call hl _ hd hv hx h ih _ => exact .call hl ih hd hv hx h
  | callB hl _ hd hv hx hb hr ih => exact .callB hl ih hd hv hx hb hr
  | mt h h' _ => exact .mt h h'

/-- A value reached by reduction is a denotation. -/
theorem den_reduce {j : J} (h : Holds Fresh Bi j) : ∀ e v, j = .reduceExp S e (some v) →
    Den Fresh Bi S L ρ v w → Den Fresh Bi S L ρ e w := by
  induction h with
  | reduceExp_refl => intro e v h hD; cases h; exact hD
  | reduceExp_step h₁ _ _ ih => intro e v h hD; cases h; exact den_step h₁ (ih _ _ rfl hD)
  | _ => intro _ _ h; cases h

/-! ## Expressions without calls -/

mutual
/-- No call and no `MATCH`. -/
def noc : Exp → Bool
  | .match_ .. | .call .. => false
  | .tup es | .list es => nocL es
  | .un _ e | .inj _ _ e _ | .opt (some e) | .lift e | .len e | .sel e _ | .cvt e _ _ | .sub e _ _ => noc e
  | .bin _ a b | .cmp _ a b | .cat a b | .mem a b => noc a && noc b
  | .str _ fs => nocF fs
  | .acc e p => noc e && nocP p
  | .upd a p b | .ext a p b => noc a && nocP p && noc b
  | .iter b it eps => noc b && nocI it && nocE eps
  | _ => true
def nocL : List Exp → Bool
  | [] => true
  | e :: es => noc e && nocL es
def nocF : List ExpField → Bool
  | [] => true
  | .mk _ e _ :: fs => noc e && nocF fs
def nocE : List ExpPull → Bool
  | [] => true
  | .mk _ _ e :: eps => noc e && nocE eps
def nocI : Iter → Bool
  | .sup _ n => noc n
  | _ => true
def nocP : Path → Bool
  | .root => true
  | .the p | .dot p _ | .proj p _ => nocP p
  | .idx p i => nocP p && noc i
  | .slice p a b => nocP p && noc a && noc b
end

theorem nocL_iff : ∀ {es : List Exp}, nocL es = true ↔ ∀ e ∈ es, noc e = true
  | [] => by simp [nocL]
  | e :: es => by simp [nocL, nocL_iff]
theorem nocF_iff : ∀ {fs : List ExpField}, nocF fs = true ↔ ∀ f ∈ fs, noc f.e = true
  | [] => by simp [nocF]
  | .mk a e q :: fs => by simp [nocF, nocF_iff, ExpField.e]
theorem nocE_iff : ∀ {fs : List ExpPull}, nocE fs = true ↔ ∀ f ∈ fs, noc f.e = true
  | [] => by simp [nocE]
  | .mk a t e :: fs => by simp [nocE, nocE_iff, ExpPull.e]

theorem noc_dataN : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → isData e = true → noc e = true := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e h hd
    cases e with
    | tup es | list es =>
      simp only [isData, isDataL_iff] at hd; simp only [noc, nocL_iff]
      intro e he; have := List.sizeOf_lt_of_mem he; simp at h; exact ih e (by omega) (hd e he)
    | inj t m e q => simp at h; simp only [noc]; exact ih e (by omega) (by simpa [isData] using hd)
    | opt o => cases o with
      | none => rfl
      | some e => simp at h; simp only [noc]; exact ih e (by omega) (by simpa [isData] using hd)
    | str t fs =>
      simp only [isData, isDataF_iff] at hd; simp only [noc, nocF_iff]
      intro f hf; have := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at h; exact ih _ (by omega) (hd f hf)
    | num | bool | text => rfl
    | _ => simp [isData] at hd

theorem noc_data (h : isData e = true) : noc e = true := noc_dataN _ e le_rfl h
theorem noc_val (h : IsVal e) : noc e = true := noc_data (isVal_data h)

def NocS : SJ → Prop
  | .exp s e e' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → noc e = true → noc e' = true
  | .path s p p' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nocP p = true → nocP p' = true
  | .expfield s f f' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → noc f.e = true → noc f'.e = true
  | .exppull s f f' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → noc f.e = true → noc f'.e = true
  | .iter s i i' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nocI i = true → nocI i' = true
  | _ => True

theorem pulls_noc (h : RefreshExppulls Fresh eps eps' s) : (∀ x a, (x, a) ∈ s.exp → noc a = true) ∧ eps'.map ExpPull.e = eps.map ExpPull.e := by
  obtain ⟨ss, h1, h2, h3, rfl⟩ := h
  have key : ∀ i (a : i < eps.length) (b : i < eps'.length) (c : i < ss.length), eps'[i].e = eps[i].e ∧ ∀ x a, (x, a) ∈ ss[i].exp → noc a = true := by
    intro i a b c
    have := h3 i a b c
    generalize eps[i] = p at this ⊢; generalize eps'[i] = p' at this ⊢; generalize ss[i] = s at this ⊢
    obtain ⟨x, t, e⟩ := p
    obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := this
    exact ⟨rfl, by simp [noc]⟩
  constructor
  · have : ∀ l : List Subst, (∀ s ∈ l, ∀ x a, (x, a) ∈ s.exp → noc a = true) → ∀ x a, (x, a) ∈ (composesubsts l).exp → noc a = true := by
      intro l; induction l with
      | nil => intro _ x a h; simp [composesubsts] at h
      | cons s l ih =>
        intro h x a hx
        rcases List.mem_append.mp (show (x, a) ∈ s.exp ++ (composesubsts l).exp from hx) with hx | hx
        exacts [h s (.head _) x a hx, ih (fun s hs => h s (.tail _ hs)) x a hx]
    exact this ss fun s hs => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs; exact (key i (by omega) (by omega) hi).2
  · exact List.ext_getElem (by simp [h1]) fun i a b => by simp only [List.length_map] at a b; simpa using (key i b a (by omega)).1

theorem iter_noc (h : RefreshIter Fresh it it' s) : (∀ x a, (x, a) ∈ s.exp → noc a = true) ∧ (nocI it = true → nocI it' = true) := by
  cases it <;> simp only [RefreshIter] at h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · obtain ⟨rfl, rfl⟩ := h; simp
  · obtain ⟨rfl, rfl⟩ := h; simp
  · obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := h; simp [noc, nocI]

set_option maxHeartbeats 1000000 in
theorem noc_substS {j : SJ} (h : SubstR Fresh j) : NocS j := by
  induction h
  case exp_VAR_subst h _ => exact fun hs _ => hs _ _ h
  case exp_TUP hl _ ih | exp_LIST hl _ ih =>
    intro hs hf; simp only [noc, nocL_iff] at hf ⊢
    intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ih i (hl ▸ hi) hi hs (hf _ (List.getElem_mem _))
  case exp_STR hl _ _ ih =>
    intro hs hf; simp only [noc, nocF_iff] at hf ⊢
    intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ih i (hl ▸ hi) hi hs (hf _ (List.getElem_mem _))
  case exp_OPT ho _ ih =>
    intro hs hf
    rename_i s eo eo' _
    cases eo' with
    | none => rfl
    | some e' => cases eo with
      | none => simp at ho
      | some e => simp only [noc] at hf ⊢; exact ih _ _ rfl rfl hs hf
  case exp_ITER h₁ h₂ _ _ _ _ hl _ ih₁ ihI ihP =>
    intro hs hf
    simp only [noc, Bool.and_eq_true] at hf ⊢
    obtain ⟨a1, a2⟩ := iter_noc h₁
    obtain ⟨b1, b2⟩ := pulls_noc h₂
    refine ⟨⟨ih₁ (fun x a h => ?_) hf.1.1, ihI hs (a2 hf.1.2)⟩, ?_⟩
    · rcases List.mem_append.mp (show (x, a) ∈ (_ ++ _) ++ _ from h) with h | h
      · rcases List.mem_append.mp h with h | h; exacts [hs x a h, a1 x a h]
      · exact b1 x a h
    · rw [nocE_iff] at hf ⊢
      intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      refine ihP i (hl ▸ hi) hi hs ?_
      have hm := List.mem_map_of_mem (f := ExpPull.e) (List.getElem_mem (hl ▸ hi))
      rw [b2] at hm
      obtain ⟨f, hf', he⟩ := List.mem_map.mp hm
      rw [← he]; exact hf.2 f hf'
  all_goals first
    | trivial
    | (simp only [NocS]; done)
    | (simp only [NocS, noc, nocP, nocL, nocF, nocI, Bool.and_eq_true, ExpField.e, ExpPull.e] at *; tauto)

def NomS : SJ → Prop
  | .exp s e e' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nom e = true → nom e' = true
  | .arg s (.exp e) a => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nom e = true → ∃ e', a = .exp e' ∧ nom e' = true
  | .arg _ _ a => ∀ e, a ≠ .exp e
  | .path s p p' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nomP p = true → nomP p' = true
  | .expfield s f f' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nom f.e = true → nom f'.e = true
  | .exppull s f f' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nom f.e = true → nom f'.e = true
  | .iter s i i' => (∀ x a, (x, a) ∈ s.exp → noc a = true) → nomI i = true → nomI i' = true
  | _ => True

theorem nomE_iff : ∀ {fs : List ExpPull}, nomE fs = true ↔ ∀ f ∈ fs, nom f.e = true
  | [] => by simp [nomE]
  | .mk a t e :: fs => by simp [nomE, nomE_iff, ExpPull.e]

theorem noc_subst {s : Subst} (h : SubstR Fresh (.exp s e e')) (hs : ∀ x a, (x, a) ∈ s.exp → noc a = true) (hn : noc e = true) : noc e' = true := noc_substS h hs hn

def NocJ : J → Prop
  | .stepExp _ e (some e') => noc e = true → noc e' = true
  | .stepPath _ p (some p') => nocP p = true → nocP p' = true
  | .stepExpfield _ f (some f') => noc f.e = true → noc f'.e = true
  | .stepExppull _ f (some f') => noc f.e = true → noc f'.e = true
  | .stepIter _ i (some i') => nocI i = true → nocI i' = true
  | _ => True

theorem nocF_fields {as : List Atom} {es : List Exp} (h : as.length = es.length) : nocF (fieldsT as es) = true ↔ ∀ e ∈ es, noc e = true := by
  simp only [nocF_iff]
  constructor
  · intro h' e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact h' (.mk (as[i]'(by omega)) es[i] (some trueqpr)) (List.mem_iff_getElem.mpr ⟨i, by simp [fieldsT]; omega, by simp [fieldsT]⟩)
  · intro h' f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    simp [fieldsT] at hi ⊢
    exact h' _ (List.getElem_mem _)

theorem noc_zip {s : Subst} {xs : List Id} {es : List Exp} (h : ∀ e ∈ es, noc e = true) : ∀ x a, (x, a) ∈ xs.zip es → noc a = true := fun _ a hm => h a (List.of_mem_zip hm).2

set_option maxHeartbeats 4000000 in
theorem noc_stepJ {j : J} (h : Holds Fresh Bi j) : NocJ j := by
  induction h
  all_goals first
    | trivial
    | (simp only [NocJ]; done)
    | (rename_i ih; simp only [NocJ, noc, nocP, nocL, nocF, nocI, nocE, Bool.and_eq_true, ExpField.e, ExpPull.e] at ih ⊢; tauto)
    | (simp only [NocJ, noc, nocP, nocL, nocF, nocI, nocE, Bool.and_eq_true, ExpField.e, ExpPull.e]; tauto)
    | skip
  case stepExp_SEL_tup hv _ h => exact fun _ => noc_val (hv _ (List.mem_of_getElem? h))
  case stepExp_CAT_list =>
    simp only [NocJ, noc, nocL_iff, Bool.and_eq_true, List.mem_append]
    rintro ⟨h1, h2⟩ e (h | h); exacts [h1 e h, h2 e h]
  case stepExp_CAT_str hl₁ hl₂ =>
    simp only [NocJ, noc, Bool.and_eq_true]
    rw [nocF_fields hl₁, nocF_fields hl₂, nocF_fields (by simp [← hl₁, ← hl₂])]
    rintro ⟨h1, h2⟩ e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.getElem_zipWith, noc, Bool.and_eq_true]
    exact ⟨h1 _ (List.getElem_mem _), h2 _ (List.getElem_mem _)⟩
  case stepExp_STR =>
    simp only [NocJ, noc, nocF_iff]
    intro h f hf
    obtain ⟨ef, hef, b, rfl⟩ := mem_zipWith_left hf
    exact h ef hef
  case stepExp_ACC_IDX_inb hv _ _ h _ => exact fun _ => noc_val (hv _ (List.mem_of_getElem? h))
  case stepExp_ACC_SLICE_inb hv _ _ =>
    simp only [NocJ, noc, nocL_iff]
    exact fun _ e he => noc_val (hv e (List.mem_of_mem_drop (List.mem_of_mem_take he)))
  case stepExp_ACC_DOT hv _ hn _ _ => exact fun _ => noc_val (hv _ (List.mem_of_getElem? hn))
  case stepExp_UPD_IDX_inb hv _ _ =>
    simp only [NocJ, noc, nocP, nocL_iff, Bool.and_eq_true]
    rintro ⟨⟨h1, h2, -⟩, h3⟩
    refine ⟨⟨h1, h2⟩, fun e he => ?_⟩
    rcases List.mem_or_eq_of_mem_set he with he | rfl
    exacts [noc_val (hv e he), h3]
  case stepExp_UPD_SLICE_inb hv _ _ =>
    simp only [NocJ, noc, nocP, nocL_iff, Bool.and_eq_true, List.mem_append]
    rintro ⟨⟨h1, ⟨h2, -⟩, -⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro e ((he | he) | he)
    exacts [noc_val (hv e (List.mem_of_mem_take he)), h3 e he, noc_val (hv e (List.mem_of_mem_drop he))]
  case stepExp_UPD_DOT hv _ _ _ _ =>
    simp only [NocJ, noc, nocP, nocF_iff, Bool.and_eq_true]
    rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, fun f hf => ?_⟩
    rcases List.mem_or_eq_of_mem_set hf with hf | rfl
    exacts [noc_val (hv f hf), h3]
  case stepExp_LIST_ctx hn _ ih | stepExp_TUP_ctx hn _ ih =>
    simp only [NocJ, noc, nocL_iff] at ih ⊢
    intro h e he
    rcases List.mem_or_eq_of_mem_set he with he | rfl
    exacts [h e he, ih (h _ (List.mem_of_getElem? hn))]
  case stepExp_STR_ctx2 hn _ ih =>
    simp only [NocJ, noc, nocF_iff] at ih ⊢
    intro h e he
    rcases List.mem_or_eq_of_mem_set he with he | rfl
    exacts [h e he, ih (h _ (List.mem_of_getElem? hn))]
  case stepExp_ITER_ctx3 hn _ ih =>
    simp only [NocJ, noc, nocE_iff, Bool.and_eq_true] at ih ⊢
    intro h
    refine ⟨h.1, fun e he => ?_⟩
    rcases List.mem_or_eq_of_mem_set he with he | rfl
    exacts [h.2 e he, ih (h.2 _ (List.mem_of_getElem? hn))]
  case stepExp_ITER_QUEST_some hl hp ht hs =>
    simp only [NocJ, noc, nocE_iff, Bool.and_eq_true]
    intro h
    refine noc_subst hs (fun x a hx => ?_) h.1.1
    have ha := (List.of_mem_zip hx).2
    unfold transposeOpt at ht
    split_ifs at ht
    · cases ht
    · simp only [Option.some.injEq] at ht; subst ht
      obtain ⟨o, ho, h2⟩ := List.mem_filterMap.mp ha
      simp only [id] at h2; subst h2
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem ho
      have h3 := h.2 _ (List.getElem_mem (hl ▸ hi))
      rw [hp i (hl ▸ hi) hi, he] at h3; simpa only [noc] using h3
  case stepExp_ITER_SUP_good hl hp ht hr hs =>
    simp only [NocJ, noc, nocE_iff, nocL_iff, Bool.and_eq_true]
    intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    unfold transposeN at ht
    split_ifs at ht
    simp only [Option.some.injEq] at ht; subst ht
    refine noc_subst (hs i (by simpa [hr] using hi) hi) (fun x a hx => ?_) h.1.1
    rcases List.mem_append.mp hx with hx | hx
    · have ha := (List.of_mem_zip hx).2
      simp only [List.getElem_map, List.getElem_range] at ha
      obtain ⟨l, hl', h2⟩ := List.mem_filterMap.mp ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
      have h3 := h.2 _ (List.getElem_mem (hl ▸ hj))
      rw [hp j (hl ▸ hj) hj] at h3
      simp only [noc, nocL_iff] at h3
      exact h3 a (List.mem_of_getElem? h2)
    · simp at hx; rw [hx.2]; rfl
  case stepExp_SUB_LIST =>
    simp only [NocJ, noc, nocL_iff, List.mem_map]
    rintro h _ ⟨e, he, rfl⟩; simpa only [noc] using h e he
  case stepExp_SUB_OPT eo _ _ => cases eo <;> simp [NocJ, noc]
  case stepExp_SUB_TUP hl₁ hl₂ hl₃ hl₄ _ _ =>
    simp only [NocJ, noc, nocL_iff]
    intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rw [zip₃_length _ _ _ _ hl₃ hl₄] at hi
    rw [zip₃_getElem _ _ _ _ i _ hi (by omega) (by omega)]
    simpa only [noc] using h _ (List.getElem_mem hi)
  case stepExp_SUB_STR tfs₂ tfs₁' _ ats es _ _ ht₁ ht₂ hl hl' hm hla =>
    simp only [NocJ, noc]
    intro h
    rw [nocF_fields hla] at h
    rw [nocF_iff]
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    rw [zip₃_length _ _ _ _ (by omega) (by omega)] at hi
    rw [zip₃_getElem _ _ _ _ i _ hi (by omega) (by omega)]
    simpa only [noc, ExpField.e] using h _ (List.getElem_mem (by omega))

theorem noc_nomP {n : ℕ} (ih : ∀ {e : Exp}, sizeOf e ≤ n → noc e = true → nom e = true) : ∀ {p : Path}, sizeOf p ≤ n → nocP p = true → nomP p = true
  | .root, _, _ => rfl
  | .the p, hn, h | .dot p _, hn, h | .proj p _, hn, h => noc_nomP ih (p := p) (by simp at hn; omega) (by simpa [nocP] using h)
  | .idx p i, hn, h => by
    simp only [nocP, nomP, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨noc_nomP ih (by omega) h.1, ih (by omega) h.2⟩
  | .slice p a b, hn, h => by
    simp only [nocP, nomP, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨⟨noc_nomP ih (by omega) h.1.1, ih (by omega) h.1.2⟩, ih (by omega) h.2⟩

theorem noc_nom : ∀ (n : ℕ) {e : Exp}, sizeOf e ≤ n → noc e = true → nom e = true := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e hn h
    cases e with
    | tup es | list es =>
      simp only [noc, nocL_iff] at h; simp only [nom, nomL_iff]; simp at hn
      intro e he; have := List.sizeOf_lt_of_mem he; exact ih (by omega) (h e he)
    | un | inj | len | sel | cvt | sub => simp only [noc] at h; simp only [nom]; simp at hn; exact ih (by omega) h
    | opt o => cases o with
      | none => rfl
      | some e => simp only [noc] at h; simp only [nom]; simp at hn; exact ih (by omega) h
    | bin | cmp | cat => simp only [noc, nom, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨ih (by omega) h.1, ih (by omega) h.2⟩
    | str t fs =>
      simp only [noc, nocF_iff] at h; simp only [nom, nomF_iff]
      intro f hf; have := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at hn; exact ih (by omega) (h f hf)
    | acc e p => simp only [noc, nom, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨ih (by omega) h.1, noc_nomP ih (by omega) h.2⟩
    | upd a p b | ext a p b => simp only [noc, nom, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨⟨ih (by omega) h.1.1, noc_nomP ih (by omega) h.1.2⟩, ih (by omega) h.2⟩
    | iter b it eps =>
      simp only [noc, nom, Bool.and_eq_true] at h ⊢; simp at hn
      refine ⟨?_, ?_⟩
      · cases it with
        | sup y m => simp only [nocI, nomI] at h ⊢; simp at hn; exact ih (by omega) h.1.2
        | _ => rfl
      · have h2 := h.2; rw [nocE_iff] at h2
        have key : ∀ l : List ExpPull, sizeOf l ≤ n → (∀ f ∈ l, noc f.e = true) → nomE l = true := by
          intro l; induction l with
          | nil => intros; rfl
          | cons p l ih' =>
            intro hl hh
            obtain ⟨x, t, e⟩ := p
            simp at hl
            simp only [nomE, Bool.and_eq_true]
            exact ⟨ih (by omega) (hh _ (.head _)), ih' (by omega) fun f hf => hh f (.tail _ hf)⟩
        exact key eps (by omega) h2
    | call | match_ => simp [noc] at h
    | _ => rfl

theorem iter_nom (h : RefreshIter Fresh it it' s) (h' : nomI it = true) : nomI it' = true := by
  cases it <;> simp only [RefreshIter] at h
  · obtain ⟨rfl, -⟩ := h; rfl
  · obtain ⟨rfl, -⟩ := h; rfl
  · obtain ⟨rfl, -⟩ := h; rfl
  · obtain ⟨x', -, rfl⟩ := h; exact h'

set_option maxHeartbeats 1000000 in
theorem nom_substS {j : SJ} (h : SubstR Fresh j) : NomS j := by
  induction h
  case exp_VAR_subst h _ => exact fun hs _ => noc_nom _ le_rfl (hs _ _ h)
  case exp_TUP hl _ ih | exp_LIST hl _ ih =>
    intro hs hf; simp only [nom, nomL_iff] at hf ⊢
    intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ih i (hl ▸ hi) hi hs (hf _ (List.getElem_mem _))
  case exp_STR hl _ _ ih =>
    intro hs hf; simp only [nom, nomF_iff] at hf ⊢
    intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ih i (hl ▸ hi) hi hs (hf _ (List.getElem_mem _))
  case exp_OPT ho _ ih =>
    intro hs hf
    rename_i s eo eo' _
    cases eo' with
    | none => rfl
    | some e' => cases eo with
      | none => simp at ho
      | some e => simp only [nom] at hf ⊢; exact ih _ _ rfl rfl hs hf
  case exp_CALL h₁ hl _ ih =>
    intro hs hf; simp only [nom, nomA_iff] at hf ⊢
    intro e he; obtain ⟨i, hi, he⟩ := List.getElem_of_mem he
    have h3 := ih i (hl ▸ hi) hi
    rw [he] at h3
    generalize hg : (_ : List Arg)[i]'(hl ▸ hi) = a at h3
    cases a with
    | exp e₀ => obtain ⟨e', h4, h5⟩ := h3 hs (hf e₀ (hg ▸ List.getElem_mem _)); cases h4; exact h5
    | _ => exact (h3 e rfl).elim
  case arg_EXP ih => exact fun hs hf => ⟨_, rfl, ih hs hf⟩
  case exp_ITER h₁ h₂ _ _ _ _ hl _ _ ihI ihP =>
    intro hs hf
    simp only [nom, Bool.and_eq_true] at hf ⊢
    obtain ⟨b1, b2⟩ := pulls_noc h₂
    refine ⟨ihI hs ?_, ?_⟩
    · exact iter_nom h₁ hf.1
    · rw [nomE_iff] at hf ⊢
      intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      refine ihP i (hl ▸ hi) hi hs ?_
      have hm := List.mem_map_of_mem (f := ExpPull.e) (List.getElem_mem (hl ▸ hi))
      rw [b2] at hm
      obtain ⟨f, hf', he⟩ := List.mem_map.mp hm
      rw [← he]; exact hf.2 f hf'
  all_goals first
    | trivial
    | (simp only [NomS]; done)
    | (simp only [NomS]; intro e h; cases h; done)
    | (simp only [NomS, nom, nomP, nomL, nomF, nomI, Bool.and_eq_true, ExpField.e, ExpPull.e] at *; tauto)

theorem nom_subst {s : Subst} (h : SubstR Fresh (.exp s e e')) (hs : ∀ x a, (x, a) ∈ s.exp → noc a = true) (hn : nom e = true) : nom e' = true := nom_substS h hs hn

/-- A premise that holds denotes `true`. -/
theorem den_evalTrue (hn : noc e = true) (h : EvalTrue Fresh Bi S e) : Den Fresh Bi S [] (fun _ _ => False) e (.bool true) := by
  induction h with
  | tt => exact .bool
  | step h _ ih => exact den_step h (ih (noc_stepJ h hn))
  | ren h _ ih =>
    refine (den_subst' h ⟨rfl, rfl, by simp⟩ (noc_nom _ le_rfl hn) (ih (noc_subst h (by simp) hn))).mono ?_
    rintro x w (⟨e, h, _⟩ | ⟨_, h⟩)
    · simp at h
    · exact h

end

end RelEv
