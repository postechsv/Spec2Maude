import Spec2MaudeLean.Formal.Semantics

/-!
# The IL side of closed definitions (step 9)

A *closed* clause `$x(p*) = r` has no quantifiers and no premises, and its patterns `p*` and
result `r` are *data*: built from numbers, Booleans, texts, tuples, constructor applications,
options, lists and records (e.g. `$size(I32) = 32`, `$IN(32) = I32`,
`$ANYREF = (REF (NULL ?) ANY)`). This file proves what formal IL reduction does with a call of
a definition made of closed clauses:

* **soundness** (`callEval_sound`): every value `CALL x v*` reduces to is the result of a
  clause whose patterns match `v*`, up to type annotations;
* **completeness** (`callEval_complete`): the result of the first matching clause is reached.

Formal reduction is very nondeterministic here: type annotations inside values, patterns
and results step (`INJ-ctx1`), unchecked constructor applications are checked (`INJ`), clause
patterns step inside the `MATCH` (`CLAUSE-ctx2`), and matching proceeds one pair at a time,
nesting `MATCH` expressions with a fallback clause (`MATCH-match`). Soundness is an invariant
(`Good`) of every reachable expression; its key ingredients are that data keeps its shape
(`strip`) under steps and substitution, and that a matching step only decomposes pairs.
-/

namespace DefIL

open Formal

/-! ## Data and its shape -/

/-- The annotation `strip` puts on constructor and record values. -/
def dT : Typ := .tup []

mutual
/-- Data expressions. -/
def isData : Exp → Bool
  | .num _ | .bool _ | .text _ => true
  | .tup es => isDataL es
  | .inj _ _ e _ => isData e
  | .opt none => true
  | .opt (some e) => isData e
  | .list es => isDataL es
  | .str _ fs => isDataF fs
  | _ => false
def isDataL : List Exp → Bool
  | [] => true
  | e :: es => isData e && isDataL es
def isDataF : List ExpField → Bool
  | [] => true
  | .mk _ e _ :: fs => isData e && isDataF fs
end

mutual
/-- The shape of data: type annotations and checks (`quantprems?`) erased. -/
def strip : Exp → Exp
  | .tup es => .tup (stripL es)
  | .inj _ m e _ => .inj dT m (strip e) none
  | .opt none => .opt none
  | .opt (some e) => .opt (some (strip e))
  | .list es => .list (stripL es)
  | .str _ fs => .str dT (stripF fs)
  | e => e
def stripL : List Exp → List Exp
  | [] => []
  | e :: es => strip e :: stripL es
def stripF : List ExpField → List ExpField
  | [] => []
  | .mk a e _ :: fs => .mk a (strip e) none :: stripF fs
end

def stripFd (f : ExpField) : ExpField := .mk f.a (strip f.e) none

theorem isDataL_iff : ∀ {es : List Exp}, isDataL es = true ↔ ∀ e ∈ es, isData e = true
  | [] => by simp [isDataL]
  | e :: es => by simp [isDataL, isDataL_iff]

theorem isDataF_iff : ∀ {fs : List ExpField}, isDataF fs = true ↔ ∀ f ∈ fs, isData f.e = true
  | [] => by simp [isDataF]
  | .mk a e qp :: fs => by simp [isDataF, isDataF_iff, ExpField.e]

theorem stripL_eq : ∀ (es : List Exp), stripL es = es.map strip
  | [] => rfl
  | e :: es => by simp [stripL, stripL_eq es]

theorem stripF_eq : ∀ (fs : List ExpField), stripF fs = fs.map stripFd
  | [] => rfl
  | .mk a e qp :: fs => by simp [stripF, stripF_eq fs, stripFd, ExpField.a, ExpField.e]

theorem map_set_eq {α β : Type} (f : α → β) {l : List α} {n : Nat} {a a' : α} (hn : l[n]? = some a)
    (h : f a' = f a) : (l.set n a').map f = l.map f := by
  rw [List.map_set, h]
  have hlt : n < l.length := (List.getElem?_eq_some_iff.mp hn).1
  have : (l.map f)[n]'(by simpa using hlt) = f a := by
    simp [(List.getElem?_eq_some_iff.mp hn).2]
  rw [← this, List.set_getElem_self]

theorem all_set' {α : Type} {P : α → Prop} {l : List α} {n : Nat} {a' : α}
    (hl : ∀ x ∈ l, P x) (ha : P a') : ∀ x ∈ l.set n a', P x := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hl x hx
  · exact ha

theorem all_set {α : Type} {p : α → Bool} {l : List α} {n : Nat} {a' : α}
    (hl : ∀ x ∈ l, p x = true) (ha : p a' = true) : ∀ x ∈ l.set n a', p x = true := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hl x hx
  · exact ha

theorem mem_zipWith_left {α β γ : Type} {f : α → β → γ} {l₁ : List α} {l₂ : List β} {c : γ}
    (h : c ∈ List.zipWith f l₁ l₂) : ∃ a ∈ l₁, ∃ b, c = f a b := by
  induction l₁ generalizing l₂ with
  | nil => simp at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, by simp, b, rfl⟩
      · obtain ⟨a', ha', b', rfl⟩ := ih h
        exact ⟨a', List.mem_cons_of_mem _ ha', b', rfl⟩

theorem map_stripFd_zipWith : ∀ (efs : List ExpField) {qps : List QuantPrems},
    efs.length = qps.length →
    (List.zipWith (fun ef qp => ExpField.mk ef.a ef.e (some qp)) efs qps).map stripFd = efs.map stripFd
  | [], [], _ => rfl
  | ef :: efs, qp :: qps, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, map_stripFd_zipWith efs (by simpa using h)]
    simp [stripFd, ExpField.a, ExpField.e]

/-! ## Data keeps its shape under reduction -/

section
variable {Fresh : Id → Prop} {Bi : Builtins}

/-- What a step does to data. -/
def DataJ : J → Prop
  | .stepExp _ e (some e') => isData e = true → isData e' = true ∧ strip e' = strip e
  | .stepExpfield _ f (some f') => isData f.e = true → isData f'.e = true ∧ stripFd f' = stripFd f
  | .stepArg _ a (some a') =>
    ∀ e, a = .exp e → isData e = true → ∃ e', a' = .exp e' ∧ isData e' = true ∧ strip e' = strip e
  | _ => True

theorem data_stepJ {j : J} (h : Holds Fresh Bi j) : DataJ j := by
  induction h
  case stepExp_INJ => simp [DataJ, isData, strip]
  case stepExp_INJ_ctx1 => simp [DataJ, isData, strip]
  case stepExp_INJ_ctx2 ih =>
    simp only [DataJ, isData, strip] at ih ⊢
    intro hd; obtain ⟨h1, h2⟩ := ih hd; exact ⟨h1, by rw [h2]⟩
  case stepExp_INJ_ctx3 => simp [DataJ, isData, strip]
  case stepExp_OPT_ctx ih =>
    simp only [DataJ, isData, strip] at ih ⊢
    intro hd; obtain ⟨h1, h2⟩ := ih hd; exact ⟨h1, by rw [h2]⟩
  case stepExp_TUP_ctx =>
    rename_i hn _ ih
    simp only [DataJ, isData, strip, isDataL_iff, stripL_eq] at ih ⊢
    intro hd
    obtain ⟨h1, h2⟩ := ih (hd _ (List.mem_of_getElem? hn))
    exact ⟨all_set hd h1, by rw [map_set_eq strip hn h2]⟩
  case stepExp_LIST_ctx =>
    rename_i hn _ ih
    simp only [DataJ, isData, strip, isDataL_iff, stripL_eq] at ih ⊢
    intro hd
    obtain ⟨h1, h2⟩ := ih (hd _ (List.mem_of_getElem? hn))
    exact ⟨all_set hd h1, by rw [map_set_eq strip hn h2]⟩
  case stepExp_STR =>
    rename_i _ hl' _ _ _
    simp only [DataJ, isData, strip, isDataF_iff, stripF_eq]
    intro hd
    exact ⟨fun f hf => by
      obtain ⟨ef, hef, b, rfl⟩ := mem_zipWith_left hf
      exact hd ef hef, by rw [map_stripFd_zipWith _ hl']⟩
  case stepExp_STR_ctx1 => simp [DataJ, isData, strip]
  case stepExp_STR_ctx2 =>
    rename_i hn _ ih
    simp only [DataJ, isData, strip, isDataF_iff, stripF_eq] at ih ⊢
    intro hd
    obtain ⟨h1, h2⟩ := ih (hd _ (List.mem_of_getElem? hn))
    exact ⟨fun x hx => by
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hd x hx
      · exact h1, by rw [map_set_eq stripFd hn h2]⟩
  case stepExpfield_ctx1 ih =>
    simp only [DataJ, ExpField.e, stripFd, ExpField.a] at ih ⊢
    intro hd; obtain ⟨h1, h2⟩ := ih hd; exact ⟨h1, by rw [h2]⟩
  case stepExpfield_ctx2 => simp [DataJ, ExpField.e, stripFd, ExpField.a]
  case stepArg_EXP_ctx ih =>
    simp only [DataJ] at ih ⊢
    rintro e ⟨⟩ hd
    exact ⟨_, rfl, ih hd⟩
  all_goals first
    | trivial
    | (simp only [DataJ]; done)
    | (simp only [DataJ]; intro hd; simp [isData] at hd)
    | (simp only [DataJ]; intro _ he; simp at he)

theorem data_step {S : Store} {e e' : Exp} (h : Holds Fresh Bi (.stepExp S e (some e')))
    (hd : isData e = true) : isData e' = true ∧ strip e' = strip e :=
  data_stepJ (j := .stepExp S e (some e')) h hd

end

/-! ## Data keeps its shape under substitution -/

section
variable {Fresh : Id → Prop}

def DataS : SJ → Prop
  | .exp _ e e' => isData e = true → isData e' = true ∧ strip e' = strip e
  | .expfield _ f f' => isData f.e = true → isData f'.e = true ∧ stripFd f' = stripFd f
  | .arg _ a a' =>
    ∀ e, a = .exp e → isData e = true → ∃ e', a' = .exp e' ∧ isData e' = true ∧ strip e' = strip e
  | _ => True

theorem map_eq_of_all2 {α β : Type} {f : α → β} {l₁ l₂ : List α} (hl : l₁.length = l₂.length)
    (h : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), f l₂[i] = f l₁[i]) : l₂.map f = l₁.map f :=
  List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simp [h i (by simpa using h₂) (by simpa using h₁)]

theorem all_of_all2 {α : Type} {p : α → Bool} {l₁ l₂ : List α} (hl : l₁.length = l₂.length)
    (h₁ : ∀ x ∈ l₁, p x = true) (h : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), p l₁[i] = true → p l₂[i] = true) :
    ∀ x ∈ l₂, p x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h i (hl ▸ hi) hi (h₁ _ (List.getElem_mem _))

theorem data_substS {j : SJ} (h : SubstR Fresh j) : DataS j := by
  induction h
  case exp_num => simp [DataS]
  case exp_BOOL => simp [DataS]
  case exp_TEXT => simp [DataS]
  case exp_TUP =>
    rename_i hl _ ih
    simp only [DataS, isData, strip, isDataL_iff, stripL_eq] at ih ⊢
    intro hd
    refine ⟨all_of_all2 hl hd fun i h₁ h₂ hx => (ih i h₁ h₂ hx).1, ?_⟩
    rw [map_eq_of_all2 hl fun i h₁ h₂ => (ih i h₁ h₂ (hd _ (List.getElem_mem _))).2]
  case exp_LIST =>
    rename_i hl _ ih
    simp only [DataS, isData, strip, isDataL_iff, stripL_eq] at ih ⊢
    intro hd
    refine ⟨all_of_all2 hl hd fun i h₁ h₂ hx => (ih i h₁ h₂ hx).1, ?_⟩
    rw [map_eq_of_all2 hl fun i h₁ h₂ => (ih i h₁ h₂ (hd _ (List.getElem_mem _))).2]
  case exp_INJ =>
    have ih := ‹DataS (.exp _ _ _)›
    simp only [DataS, isData, strip] at ih ⊢
    intro hd; obtain ⟨h1, h2⟩ := ih hd; exact ⟨h1, by rw [h2]⟩
  case exp_OPT =>
    rename_i eo eo' ho _ ih
    cases eo with
    | none => cases eo' with
      | none => simp [DataS, isData, strip]
      | some _ => simp at ho
    | some e => cases eo' with
      | none => simp at ho
      | some e' =>
        simp only [DataS, isData, strip]
        intro hd; obtain ⟨h1, h2⟩ := ih e e' rfl rfl hd; exact ⟨h1, by rw [h2]⟩
  case exp_STR =>
    rename_i hl _ _ ih
    simp only [DataS, isData, strip, isDataF_iff, stripF_eq] at ih ⊢
    intro hd
    refine ⟨all_of_all2 (p := fun f => isData f.e) hl hd fun i h₁ h₂ hx => (ih i h₁ h₂ hx).1, ?_⟩
    rw [map_eq_of_all2 hl fun i h₁ h₂ => (ih i h₁ h₂ (hd _ (List.getElem_mem _))).2]
  case expfield =>
    have ih := ‹DataS (.exp _ _ _)›
    simp only [DataS, ExpField.e, stripFd, ExpField.a] at ih ⊢
    intro hd; obtain ⟨h1, h2⟩ := ih hd; exact ⟨h1, by rw [h2]⟩
  case arg_EXP ih =>
    simp only [DataS] at ih ⊢
    rintro e ⟨⟩ hd
    exact ⟨_, rfl, ih hd⟩
  all_goals first
    | trivial
    | (simp only [DataS]; done)
    | (simp only [DataS]; intro hd; simp [isData] at hd)
    | (simp only [DataS]; intro _ he; simp at he)

theorem data_subst {s : Subst} {e e' : Exp} (h : SubstR Fresh (.exp s e e')) (hd : isData e = true) :
    isData e' = true ∧ strip e' = strip e :=
  data_substS (j := .exp s e e') h hd

end

/-! ## Values -/

theorem isVal_data : ∀ {v : Exp}, IsVal v → isData v = true
  | _, .num _ => rfl
  | _, .bool _ => rfl
  | _, .text _ => rfl
  | _, .tup vs h => by simpa [isData, isDataL_iff] using fun v hv => isVal_data (h v hv)
  | _, .inj _ _ _ h => by simpa [isData] using isVal_data h
  | _, .opt none _ => rfl
  | _, .opt (some v) h => by simpa [isData] using isVal_data (h v rfl)
  | _, .list vs h => by simpa [isData, isDataL_iff] using fun v hv => isVal_data (h v hv)
  | _, .str _ fs _ hv => by simpa [isData, isDataF_iff] using fun f hf => isVal_data (hv f hf)

theorem sameVal_strip : ∀ {v w : Exp}, SameVal v w → strip v = strip w
  | _, _, .num _ => rfl
  | _, _, .bool _ => rfl
  | _, _, .text _ => rfl
  | _, _, .tup hl h => by
    simp only [strip, stripL_eq, Exp.tup.injEq]
    exact (map_eq_of_all2 hl fun i h₁ h₂ => (sameVal_strip (h i h₁ h₂)).symm).symm
  | _, _, .inj _ _ _ _ h => by simp [strip, sameVal_strip h]
  | _, _, .none => rfl
  | _, _, .some h => by simp [strip, sameVal_strip h]
  | _, _, .list hl h => by
    simp only [strip, stripL_eq, Exp.list.injEq]
    exact (map_eq_of_all2 hl fun i h₁ h₂ => (sameVal_strip (h i h₁ h₂)).symm).symm
  | _, _, .str _ _ hl ha h => by
    simp only [strip, stripF_eq, Exp.str.injEq, true_and]
    refine (map_eq_of_all2 hl fun i h₁ h₂ => ?_).symm
    simp [stripFd, (ha i h₁ h₂).1, sameVal_strip (h i h₁ h₂)]

theorem map_getElem_eq {α β : Type} {f : α → β} {l₁ l₂ : List α} (h : l₁.map f = l₂.map f) :
    l₁.length = l₂.length ∧ ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), f l₁[i] = f l₂[i] := by
  have hl : l₁.length = l₂.length := by simpa using congrArg List.length h
  refine ⟨hl, fun i h₁ h₂ => ?_⟩
  have := congrArg (·[i]?) h
  simpa [h₁, h₂] using this

theorem strip_sameVal : ∀ {v w : Exp}, IsVal v → IsVal w → strip v = strip w → SameVal v w
  | _, _, .num _, .num _, h => by simp [strip] at h; subst h; exact .num _
  | _, _, .bool _, .bool _, h => by simp [strip] at h; subst h; exact .bool _
  | _, _, .text _, .text _, h => by simp [strip] at h; subst h; exact .text _
  | _, _, .tup vs hv, .tup ws hw, h => by
    simp only [strip, stripL_eq, Exp.tup.injEq] at h
    obtain ⟨hl, hi⟩ := map_getElem_eq h
    exact .tup hl fun i h₁ h₂ => strip_sameVal (hv _ (List.getElem_mem _)) (hw _ (List.getElem_mem _)) (hi i h₁ h₂)
  | _, _, .inj _ _ _ hv, .inj _ _ _ hw, h => by
    simp only [strip, Exp.inj.injEq, true_and, and_true] at h
    obtain ⟨rfl, h⟩ := h
    exact .inj _ _ _ _ (strip_sameVal hv hw h)
  | _, _, .opt none _, .opt none _, _ => .none
  | _, _, .opt (some _) hv, .opt (some _) hw, h => by
    simp only [strip, Exp.opt.injEq, Option.some.injEq] at h
    exact .some (strip_sameVal (hv _ rfl) (hw _ rfl) h)
  | _, _, .opt none _, .opt (some _) _, h => by simp [strip] at h
  | _, _, .opt (some _) _, .opt none _, h => by simp [strip] at h
  | _, _, .list vs hv, .list ws hw, h => by
    simp only [strip, stripL_eq, Exp.list.injEq] at h
    obtain ⟨hl, hi⟩ := map_getElem_eq h
    exact .list hl fun i h₁ h₂ => strip_sameVal (hv _ (List.getElem_mem _)) (hw _ (List.getElem_mem _)) (hi i h₁ h₂)
  | _, _, .str _ fs hq hv, .str _ gs hq' hw, h => by
    simp only [strip, stripF_eq, Exp.str.injEq, true_and] at h
    obtain ⟨hl, hi⟩ := map_getElem_eq h
    refine .str _ _ hl (fun i h₁ h₂ => ?_) (fun i h₁ h₂ => ?_)
    · have := hi i h₁ h₂
      simp only [stripFd, ExpField.mk.injEq, and_true] at this
      exact ⟨this.1, by rw [hq _ (List.getElem_mem _), hq' _ (List.getElem_mem _)]⟩
    · have := hi i h₁ h₂
      simp only [stripFd, ExpField.mk.injEq, and_true] at this
      exact strip_sameVal (hv _ (List.getElem_mem _)) (hw _ (List.getElem_mem _)) this.2
  | _, _, .num _, .bool _, h | _, _, .num _, .text _, h | _, _, .num _, .tup _ _, h
  | _, _, .num _, .inj _ _ _ _, h | _, _, .num _, .opt _ _, h | _, _, .num _, .list _ _, h
  | _, _, .num _, .str _ _ _ _, h
  | _, _, .bool _, .num _, h | _, _, .bool _, .text _, h | _, _, .bool _, .tup _ _, h
  | _, _, .bool _, .inj _ _ _ _, h | _, _, .bool _, .opt _ _, h | _, _, .bool _, .list _ _, h
  | _, _, .bool _, .str _ _ _ _, h
  | _, _, .text _, .num _, h | _, _, .text _, .bool _, h | _, _, .text _, .tup _ _, h
  | _, _, .text _, .inj _ _ _ _, h | _, _, .text _, .opt _ _, h | _, _, .text _, .list _ _, h
  | _, _, .text _, .str _ _ _ _, h
  | _, _, .tup _ _, .num _, h | _, _, .tup _ _, .bool _, h | _, _, .tup _ _, .text _, h
  | _, _, .tup _ _, .inj _ _ _ _, h | _, _, .tup _ _, .opt _ _, h | _, _, .tup _ _, .list _ _, h
  | _, _, .tup _ _, .str _ _ _ _, h
  | _, _, .inj _ _ _ _, .num _, h | _, _, .inj _ _ _ _, .bool _, h | _, _, .inj _ _ _ _, .text _, h
  | _, _, .inj _ _ _ _, .tup _ _, h | _, _, .inj _ _ _ _, .opt _ _, h | _, _, .inj _ _ _ _, .list _ _, h
  | _, _, .inj _ _ _ _, .str _ _ _ _, h
  | _, _, .opt _ _, .num _, h | _, _, .opt _ _, .bool _, h | _, _, .opt _ _, .text _, h
  | _, _, .opt _ _, .tup _ _, h | _, _, .opt _ _, .inj _ _ _ _, h | _, _, .opt _ _, .list _ _, h
  | _, _, .opt _ _, .str _ _ _ _, h
  | _, _, .list _ _, .num _, h | _, _, .list _ _, .bool _, h | _, _, .list _ _, .text _, h
  | _, _, .list _ _, .tup _ _, h | _, _, .list _ _, .inj _ _ _ _, h | _, _, .list _ _, .opt _ _, h
  | _, _, .list _ _, .str _ _ _ _, h
  | _, _, .str _ _ _ _, .num _, h | _, _, .str _ _ _ _, .bool _, h | _, _, .str _ _ _ _, .text _, h
  | _, _, .str _ _ _ _, .tup _ _, h | _, _, .str _ _ _ _, .inj _ _ _ _, h
  | _, _, .str _ _ _ _, .opt _ _, h | _, _, .str _ _ _ _, .list _ _, h => by
    first | (cases ‹Option Exp› <;> simp [strip] at h) | simp [strip] at h

/-! ## Patterns, and how matching decomposes them -/

mutual
/-- The shape of a pattern: data without records (`STR` patterns are not used). -/
def isPat : Exp → Bool
  | .num _ | .bool _ | .text _ => true
  | .tup es => isPatL es
  | .inj _ _ e _ => isPat e
  | .opt none => true
  | .opt (some e) => isPat e
  | .list es => isPatL es
  | _ => false
def isPatL : List Exp → Bool
  | [] => true
  | e :: es => isPat e && isPatL es
end

theorem isPatL_iff : ∀ {es : List Exp}, isPatL es = true ↔ ∀ e ∈ es, isPat e = true
  | [] => by simp [isPatL]
  | e :: es => by simp [isPatL, isPatL_iff]

def PatE (e : Exp) : Prop := isData e = true ∧ isPat (strip e) = true

/-- A pair of two data expressions (a matched value and a pattern). -/
def DD (p : Exp × Exp) : Prop := isData p.1 = true ∧ isData p.2 = true

def stripA : Arg → Arg
  | .exp e => .exp (strip e)
  | a => a

def DDA (p : ArgMatch) : Prop := ∃ e e', p = (.exp e, .exp e') ∧ DD (e, e')
def PatA (p : ArgMatch) : Prop := ∃ e', p.2 = .exp e' ∧ PatE e'

theorem map_eq_of_zip {α β : Type} {f : α → β} : ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
    (∀ p ∈ l₁.zip l₂, f p.1 = f p.2) → l₁.map f = l₂.map f
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hl, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp [h.1, map_eq_of_zip (by simpa using hl) h.2]

theorem zip_of_map_eq {α β : Type} {f : α → β} : ∀ {l₁ l₂ : List α},
    l₁.map f = l₂.map f → ∀ p ∈ l₁.zip l₂, f p.1 = f p.2
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨h.1, zip_of_map_eq h.2⟩

theorem mem_zip_fst {α : Type} {l₁ l₂ : List α} {p : α × α} (h : p ∈ l₁.zip l₂) : p.1 ∈ l₁ :=
  (List.of_mem_zip h).1

theorem mem_zip_snd {α : Type} {l₁ l₂ : List α} {p : α × α} (h : p ∈ l₁.zip l₂) : p.2 ∈ l₂ :=
  (List.of_mem_zip h).2

section
variable {Fresh : Id → Prop} {Bi : Builtins}

/-- A matching step on data pairs gives data pairs. If moreover the pattern sides are patterns
(`PatE`), so are the new ones, and the new pairs match only if the old ones do. -/
def DecJ : J → Prop
  | .stepExpmatchPlain _ ems (some ems') =>
    (∀ p ∈ ems, DD p) → (∀ p ∈ ems', DD p) ∧ ((∀ p ∈ ems, PatE p.2) → (∀ p ∈ ems', PatE p.2) ∧
      ((∀ p ∈ ems', strip p.1 = strip p.2) → ∀ p ∈ ems, strip p.1 = strip p.2))
  | .stepExpmatch _ qs ems _ qs' (some ems') => qs = [] → (∀ p ∈ ems, DD p) →
    qs' = [] ∧ (∀ p ∈ ems', DD p) ∧ ((∀ p ∈ ems, PatE p.2) → (∀ p ∈ ems', PatE p.2) ∧
      ((∀ p ∈ ems', strip p.1 = strip p.2) → ∀ p ∈ ems, strip p.1 = strip p.2))
  | .stepArgmatchPlain _ ams (some ams') =>
    (∀ p ∈ ams, DDA p) → (∀ p ∈ ams', DDA p) ∧ ((∀ p ∈ ams, PatA p) → (∀ p ∈ ams', PatA p) ∧
      ((∀ p ∈ ams', stripA p.1 = stripA p.2) → ∀ p ∈ ams, stripA p.1 = stripA p.2))
  | .stepArgmatch _ qs ams _ qs' (some ams') => qs = [] → (∀ p ∈ ams, DDA p) →
    qs' = [] ∧ (∀ p ∈ ams', DDA p) ∧ ((∀ p ∈ ams, PatA p) → (∀ p ∈ ams', PatA p) ∧
      ((∀ p ∈ ams', stripA p.1 = stripA p.2) → ∀ p ∈ ams, stripA p.1 = stripA p.2))
  | _ => True

theorem patE_of_strip {e e' : Exp} (h : PatE e) (hd : isData e' = true) (hs : strip e' = strip e) :
    PatE e' := ⟨hd, hs ▸ h.2⟩

theorem subst_pairs {s : Subst} {ems₂ ems₂' : List ExpMatch} (hl : ems₂.length = ems₂'.length)
    (h₂ : All2 (fun a b => SubstR Fresh (.exp s a.1 b.1)) ems₂ ems₂')
    (h₃ : All2 (fun a b => SubstR Fresh (.exp s a.2 b.2)) ems₂ ems₂') (hd : ∀ p ∈ ems₂, DD p) :
    (∀ p ∈ ems₂', DD p) ∧ ((∀ p ∈ ems₂, PatE p.2) → (∀ p ∈ ems₂', PatE p.2) ∧
      ((∀ p ∈ ems₂', strip p.1 = strip p.2) → ∀ p ∈ ems₂, strip p.1 = strip p.2)) := by
  have key : ∀ i (h₁ : i < ems₂.length) (h₂' : i < ems₂'.length),
      isData ems₂'[i].1 = true ∧ isData ems₂'[i].2 = true ∧
      strip ems₂'[i].1 = strip ems₂[i].1 ∧ strip ems₂'[i].2 = strip ems₂[i].2 := fun i h₁ h₂' => by
    have hd' := hd _ (List.getElem_mem (h := h₁))
    obtain ⟨a1, a2⟩ := data_subst (h₂ i h₁ h₂') hd'.1
    obtain ⟨b1, b2⟩ := data_subst (h₃ i h₁ h₂') hd'.2
    exact ⟨a1, b1, a2, b2⟩
  refine ⟨fun p hp => ?_, fun hP => ⟨fun p hp => ?_, fun h p hp => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨(key i (hl ▸ hi) hi).1, (key i (hl ▸ hi) hi).2.1⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact patE_of_strip (hP _ (List.getElem_mem (h := hl ▸ hi))) (key i (hl ▸ hi) hi).2.1
      (key i (hl ▸ hi) hi).2.2.2
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨_, _, e1, e2⟩ := key i hi (hl ▸ hi)
    rw [← e1, ← e2]
    exact h _ (List.getElem_mem _)

theorem subst_pairsA {s : Subst} {ams₂ ams₂' : List ArgMatch} (hl : ams₂.length = ams₂'.length)
    (h₂ : All2 (fun a b => SubstR Fresh (.arg s a.1 b.1)) ams₂ ams₂')
    (h₃ : All2 (fun a b => SubstR Fresh (.arg s a.2 b.2)) ams₂ ams₂') (hd : ∀ p ∈ ams₂, DDA p) :
    (∀ p ∈ ams₂', DDA p) ∧ ((∀ p ∈ ams₂, PatA p) → (∀ p ∈ ams₂', PatA p) ∧
      ((∀ p ∈ ams₂', stripA p.1 = stripA p.2) → ∀ p ∈ ams₂, stripA p.1 = stripA p.2)) := by
  have key : ∀ i (h₁ : i < ams₂.length) (h₂' : i < ams₂'.length), ∃ e e' f f',
      ams₂[i] = (.exp e, .exp e') ∧ ams₂'[i] = (.exp f, .exp f') ∧ DD (f, f') ∧
      strip f = strip e ∧ strip f' = strip e' := by
    intro i h₁ h₂'
    obtain ⟨e, e', he, hd'⟩ := hd _ (List.getElem_mem (h := h₁))
    obtain ⟨f, hf, f1, f2⟩ := data_substS (h₂ i h₁ h₂') e (by rw [he]) hd'.1
    obtain ⟨f', hf', f1', f2'⟩ := data_substS (h₃ i h₁ h₂') e' (by rw [he]) hd'.2
    exact ⟨e, e', f, f', he, Prod.ext hf hf', ⟨f1, f1'⟩, f2, f2'⟩
  refine ⟨fun p hp => ?_, fun hP => ⟨fun p hp => ?_, fun h p hp => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨_, _, f, f', _, h2, hd2, _⟩ := key i (hl ▸ hi) hi
    exact ⟨f, f', h2, hd2⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨e, e', f, f', h1, h2, hd2, _, s2⟩ := key i (hl ▸ hi) hi
    obtain ⟨g, hg, hpg⟩ := hP _ (List.getElem_mem (h := hl ▸ hi))
    rw [h1] at hg; cases hg
    exact ⟨f', by rw [h2], patE_of_strip hpg hd2.2 s2⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨e, e', f, f', h1, h2, _, s1, s2⟩ := key i hi (hl ▸ hi)
    have := h _ (List.getElem_mem (h := hl ▸ hi))
    rw [h2] at this
    rw [h1]
    simpa [stripA, s1, s2] using this

theorem dd_zip {es es' : List Exp} (h₁ : ∀ e ∈ es, isData e = true)
    (h₂ : ∀ e ∈ es', isData e = true) : ∀ p ∈ es.zip es', DD p := fun _ hp =>
  ⟨h₁ _ (mem_zip_fst hp), h₂ _ (mem_zip_snd hp)⟩

theorem dec_stepJ {j : J} (h : Holds Fresh Bi j) : DecJ j := by
  induction h
  case stepExpmatchPlain_ctx1 h _ =>
    simp only [DecJ, List.forall_mem_singleton]
    intro ⟨hd, hp⟩
    obtain ⟨h1, h2⟩ := data_step h hd
    exact ⟨⟨h1, hp⟩, fun hP => ⟨hP, fun h' => by rw [← h2]; exact h'⟩⟩
  case stepExpmatchPlain_ctx2 h _ =>
    simp only [DecJ, List.forall_mem_singleton]
    intro ⟨hd, hp⟩
    obtain ⟨h1, h2⟩ := data_step h hp
    exact ⟨⟨hd, h1⟩, fun hP => ⟨patE_of_strip hP h1 h2, fun h' => by rw [← h2]; exact h'⟩⟩
  case stepExpmatchPlain_eq h =>
    simp only [DecJ, List.forall_mem_singleton]
    exact fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => sameVal_strip h⟩⟩
  case stepExpmatchPlain_TUP hl =>
    simp only [DecJ, List.forall_mem_singleton]
    rintro ⟨hd, hd'⟩
    simp only [isData, isDataL_iff] at hd hd'
    refine ⟨dd_zip hd hd', fun ⟨_, hp⟩ => ⟨fun q hq => ⟨hd' _ (mem_zip_snd hq), ?_⟩, fun h => ?_⟩⟩
    · simp only [strip, stripL_eq, isPat, isPatL_iff, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hp
      exact hp _ (mem_zip_snd hq)
    · simp only [strip, stripL_eq]; rw [map_eq_of_zip hl h]
  case stepExpmatchPlain_LIST_good hl =>
    simp only [DecJ, List.forall_mem_singleton]
    rintro ⟨hd, hd'⟩
    simp only [isData, isDataL_iff] at hd hd'
    refine ⟨dd_zip hd hd', fun ⟨_, hp⟩ => ⟨fun q hq => ⟨hd' _ (mem_zip_snd hq), ?_⟩, fun h => ?_⟩⟩
    · simp only [strip, stripL_eq, isPat, isPatL_iff, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hp
      exact hp _ (mem_zip_snd hq)
    · simp only [strip, stripL_eq]; rw [map_eq_of_zip hl h]
  case stepExpmatchPlain_INJ_good h =>
    subst h
    simp only [DecJ, List.forall_mem_singleton]
    rintro ⟨hd, hd'⟩
    simp only [isData] at hd hd'
    exact ⟨⟨hd, hd'⟩, fun ⟨_, hp⟩ => ⟨⟨hd', by simpa [strip, isPat] using hp⟩,
      fun h => by simp [strip, h]⟩⟩
  case stepExpmatchPlain_OPT_good_none => simp [DecJ, strip]
  case stepExpmatchPlain_OPT_good_some =>
    simp only [DecJ, List.forall_mem_singleton]
    rintro ⟨hd, hd'⟩
    simp only [isData] at hd hd'
    exact ⟨⟨hd, hd'⟩, fun ⟨_, hp⟩ => ⟨⟨hd', by simpa [strip, isPat] using hp⟩,
      fun h => by simp [strip, h]⟩⟩
  case stepExpmatchPlain_STR hl hm =>
    simp only [DecJ, List.forall_mem_singleton]
    rintro ⟨hd, hd'⟩
    simp only [isData, isDataF_iff] at hd hd'
    refine ⟨fun q hq => ⟨?_, ?_⟩, fun ⟨_, hp⟩ => by simp [strip, isPat] at hp⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      simp only [List.getElem_zip]
      have hi' := List.lt_length_left_of_zip hi
      exact hd _ (hm i (hl ▸ hi') hi')
    · have := mem_zip_snd hq
      obtain ⟨f, hf, he⟩ := List.mem_map.mp this
      rw [← he]; exact hd' f hf
  case stepExpmatch_plain ih =>
    simp only [DecJ] at ih ⊢
    intro hq hd
    exact ⟨hq, ih hd⟩
  case stepExpmatch_ctx =>
    rename_i _ hl _ hl' h₂ h₃ ih
    simp only [DecJ] at ih ⊢
    intro hq hd
    simp only [List.append_eq_nil_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    have hq₂' := List.length_eq_zero_iff.mp hl.symm
    obtain ⟨hq', hd', hb⟩ := ih rfl (by simpa using hd _ (by simp))
    obtain ⟨hs1, hs2⟩ := subst_pairs hl' h₂ h₃ (fun p hp => hd p (by simp [hp]))
    refine ⟨by simp [hq', hq₂'], ?_, fun hP => ?_⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · exact hd p (by simp [hp])
      · exact hd' p hp
      · exact hs1 p hp
    · obtain ⟨hb1, hb2⟩ := hb (by simpa using hP _ (by simp))
      obtain ⟨hs3, hs4⟩ := hs2 (fun p hp => hP p (by simp [hp]))
      refine ⟨fun p hp => ?_, fun h p hp => ?_⟩
      · simp only [List.mem_append] at hp
        rcases hp with (hp | hp) | hp
        · exact hP p (by simp [hp])
        · exact hb1 p hp
        · exact hs3 p hp
      · simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · exact h p (by simp [hp])
        · exact hb2 (fun p hp => h p (by simp [hp])) _ (by simp)
        · exact hs4 (fun p hp => h p (by simp [hp])) p hp
  case stepArgmatchPlain_ctx1 h _ =>
    simp only [DecJ, List.forall_mem_singleton]
    rintro ⟨e, e', he, hd, hd'⟩
    cases he
    obtain ⟨f, rfl, h1, h2⟩ := data_stepJ h e rfl hd
    exact ⟨⟨f, e', rfl, h1, hd'⟩, fun hP => ⟨hP, fun h' => by simpa [stripA, h2] using h'⟩⟩
  case stepArgmatchPlain_ctx2 h _ =>
    simp only [DecJ, List.forall_mem_singleton]
    rintro ⟨e, e', he, hd, hd'⟩
    cases he
    obtain ⟨f, rfl, h1, h2⟩ := data_stepJ h e' rfl hd'
    refine ⟨⟨e, f, rfl, hd, h1⟩, fun ⟨g, hg, hp⟩ => ⟨⟨f, rfl, ?_⟩, fun h' => by simpa [stripA, h2] using h'⟩⟩
    cases hg
    exact patE_of_strip hp h1 h2
  case stepArgmatch_plain ih =>
    simp only [DecJ] at ih ⊢
    intro hq hd
    exact ⟨hq, ih hd⟩
  case stepArgmatch_ctx =>
    rename_i _ hl _ hl' h₂ h₃ ih
    simp only [DecJ] at ih ⊢
    intro hq hd
    simp only [List.append_eq_nil_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    have hq₂' := List.length_eq_zero_iff.mp hl.symm
    obtain ⟨hq', hd', hb⟩ := ih rfl (by simpa using hd _ (by simp))
    obtain ⟨hs1, hs2⟩ := subst_pairsA hl' h₂ h₃ (fun p hp => hd p (by simp [hp]))
    refine ⟨by simp [hq', hq₂'], ?_, fun hP => ?_⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · exact hd p (by simp [hp])
      · exact hd' p hp
      · exact hs1 p hp
    · obtain ⟨hb1, hb2⟩ := hb (by simpa using hP _ (by simp))
      obtain ⟨hs3, hs4⟩ := hs2 (fun p hp => hP p (by simp [hp]))
      refine ⟨fun p hp => ?_, fun h p hp => ?_⟩
      · simp only [List.mem_append] at hp
        rcases hp with (hp | hp) | hp
        · exact hP p (by simp [hp])
        · exact hb1 p hp
        · exact hs3 p hp
      · simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · exact h p (by simp [hp])
        · exact hb2 (fun p hp => h p (by simp [hp])) _ (by simp)
        · exact hs4 (fun p hp => h p (by simp [hp])) p hp
  case stepArgmatch_EXP_exp ih =>
    simp only [DecJ] at ih ⊢
    intro hq hd
    obtain ⟨e, e', he, hd'⟩ := hd _ (List.mem_singleton_self _)
    cases he
    obtain ⟨hq', hd'', hb⟩ := ih hq (by simpa using hd')
    refine ⟨hq', fun p hp => ?_, fun hP => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
      exact ⟨m.1, m.2, rfl, hd'' m hm⟩
    · obtain ⟨g, hg, hp⟩ := hP _ (List.mem_singleton_self _)
      cases hg
      obtain ⟨hb1, hb2⟩ := hb (by simpa using hp)
      refine ⟨fun q hq => ?_, fun h q hq => ?_⟩
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
        exact ⟨m.2, rfl, hb1 m hm⟩
      · cases List.mem_singleton.mp hq
        have := hb2 (fun m hm => by simpa [stripA] using h _ (List.mem_map_of_mem hm)) _
          (List.mem_singleton_self _)
        simpa [stripA] using this
  all_goals first
    | trivial
    | (simp only [DecJ]; done)
    | (simp only [DecJ, List.forall_mem_singleton]; rintro ⟨_, hd'⟩; simp [isData] at hd')
    | (simp only [DecJ]; intro hq; simp at hq)
    | (simp only [DecJ]; intro _ hd;
       have := hd _ (List.mem_singleton_self _)
       simp [DD, isData] at this)

end

/-! ## The invariant of a call -/

def ArgD (a : Arg) : Prop := ∃ e, a = .exp e ∧ isData e = true
def ArgP (a : Arg) : Prop := ∃ e, a = .exp e ∧ PatE e

theorem argP_d {a : Arg} (h : ArgP a) : ArgD a := let ⟨e, he, hp⟩ := h; ⟨e, he, hp.1⟩

section
variable (Res : Exp → Prop)

mutual
/-- Expressions reachable from a call whose values all satisfy `Res`: a result, or a `MATCH`
on data arguments whose clauses are good. -/
inductive Good : Exp → Prop
  | res {e : Exp} (h : Res e) : Good e
  | mtch {bs : List Arg} {cls : List Clause} (hb : ∀ a ∈ bs, ArgD a) (hc : ∀ c ∈ cls, CG bs c) :
      Good (.match_ bs cls)
/-- A good clause for the arguments `bs`: no quantifiers, no premises, and its body is good
either unconditionally (a fallback clause) or if its patterns match `bs` up to shape. -/
inductive CG : List Arg → Clause → Prop
  | uncond {bs ps : List Arg} {r : Exp} (hl : ps.length = bs.length) (hp : ∀ a ∈ ps, ArgD a)
      (h : Good r) : CG bs (.mk [] ps (.mk r []))
  | cond {bs ps : List Arg} {r : Exp} (hl : ps.length = bs.length) (hp : ∀ a ∈ ps, ArgP a)
      (h : bs.map stripA = ps.map stripA → Good r) : CG bs (.mk [] ps (.mk r []))
end

end

section
variable {Fresh : Id → Prop} {Bi : Builtins} {Res : Exp → Prop}
  (hR : ∀ {e}, Res e → isData e = true)
  (hR' : ∀ {e e'}, Res e → isData e' = true → strip e' = strip e → Res e')
include hR hR'

omit hR in
theorem good_data {e e' : Exp} (hg : Good Res e) (hd : isData e = true) (hd' : isData e' = true)
    (hs : strip e' = strip e) : Good Res e' := by
  cases hg with
  | res h => exact .res (hR' h hd' hs)
  | mtch => simp [isData] at hd

omit hR hR' in
theorem cg_args {bs bs' : List Arg} {c : Clause} (hc : CG Res bs c)
    (h : bs'.map stripA = bs.map stripA) : CG Res bs' c := by
  have hl : bs'.length = bs.length := by simpa using congrArg List.length h
  cases hc with
  | uncond hl' hp hg => exact .uncond (hl'.trans hl.symm) hp hg
  | cond hl' hp hg => exact .cond (hl'.trans hl.symm) hp (fun h' => hg (h.symm.trans h'))

omit hR hR' in
theorem argD_step {S : Store} {a a' : Arg} (h : Holds Fresh Bi (.stepArg S a (some a')))
    (ha : ArgD a) : ArgD a' ∧ stripA a' = stripA a := by
  obtain ⟨e, rfl, hd⟩ := ha
  obtain ⟨e', rfl, h1, h2⟩ := data_stepJ h e rfl hd
  exact ⟨⟨e', rfl, h1⟩, by simp [stripA, h2]⟩

omit hR hR' in
theorem argP_step {S : Store} {a a' : Arg} (h : Holds Fresh Bi (.stepArg S a (some a')))
    (ha : ArgP a) : ArgP a' ∧ stripA a' = stripA a := by
  obtain ⟨e, rfl, hp⟩ := ha
  obtain ⟨e', rfl, h1, h2⟩ := data_stepJ h e rfl hp.1
  exact ⟨⟨e', rfl, patE_of_strip hp h1 h2⟩, by simp [stripA, h2]⟩

omit hR hR' in
theorem argD_subst {s : Subst} {a a' : Arg} (h : SubstR Fresh (.arg s a a')) (ha : ArgD a) :
    ArgD a' ∧ stripA a' = stripA a := by
  obtain ⟨e, rfl, hd⟩ := ha
  obtain ⟨e', rfl, h1, h2⟩ := data_substS h e rfl hd
  exact ⟨⟨e', rfl, h1⟩, by simp [stripA, h2]⟩

omit hR hR' in
theorem argP_subst {s : Subst} {a a' : Arg} (h : SubstR Fresh (.arg s a a')) (ha : ArgP a) :
    ArgP a' ∧ stripA a' = stripA a := by
  obtain ⟨e, rfl, hp⟩ := ha
  obtain ⟨e', rfl, h1, h2⟩ := data_substS h e rfl hp.1
  exact ⟨⟨e', rfl, patE_of_strip hp h1 h2⟩, by simp [stripA, h2]⟩

omit hR hR' in
/-- Substituting into argument lists keeps the property and the shapes. -/
theorem args_subst {P : Arg → Prop} {s : Subst} {as as' : List Arg} (hl : as.length = as'.length)
    (h : All2 (fun a b => SubstR Fresh (.arg s a b)) as as') (ha : ∀ a ∈ as, P a)
    (hP : ∀ {a a'}, SubstR Fresh (.arg s a a') → P a → P a' ∧ stripA a' = stripA a) :
    (∀ a ∈ as', P a) ∧ as'.map stripA = as.map stripA := by
  refine ⟨fun a hb => ?_, map_eq_of_all2 hl fun i h₁ h₂ => (hP (h i h₁ h₂) (ha _ (List.getElem_mem _))).2⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact (hP (h i (hl ▸ hi) hi) (ha _ (List.getElem_mem _))).1

omit hR hR' in
theorem refreshParams_nil {qs' : List Param} {s : Subst}
    (h : SubstR Fresh (.refreshParams [] qs' s)) : qs' = [] := by
  cases h; rfl

omit hR hR' in
theorem refreshPrems_nil {prs' : List Prem} {s : Subst}
    (h : SubstR Fresh (.refreshPrems [] prs' s)) : prs' = [] := by
  cases h; rfl

omit hR in
theorem good_of_subst_or {s : Subst} {r r' : Exp} (h : SubstR Fresh (.exp s r r'))
    (ih : isData r = false → Good Res r → Good Res r') (hg : Good Res r) : Good Res r' := by
  by_cases hd : isData r = true
  · obtain ⟨h1, h2⟩ := data_subst h hd
    exact good_data hR' hg hd h1 h2
  · exact ih (by simpa using hd) hg

omit hR in
theorem good_of_step_or {S : Store} {r r' : Exp} (h : Holds Fresh Bi (.stepExp S r (some r')))
    (ih : isData r = false → Good Res r → Good Res r') (hg : Good Res r) : Good Res r' := by
  by_cases hd : isData r = true
  · obtain ⟨h1, h2⟩ := data_step h hd
    exact good_data hR' hg hd h1 h2
  · exact ih (by simpa using hd) hg

/-- What substitution does to good expressions and clauses. -/
def GoodS (Res : Exp → Prop) : SJ → Prop
  | .exp _ e e' => isData e = false → Good Res e → Good Res e'
  | .clause _ c c' => ∀ bs, CG Res bs c → CG Res bs c'
  | .expprems _ ep ep' => ∀ r, ep = .mk r [] → ∃ r', ep' = .mk r' [] ∧ (Good Res r → Good Res r')
  | _ => True

theorem good_substS {j : SJ} (h : SubstR Fresh j) : GoodS Res j := by
  induction h
  case exp_MATCH =>
    rename_i hl h₁ hl' _ _ ih
    simp only [GoodS] at ih ⊢
    intro _ hg
    cases hg with
    | mtch hb hc =>
      obtain ⟨hb', hs⟩ := args_subst hl h₁ hb argD_subst
      refine .mtch hb' fun c' hc' => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
      exact cg_args (ih i (hl' ▸ hi) hi _ (hc _ (List.getElem_mem _))) hs
    | res h' => simp [hR h'] at *
  case clause =>
    rename_i h₁ _ hl _ hl' h₃ _ _ _ _ ih
    simp only [GoodS] at ih ⊢
    intro bs hc
    cases hc with
    | uncond hl₀ hp hg =>
      obtain rfl := refreshParams_nil h₁
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      obtain ⟨hp', hs⟩ := args_subst hl' h₃ hp argD_subst
      obtain ⟨r', rfl, hr⟩ := ih _ rfl
      exact .uncond (by simpa [← hl'] using hl₀) hp' (hr hg)
    | cond hl₀ hp hg =>
      obtain rfl := refreshParams_nil h₁
      obtain rfl := List.length_eq_zero_iff.mp hl.symm
      obtain ⟨hp', hs⟩ := args_subst hl' h₃ hp argP_subst
      obtain ⟨r', rfl, hr⟩ := ih _ rfl
      exact .cond (by simpa [← hl'] using hl₀) hp' (fun h' => hr (hg (h'.trans hs)))
  case expprems =>
    rename_i h₁ h₂ hl _ _ ih _
    simp only [GoodS] at ih ⊢
    rintro r ⟨⟩
    obtain rfl := refreshPrems_nil h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    exact ⟨_, rfl, good_of_subst_or hR' h₂ ih⟩
  all_goals first
    | trivial
    | (simp only [GoodS]; done)
    | (simp only [GoodS]; intro hd hg; cases hg with | res h => simp [hR h] at hd)

theorem good_subst {s : Subst} {e e' : Exp} (h : SubstR Fresh (.exp s e e')) (hg : Good Res e) :
    Good Res e' := by
  by_cases hd : isData e = true
  · obtain ⟨h1, h2⟩ := data_subst h hd
    exact good_data hR' hg hd h1 h2
  · exact good_substS hR hR' (j := .exp s e e') h (by simpa using hd) hg

theorem expprems_nil {s : Subst} {r : Exp} {ep' : ExpPrems}
    (h : SubstR Fresh (.expprems s (.mk r []) ep')) :
    ∃ r', ep' = .mk r' [] ∧ (Good Res r → Good Res r') :=
  good_substS hR hR' (j := .expprems s (.mk r []) ep') h r rfl

omit hR hR' in
theorem no_stepPrems_nil {S : Store} {l : List Prem} {s : Subst} {r}
    (h : Holds Fresh Bi (.stepPrems S l s r)) (hl : l = []) : False := by
  cases h <;> simp at hl

/-- What a step does to good expressions and clauses. -/
def GoodJ (Res : Exp → Prop) : J → Prop
  | .stepExp _ e (some e') => isData e = false → Good Res e → Good Res e'
  | .stepClause _ c (some c') => ∀ bs, CG Res bs c → CG Res bs c'
  | _ => True

omit hR hR' in
theorem pairs_zip {bs ps : List Arg} (hb : ∀ a ∈ bs, ArgD a) (hp : ∀ a ∈ ps, ArgD a) :
    ∀ p ∈ bs.zip ps, DDA p := by
  intro p hp'
  obtain ⟨e, he, hd⟩ := hb _ (mem_zip_fst hp')
  obtain ⟨e', he', hd'⟩ := hp _ (mem_zip_snd hp')
  exact ⟨e, e', Prod.ext he he', hd, hd'⟩

theorem good_stepJ {j : J} (h : Holds Fresh Bi j) : GoodJ Res j := by
  induction h
  case stepExp_MATCH_match =>
    rename_i hl h₁ h₂ _
    simp only [GoodJ]
    intro _ hg
    cases hg with
    | res h' => exact absurd (hR h') (by simp [isData])
    | mtch hb hc =>
      have hc₀ := hc _ (List.mem_cons_self ..)
      have hrest : Good Res (.match_ _ _) := .mtch hb fun c hc' => hc c (List.mem_cons_of_mem _ hc')
      have hdec := dec_stepJ h₁
      simp only [DecJ] at hdec
      cases hc₀ with
      | uncond hl₀ hp hgr =>
        obtain ⟨hq', hdd, _⟩ := hdec rfl (pairs_zip hb hp)
        subst hq'
        obtain ⟨r', rfl, hr⟩ := expprems_nil hR hR' h₂
        refine .mtch (fun a ha => ?_) fun c hc' => ?_
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
          obtain ⟨e, e', rfl, hd, _⟩ := hdd m hm
          exact ⟨e, rfl, hd⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl
          · refine .uncond (by simp) (fun a ha => ?_) (hr hgr)
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
            obtain ⟨e, e', rfl, _, hd⟩ := hdd m hm
            exact ⟨e', rfl, hd⟩
          · refine .uncond rfl (fun a ha => ?_) hrest
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
            obtain ⟨e, e', rfl, hd, _⟩ := hdd m hm
            exact ⟨e, rfl, hd⟩
      | cond hl₀ hp hgr =>
        obtain ⟨hq', hdd, hpat⟩ := hdec rfl (pairs_zip hb fun a ha => argP_d (hp a ha))
        subst hq'
        obtain ⟨hpat', hback⟩ := hpat fun p hp' => by
          obtain ⟨e', he', hpe⟩ := hp _ (mem_zip_snd hp')
          exact ⟨e', he', hpe⟩
        obtain ⟨r', rfl, hr⟩ := expprems_nil hR hR' h₂
        refine .mtch (fun a ha => ?_) fun c hc' => ?_
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
          obtain ⟨e, e', rfl, hd, _⟩ := hdd m hm
          exact ⟨e, rfl, hd⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl
          · refine .cond (by simp) (fun a ha => ?_) (fun hm => hr (hgr ?_))
            · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp ha
              obtain ⟨e', he', hpe⟩ := hpat' m hm'
              exact ⟨e', he', hpe⟩
            · have := hback (by
                intro m hm'
                simp only [List.map_map] at hm
                exact List.map_inj_left.mp hm m hm')
              exact map_eq_of_zip (hl.trans (by simp)) this
          · refine .uncond rfl (fun a ha => ?_) hrest
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
            obtain ⟨e, e', rfl, hd, _⟩ := hdd m hm
            exact ⟨e, rfl, hd⟩
  case stepExp_MATCH_match_fail =>
    simp only [GoodJ]
    intro _ hg
    cases hg with
    | res h' => exact absurd (hR h') (by simp [isData])
    | mtch hb hc => exact .mtch hb fun c hc' => hc c (List.mem_cons_of_mem _ hc')
  case stepExp_MATCH_guess =>
    rename_i _ hl h₂ h₃ _ _ _ _ _ _ _ _ _
    simp only [GoodJ]
    intro _ hg
    cases hg with
    | res h' => exact absurd (hR h') (by simp [isData])
    | mtch hb hc =>
      refine .mtch hb fun c hc' => ?_
      rcases List.mem_cons.mp hc' with rfl | hc'
      · cases hc _ (List.mem_cons_self ..) with
        | uncond hl₀ hp hgr =>
          obtain ⟨hp', hs⟩ := args_subst hl h₂ hp argD_subst
          obtain ⟨r', he, hr⟩ := expprems_nil hR hR' h₃; cases he
          exact .uncond (by simpa [← hl] using hl₀) hp' (hr hgr)
        | cond hl₀ hp hgr =>
          obtain ⟨hp', hs⟩ := args_subst hl h₂ hp argP_subst
          obtain ⟨r', he, hr⟩ := expprems_nil hR hR' h₃; cases he
          exact .cond (by simpa [← hl] using hl₀) hp' (fun h' => hr (hgr (h'.trans hs)))
      · exact hc c (List.mem_cons_of_mem _ hc')
  case stepExp_MATCH_true =>
    simp only [GoodJ]
    intro _ hg
    cases hg with
    | res h' => exact absurd (hR h') (by simp [isData])
    | mtch hb hc =>
      cases hc _ (List.mem_cons_self ..) with
      | uncond _ _ hgr => exact hgr
      | cond _ _ hgr => exact hgr rfl
  case stepExp_MATCH_false =>
    simp only [GoodJ]
    intro _ hg
    cases hg with
    | res h' => exact absurd (hR h') (by simp [isData])
    | mtch hb hc => cases hc _ (List.mem_cons_self ..)
  case stepExp_MATCH_ctx1 =>
    rename_i hn h _
    simp only [GoodJ]
    intro _ hg
    cases hg with
    | res h' => exact absurd (hR h') (by simp [isData])
    | mtch hb hc =>
      obtain ⟨ha', hs⟩ := argD_step h (hb _ (List.mem_of_getElem? hn))
      have hmap := map_set_eq stripA hn hs
      refine .mtch (fun a ha => ?_) fun c hc' => cg_args (hc c hc') hmap
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact hb a ha
      · exact ha'
  case stepExp_MATCH_ctx2 =>
    rename_i hn _ ih
    simp only [GoodJ] at ih ⊢
    intro _ hg
    cases hg with
    | res h' => exact absurd (hR h') (by simp [isData])
    | mtch hb hc =>
      refine .mtch hb fun c hc' => ?_
      rcases List.mem_or_eq_of_mem_set hc' with hc' | rfl
      · exact hc c hc'
      · exact ih _ (hc _ (List.mem_of_getElem? hn))
  case stepClause_CLAUSE_ctx1 =>
    rename_i hn _ _
    simp only [GoodJ]
    intro bs hc
    cases hc <;> simp at hn
  case stepClause_CLAUSE_ctx2 =>
    rename_i hn h _
    simp only [GoodJ]
    intro bs hc
    cases hc with
    | uncond hl₀ hp hgr =>
      obtain ⟨ha', hs⟩ := argD_step h (hp _ (List.mem_of_getElem? hn))
      exact .uncond (by simpa using hl₀) (all_set' hp ha') hgr
    | cond hl₀ hp hgr =>
      obtain ⟨ha', hs⟩ := argP_step h (hp _ (List.mem_of_getElem? hn))
      exact .cond (by simpa using hl₀) (all_set' hp ha')
        (fun h' => hgr (h'.trans (map_set_eq stripA hn hs)))
  case stepClause_CLAUSE_ctx3 =>
    rename_i h ih
    simp only [GoodJ] at ih ⊢
    intro bs hc
    cases hc with
    | uncond hl₀ hp hgr => exact .uncond hl₀ hp (good_of_step_or hR' h ih hgr)
    | cond hl₀ hp hgr => exact .cond hl₀ hp (fun h' => good_of_step_or hR' h ih (hgr h'))
  case stepClause_CLAUSE_ctx4 =>
    rename_i h _ _
    simp only [GoodJ]
    intro bs hc
    cases hc <;> exact (no_stepPrems_nil h rfl).elim
  all_goals first
    | trivial
    | (simp only [GoodJ]; done)
    | (simp only [GoodJ]; intro hd hg; cases hg with | res h => simp [hR h] at hd)

end

/-! ## Soundness -/

section
variable {Fresh : Id → Prop} {Bi : Builtins}

/-- A closed clause for `n` arguments: `CLAUSE [] p^n (r - [])` with patterns and data result. -/
def ClosedCl (n : Nat) (c : Clause) : Prop :=
  ∃ (ps : List Exp) (r : Exp), c = .mk [] (ps.map .exp) (.mk r []) ∧ ps.length = n ∧ (∀ p ∈ ps, PatE p) ∧ isData r = true

/-- The possible results for the arguments `vs`: the result of a clause whose patterns match,
up to shape. -/
def ResOf (cls : List Clause) (vs : List Exp) (e : Exp) : Prop :=
  isData e = true ∧ ∃ (ps : List Exp) (r : Exp), Clause.mk [] (ps.map .exp) (.mk r []) ∈ cls ∧
    vs.map strip = ps.map strip ∧ strip e = strip r

theorem resOf_data {cls vs e} (h : ResOf cls vs e) : isData e = true := h.1

theorem resOf_strip {cls vs e e'} (h : ResOf cls vs e) (hd : isData e' = true)
    (hs : strip e' = strip e) : ResOf cls vs e' :=
  let ⟨_, ps, r, hm, hv, hr⟩ := h
  ⟨hd, ps, r, hm, hv, hs.trans hr⟩

/-- What a call can reach. -/
def CallInv (x : Id) (cls : List Clause) (vs : List Exp) (e : Exp) : Prop :=
  (∃ as, e = .call x as ∧ (∀ a ∈ as, ArgD a) ∧ as.map stripA = (vs.map .exp).map stripA) ∨
    Good (ResOf cls vs) e

theorem stripA_exp (es : List Exp) : (es.map .exp).map stripA = (es.map strip).map .exp := by
  simp [stripA]

theorem good_step {S : Store} {Res : Exp → Prop} (hR : ∀ {e}, Res e → isData e = true)
    (hR' : ∀ {e e'}, Res e → isData e' = true → strip e' = strip e → Res e') {e e' : Exp}
    (h : Holds Fresh Bi (.stepExp S e (some e'))) (hg : Good Res e) : Good Res e' :=
  good_of_step_or hR' h (good_stepJ hR hR' (j := .stepExp S e (some e')) h) hg

theorem callInv_step {S : Store} {x : Id} {qs : List Param} {t : Typ} {cls : List Clause}
    {vs : List Exp} (hl : lookupFun S x = some ⟨qs, t, cls⟩) (hne : cls ≠ [])
    (hcls : ∀ c ∈ cls, ClosedCl vs.length c) {e e' : Exp}
    (h : Holds Fresh Bi (.stepExp S e (some e'))) (hi : CallInv x cls vs e) : CallInv x cls vs e' := by
  rcases hi with ⟨as, rfl, ha, hs⟩ | hg
  · generalize he : Exp.call x as = e₀ at h
    cases h <;> simp at he
    case stepExp_CALL_apply =>
      rename_i h
      obtain ⟨rfl, rfl⟩ := he
      rw [hl] at h; cases h
      refine .inr (.mtch ha fun c hc => ?_)
      obtain ⟨ps, r, rfl, hlen, hp, hr⟩ := hcls c hc
      have hlen' : as.length = vs.length := by simpa using congrArg List.length hs
      refine .cond (by simp [hlen, hlen']) (fun a ha' => ?_) (fun hm => .res ⟨hr, ps, r, hc, ?_, rfl⟩)
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ha'
        exact ⟨p, rfl, hp p hp'⟩
      · have : (vs.map strip).map Arg.exp = (ps.map strip).map Arg.exp := by
          rw [← stripA_exp, ← stripA_exp, ← hs, hm]
        exact List.map_injective_iff.mpr (fun a b h => by cases h; rfl) this
    case stepExp_CALL_builtin =>
      obtain ⟨rfl, rfl⟩ := he
      have h := ‹lookupFun S x = some ⟨_, _, []⟩›
      rw [hl] at h; cases h; exact absurd rfl hne
    case stepExp_CALL_ctx =>
      rename_i hn h
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ha', hs'⟩ := argD_step h (ha _ (List.mem_of_getElem? hn))
      exact .inl ⟨_, rfl, all_set' ha ha', (map_set_eq stripA hn hs').trans hs⟩
  · exact .inr (good_step resOf_data resOf_strip h hg)

theorem callInv_reduce {S : Store} {x : Id} {qs : List Param} {t : Typ} {cls : List Clause}
    {vs : List Exp} (hl : lookupFun S x = some ⟨qs, t, cls⟩) (hne : cls ≠ [])
    (hcls : ∀ c ∈ cls, ClosedCl vs.length c) {j : J} (h : Holds Fresh Bi j) :
    ∀ {e w}, j = .reduceExp S e (some w) → CallInv x cls vs e → CallInv x cls vs w := by
  induction h with
  | reduceExp_refl => intro e w hj hi; cases hj; exact hi
  | reduceExp_step h₁ _ _ ih₂ => intro e w hj hi; cases hj; exact ih₂ rfl (callInv_step hl hne hcls h₁ hi)
  | _ => intro e w hj; cases hj

/-- **Soundness.** A value of a call of a definition made of closed clauses is, up to shape,
the result of a clause whose patterns match the arguments up to shape. -/
theorem callEval_sound {S : Store} {x : Id} {qs : List Param} {t : Typ} {cls : List Clause}
    {vs : List Exp} {w : Exp} (hl : lookupFun S x = some ⟨qs, t, cls⟩) (hne : cls ≠ [])
    (hcls : ∀ c ∈ cls, ClosedCl vs.length c) (hv : ∀ v ∈ vs, isData v = true)
    (h : CallEval Fresh Bi S x (vs.map .exp) w) :
    ∃ (ps : List Exp) (r : Exp), Clause.mk [] (ps.map .exp) (.mk r []) ∈ cls ∧
      vs.map strip = ps.map strip ∧ strip w = strip r := by
  obtain ⟨hr, hw⟩ := h
  have hi := callInv_reduce hl hne hcls hr rfl (.inl ⟨_, rfl, fun a ha => by
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ha
    exact ⟨v, rfl, hv v hv'⟩, rfl⟩)
  rcases hi with ⟨_, rfl, _⟩ | hg
  · cases hw
  · cases hg with
    | res h => exact h.2
    | mtch => cases hw

end

/-! ## Completeness: checking patterns and results

A clause's patterns and result are data whose constructor annotations are type names. Their
unchecked constructors (`quantprems? = eps`) are checked by `Step_exp/INJ`, which gives values
(`chk`). -/

/-- Data that `INJ` checks into a value: unchecked constructors of a variant type name whose
case has no premises. -/
inductive Ck (S : Store) : Exp → Prop
  | num (n : Num) : Ck S (.num n)
  | bool (b : Bool) : Ck S (.bool b)
  | text (t : String) : Ck S (.text t)
  | tup {es : List Exp} (h : ∀ e ∈ es, Ck S e) : Ck S (.tup es)
  | inj {y : Id} {m : Mixop} {e : Exp} (h : Ck S e) : Ck S (.inj (.var y []) m e (some trueqpr))
  | injU {y : Id} {m : Mixop} {e : Exp} {tcs : List TypCase} {t' : Typ}
      (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) (hm : .mk m (.mk t' trueqpr) ∈ tcs)
      (h : Ck S e) : Ck S (.inj (.var y []) m e none)
  | none : Ck S (.opt none)
  | some {e : Exp} (h : Ck S e) : Ck S (.opt (some e))
  | list {es : List Exp} (h : ∀ e ∈ es, Ck S e) : Ck S (.list es)

mutual
/-- The value of checked data. -/
def chk : Exp → Exp
  | .tup es => .tup (chkL es)
  | .inj t m e _ => .inj t m (chk e) (some trueqpr)
  | .opt (some e) => .opt (some (chk e))
  | .list es => .list (chkL es)
  | e => e
def chkL : List Exp → List Exp
  | [] => []
  | e :: es => chk e :: chkL es
end

theorem chkL_eq : ∀ es, chkL es = es.map chk
  | [] => rfl
  | e :: es => by simp [chkL, chkL_eq es]

theorem ck_val {S : Store} {e : Exp} (h : Ck S e) : IsVal (chk e) := by
  induction h with
  | num => exact .num _
  | bool => exact .bool _
  | text => exact .text _
  | tup _ ih => simp only [chk, chkL_eq]; exact .tup _ (by simpa using ih)
  | inj _ ih => exact .inj _ _ _ ih
  | injU _ _ _ ih => exact .inj _ _ _ ih
  | none => exact .opt _ (by simp)
  | some _ ih => exact .opt _ (by simpa using ih)
  | list _ ih => simp only [chk, chkL_eq]; exact .list _ (by simpa using ih)

theorem ck_strip {S : Store} {e : Exp} (h : Ck S e) : strip (chk e) = strip e := by
  induction h with
  | tup _ ih => simp only [chk, chkL_eq, strip, stripL_eq, List.map_map]; congr 1; exact List.map_congr_left (fun e he => ih e he)
  | list _ ih => simp only [chk, chkL_eq, strip, stripL_eq, List.map_map]; congr 1; exact List.map_congr_left (fun e he => ih e he)
  | inj _ ih => simp [chk, strip, ih]
  | injU _ _ _ ih => simp [chk, strip, ih]
  | some _ ih => simp [chk, strip, ih]
  | _ => rfl

theorem ck_patE {S : Store} {e : Exp} (h : Ck S e) : PatE e := by
  induction h with
  | tup _ ih =>
    refine ⟨by simpa [isData, isDataL_iff] using fun e he => (ih e he).1, ?_⟩
    simp only [strip, stripL_eq, isPat, isPatL_iff, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact fun e he => (ih e he).2
  | list _ ih =>
    refine ⟨by simpa [isData, isDataL_iff] using fun e he => (ih e he).1, ?_⟩
    simp only [strip, stripL_eq, isPat, isPatL_iff, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact fun e he => (ih e he).2
  | inj _ ih => exact ⟨by simpa [isData] using ih.1, by simpa [strip, isPat] using ih.2⟩
  | injU _ _ _ ih => exact ⟨by simpa [isData] using ih.1, by simpa [strip, isPat] using ih.2⟩
  | some _ ih => exact ⟨by simpa [isData] using ih.1, by simpa [strip, isPat] using ih.2⟩
  | _ => exact ⟨rfl, rfl⟩

section
variable {Fresh : Id → Prop} {Bi : Builtins}

theorem subst_nil_append : ({} : Subst) ++ {} = {} := rfl

theorem subst_trueqpr (s : Subst) : SubstR Fresh (.quantprems s trueqpr trueqpr) :=
  .quantprems .refreshParams_nil (noCap_nil _) rfl (fun _ h => by simp at h) rfl (fun _ h => by simp at h)

theorem subst_var_nil (y : Id) : SubstR Fresh (.typ {} (.var y []) (.var y [])) :=
  .typ_VAR (by simp) rfl (fun _ h => by simp at h)

theorem all2_refl {R : α → α → Prop} {l : List α} (h : ∀ a ∈ l, R a a) : All2 R l l :=
  fun _ h₁ _ => h _ (List.getElem_mem h₁)

theorem ck_subst {S : Store} {e : Exp} (h : Ck S e) : SubstR Fresh (.exp {} e e) := by
  induction h with
  | num => exact .exp_num
  | bool => exact .exp_BOOL
  | text => exact .exp_TEXT
  | tup _ ih => exact .exp_TUP rfl (all2_refl ih)
  | inj _ ih =>
    exact .exp_INJ (subst_var_nil _) ih rfl (fun a b ha hb => by cases ha; cases hb; exact subst_trueqpr _)
  | injU _ _ _ ih => exact .exp_INJ (subst_var_nil _) ih rfl (fun a b ha => by cases ha)
  | none => exact .exp_OPT rfl (fun a b ha => by cases ha)
  | some _ ih => exact .exp_OPT rfl (fun a b ha hb => by cases ha; cases hb; exact ih)
  | list _ ih => exact .exp_LIST rfl (all2_refl ih)

theorem subst_expprems_nil {S : Store} {r : Exp} (h : Ck S r) :
    SubstR Fresh (.expprems {} (.mk r []) (.mk r [])) :=
  .expprems .refreshPrems_nil (subst_nil_append ▸ ck_subst h) rfl (fun _ h => by simp at h)

/-! ### Reductions in contexts -/

theorem reduce_trans {S : Store} {e e' : Exp} {r : Option Exp}
    (h₁ : Holds Fresh Bi (.reduceExp S e (some e'))) (h₂ : Holds Fresh Bi (.reduceExp S e' r)) :
    Holds Fresh Bi (.reduceExp S e r) := by
  generalize hj : J.reduceExp S e (some e') = j at h₁
  induction h₁ generalizing e with
  | reduceExp_refl => cases hj; exact h₂
  | reduceExp_step h _ _ ih => cases hj; exact .reduceExp_step h (ih rfl)
  | _ => cases hj

theorem reduce_one {S : Store} {e e' : Exp} (h : Holds Fresh Bi (.stepExp S e (some e'))) :
    Holds Fresh Bi (.reduceExp S e (some e')) := .reduceExp_step h .reduceExp_refl

theorem reduce_lift {S : Store} (F : Exp → Exp)
    (hF : ∀ {e e'}, Holds Fresh Bi (.stepExp S e (some e')) → Holds Fresh Bi (.stepExp S (F e) (some (F e'))))
    {e e' : Exp} (h : Holds Fresh Bi (.reduceExp S e (some e'))) :
    Holds Fresh Bi (.reduceExp S (F e) (some (F e'))) := by
  generalize hj : J.reduceExp S e (some e') = j at h
  induction h generalizing e with
  | reduceExp_refl => cases hj; exact .reduceExp_refl
  | reduceExp_step h _ _ ih => cases hj; exact .reduceExp_step (hF h) (ih rfl)
  | _ => cases hj

theorem reduce_list {S : Store} (g : Exp → Exp) : ∀ (es : List Exp) (K : List Exp → Exp),
    (∀ {l : List Exp} {n : Nat} {e e' : Exp}, l[n]? = some e → Holds Fresh Bi (.stepExp S e (some e')) →
      Holds Fresh Bi (.stepExp S (K l) (some (K (l.set n e'))))) →
    (∀ e ∈ es, Holds Fresh Bi (.reduceExp S e (some (g e)))) →
    Holds Fresh Bi (.reduceExp S (K es) (some (K (es.map g))))
  | [], _, _, _ => .reduceExp_refl
  | a :: es, K, hK, h => by
    have h₁ : Holds Fresh Bi (.reduceExp S (K (a :: es)) (some (K (g a :: es)))) :=
      reduce_lift (fun e => K (e :: es)) (fun {e e'} he => by
        have := hK (l := e :: es) (n := 0) rfl he; simpa using this)
        (h a (List.mem_cons_self ..))
    have h₂ := reduce_list g es (fun l => K (g a :: l))
      (fun {l n e e'} hn he => by
        have := hK (l := g a :: l) (n := n + 1) (by simpa using hn) he; simpa using this)
      (fun e he => h e (List.mem_cons_of_mem _ he))
    simpa using reduce_trans h₁ h₂

theorem expand_variant {S : Store} {y : Id} {tcs : List TypCase}
    (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩) :
    Holds Fresh Bi (.expandTyp S (.var y []) (.variant tcs)) :=
  .expandTyp_def (insts := []) (.reduceTyp_step (.stepTyp_VAR_apply hy) .reduceTyp_refl)

theorem ck_reduce {S : Store} {e : Exp} (h : Ck S e) :
    Holds Fresh Bi (.reduceExp S e (some (chk e))) := by
  induction h with
  | num => exact .reduceExp_refl
  | bool => exact .reduceExp_refl
  | text => exact .reduceExp_refl
  | tup _ ih =>
    simp only [chk, chkL_eq]
    exact reduce_list chk _ Exp.tup (fun hn he => .stepExp_TUP_ctx hn he) ih
  | list _ ih =>
    simp only [chk, chkL_eq]
    exact reduce_list chk _ Exp.list (fun hn he => .stepExp_LIST_ctx hn he) ih
  | inj _ ih => exact reduce_lift (fun e => .inj _ _ e _) (fun he => .stepExp_INJ_ctx2 he) ih
  | injU hy hm _ ih =>
    exact reduce_trans (reduce_lift (fun e => .inj _ _ e none) (fun he => .stepExp_INJ_ctx2 he) ih)
      (reduce_one (.stepExp_INJ (expand_variant hy) hm (subst_trueqpr _)))
  | none => exact .reduceExp_refl
  | some _ ih => exact reduce_lift (fun e => .opt (some e)) (fun he => .stepExp_OPT_ctx he) ih

end

/-! ### The first matching clause -/

section
variable {Fresh : Id → Prop} {Bi : Builtins}

theorem concat_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : ∃ l' a, l = l' ++ [a] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

theorem zip_concat {α β : Type} {l₁ : List α} {l₂ : List β} {a : α} {b : β} (h : l₁.length = l₂.length) :
    (l₁ ++ [a]).zip (l₂ ++ [b]) = l₁.zip l₂ ++ [(a, b)] := by
  rw [List.zip_append h]; rfl

/-- All value pairs equal up to annotations: `MATCH-match` removes them from the last one on,
then `MATCH-true` gives the result. -/
theorem match_eq_all {S : Store} {r : Exp} (hr : SubstR Fresh (.exp {} r r)) : ∀ (n : Nat) (vs qs : List Exp) (cls : List Clause),
    vs.length = n → vs.length = qs.length →
    (∀ i (h₁ : i < vs.length) (h₂ : i < qs.length), SameVal vs[i] qs[i]) →
    (∀ v ∈ vs, IsVal v) → (∀ q ∈ qs, IsVal q) →
    Holds Fresh Bi (.reduceExp S (.match_ (vs.map .exp) (.mk [] (qs.map .exp) (.mk r []) :: cls)) (some r))
  | 0, vs, qs, cls, hn, hl, _, _, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hn
    obtain rfl := List.length_eq_zero_iff.mp (hl.symm.trans hn)
    exact reduce_one .stepExp_MATCH_true
  | n + 1, vs, qs, cls, hn, hl, hs, hv, hq => by
    obtain ⟨vs', v, rfl⟩ := concat_of_ne_nil (List.ne_nil_of_length_eq_add_one hn)
    obtain ⟨qs', q, rfl⟩ := concat_of_ne_nil (List.ne_nil_of_length_eq_add_one (hl.symm.trans hn))
    have hl' : vs'.length = qs'.length := by simpa using hl
    have hsv : SameVal v q := by
      have := hs vs'.length (by simp) (by simp [hl'])
      simpa [List.getElem_append_right, hl'] using this
    have hin : Holds Fresh Bi (.stepArgmatch S [] [(.exp v, .exp q)] {} [] (some [])) := by
      have := Holds.stepArgmatch_EXP_exp (Fresh := Fresh) (Bi := Bi) (S := S) (qs := []) (ems := [])
        (Holds.stepExpmatch_plain (.stepExpmatchPlain_eq (hv v (by simp)) (hq q (by simp)) hsv))
      simpa using this
    have hzip : ((vs' ++ [v]).map Arg.exp).zip ((qs' ++ [q]).map Arg.exp) =
        (vs'.map Arg.exp).zip (qs'.map Arg.exp) ++ [(.exp v, .exp q)] := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact zip_concat (by simpa using hl')
    have h₁ : Holds Fresh Bi (.stepArgmatch S [] (((vs' ++ [v]).map Arg.exp).zip ((qs' ++ [q]).map Arg.exp))
        {} [] (some ((vs'.map Arg.exp).zip (qs'.map Arg.exp)))) := by
      rw [hzip]
      have := Holds.stepArgmatch_ctx (qs₁ := []) (qs₂ := []) (qs₂' := []) (ams₂ := []) (ams₂' := [])
        (ams₁ := (vs'.map Arg.exp).zip (qs'.map Arg.exp)) hin rfl (fun _ h => by simp at h) rfl
        (fun _ h => by simp at h) (fun _ h => by simp at h)
      simpa using this
    have hstep := Holds.stepExp_MATCH_match (cls := cls) (epr := .mk r []) (by simpa using hl) h₁
      (.expprems .refreshPrems_nil (subst_nil_append ▸ hr) rfl (fun _ h => by simp at h))
    have hfst : ((vs'.map Arg.exp).zip (qs'.map Arg.exp)).map (·.1) = vs'.map Arg.exp :=
      List.map_fst_zip (by simp [hl'])
    have hsnd : ((vs'.map Arg.exp).zip (qs'.map Arg.exp)).map (·.2) = qs'.map Arg.exp :=
      List.map_snd_zip (by simp [hl'])
    rw [hfst, hsnd] at hstep
    refine .reduceExp_step hstep (match_eq_all hr n vs' qs' _ (by simpa using hn) hl' (fun i h₁ h₂ => ?_)
      (fun x hx => hv x (by simp [hx])) (fun x hx => hq x (by simp [hx])))
    have := hs i (by simp; omega) (by simp; omega)
    simpa [List.getElem_append_left, h₁, h₂] using this

/-- A value pair that differs up to annotations: `MATCH-match-fail` skips the clause. -/
theorem match_fail_step {S : Store} {vs qs : List Exp} {r : Exp} {cls : List Clause}
    (hl : vs.length = qs.length) (hv : ∀ v ∈ vs, IsVal v) (hq : ∀ q ∈ qs, IsVal q) {i : Nat}
    (h₁ : i < vs.length) (h₂ : i < qs.length) (hne : ¬ SameVal vs[i] qs[i]) :
    Holds Fresh Bi (.stepExp S (.match_ (vs.map .exp) (.mk [] (qs.map .exp) (.mk r []) :: cls))
      (some (.match_ (vs.map .exp) cls))) := by
  have hin : Holds Fresh Bi (.stepArgmatch S [] [(.exp vs[i], .exp qs[i])] {} [] none) :=
    .stepArgmatch_EXP_fail (.stepExpmatch_plain_fail
      (.stepExpmatchPlain_neq (hv _ (List.getElem_mem _)) (hq _ (List.getElem_mem _)) hne))
  set l := (vs.map Arg.exp).zip (qs.map Arg.exp)
  have hil : i < l.length := by simp [l, h₁, h₂]
  have hli : l[i] = (.exp vs[i], .exp qs[i]) := by simp [l]
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [List.getElem_cons_drop]; exact (List.take_append_drop i l).symm
  have h : Holds Fresh Bi (.stepArgmatch S [] l {} [] none) := by
    rw [hsplit, hli]
    exact Holds.stepArgmatch_ctx_fail (qs₁ := []) (qs₂ := []) hin
  exact .stepExp_MATCH_match_fail (by simpa using hl) h

/-- Checking the patterns of the first clause. -/
theorem clause_ck {S : Store} {as : List Arg} {ps : List Exp} {epr : ExpPrems} {cls : List Clause}
    (hps : ∀ p ∈ ps, Ck S p) :
    Holds Fresh Bi (.reduceExp S (.match_ as (.mk [] (ps.map .exp) epr :: cls))
      (some (.match_ as (.mk [] ((ps.map chk).map .exp) epr :: cls)))) := by
  refine reduce_list chk ps (fun l => .match_ as (.mk [] (l.map .exp) epr :: cls)) ?_
    (fun p hp => ck_reduce (hps p hp))
  intro l n e e' hn he
  have hc := Holds.stepClause_CLAUSE_ctx2 (Fresh := Fresh) (Bi := Bi) (S := S) (qs := []) (epr := epr)
    (as := l.map .exp) (n := n) (by simp [hn]) (.stepArg_EXP_ctx he)
  have := Holds.stepExp_MATCH_ctx2 (as := as) (cls := _ :: cls) (n := 0) rfl hc
  simpa [List.map_set] using this

theorem exists_ne_of_map_ne {α β : Type} {f : α → β} {l₁ l₂ : List α} (hl : l₁.length = l₂.length)
    (h : l₁.map f ≠ l₂.map f) : ∃ i, ∃ (h₁ : i < l₁.length) (h₂ : i < l₂.length), f l₁[i] ≠ f l₂[i] := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (List.ext_getElem (by simpa using hl) fun i h₁ h₂ => by simpa using hc i (by simpa using h₁) (by simpa using h₂))

/-- A closed clause for `n` arguments whose patterns and result check. -/
def CkCl (S : Store) (n : Nat) (c : Clause) : Prop :=
  ∃ (ps : List Exp) (r : Exp), c = .mk [] (ps.map .exp) (.mk r []) ∧ ps.length = n ∧
    (∀ p ∈ ps, Ck S p) ∧ Ck S r

theorem map_exp_inj {l₁ l₂ : List Exp} (h : l₁.map Arg.exp = l₂.map Arg.exp) : l₁ = l₂ :=
  List.map_injective_iff.mpr (fun a b h => by cases h; rfl) h

theorem match_complete {S : Store} {vs : List Exp} {r : Exp} (hv : ∀ v ∈ vs, IsVal v) :
    ∀ cls : List Clause, (∀ c ∈ cls, CkCl S vs.length c) →
    (∀ (ps : List Exp) (r' : Exp), Clause.mk [] (ps.map .exp) (.mk r' []) ∈ cls →
      vs.map strip = ps.map strip → r' = r) →
    (∃ (ps : List Exp) (r' : Exp), Clause.mk [] (ps.map .exp) (.mk r' []) ∈ cls ∧ vs.map strip = ps.map strip) →
    Holds Fresh Bi (.reduceExp S (.match_ (vs.map .exp) cls) (some r))
  | [], _, _, ⟨_, _, h, _⟩ => by simp at h
  | c :: cls, hc, hu, hex => by
    obtain ⟨ps, r', rfl, hlen, hps, hr'⟩ := hc c (List.mem_cons_self ..)
    refine reduce_trans (clause_ck hps) ?_
    have hl : vs.length = (ps.map chk).length := by simp [hlen]
    have hq : ∀ q ∈ ps.map chk, IsVal q := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact ck_val (hps p hp)
    by_cases hm : vs.map strip = ps.map strip
    · obtain rfl := hu ps r' (List.mem_cons_self ..) hm
      refine match_eq_all (ck_subst hr') _ vs (ps.map chk) cls rfl hl (fun i h₁ h₂ => ?_) hv hq
      have := (map_getElem_eq hm).2 i h₁ (by simpa using h₂)
      refine strip_sameVal (hv _ (List.getElem_mem _)) (hq _ (List.getElem_mem _)) ?_
      simpa [ck_strip (hps _ (List.getElem_mem _))] using this
    · obtain ⟨i, h₁, h₂, hne⟩ := exists_ne_of_map_ne (by simp [hlen]) hm
      refine .reduceExp_step (match_fail_step hl hv hq h₁ (by simpa using h₂) (fun hs => hne ?_)) ?_
      · have := sameVal_strip hs
        simpa [ck_strip (hps _ (List.getElem_mem _))] using this
      · refine match_complete hv cls (fun c hc' => hc c (List.mem_cons_of_mem _ hc'))
          (fun ps' r'' h hm' => hu ps' r'' (List.mem_cons_of_mem _ h) hm') ?_
        obtain ⟨ps', r'', hmem, hm'⟩ := hex
        rcases List.mem_cons.mp hmem with he | hmem
        · simp only [Clause.mk.injEq, ExpPrems.mk.injEq, true_and, and_true] at he
          exact absurd (map_exp_inj he.1 ▸ hm') hm
        · exact ⟨ps', r'', hmem, hm'⟩

/-- **Completeness.** If the patterns of a closed clause match the arguments up to shape, and no
other clause's do with a different result, the call evaluates to the checked result. -/
theorem callEval_complete {S : Store} {x : Id} {qs : List Param} {t : Typ} {cls : List Clause}
    {vs ps : List Exp} {r : Exp} (hl : lookupFun S x = some ⟨qs, t, cls⟩)
    (hcls : ∀ c ∈ cls, CkCl S vs.length c)
    (hu : ∀ (ps' : List Exp) (r' : Exp), Clause.mk [] (ps'.map .exp) (.mk r' []) ∈ cls →
      vs.map strip = ps'.map strip → r' = r)
    (hv : ∀ v ∈ vs, IsVal v) (hmem : Clause.mk [] (ps.map .exp) (.mk r []) ∈ cls)
    (hm : vs.map strip = ps.map strip) :
    CallEval Fresh Bi S x (vs.map .exp) (chk r) := by
  obtain ⟨ps₀, r₀, he, _, _, hr⟩ := hcls _ hmem
  simp only [Clause.mk.injEq, ExpPrems.mk.injEq, true_and, and_true] at he
  obtain rfl := he.2
  exact ⟨reduce_trans (reduce_one (.stepExp_CALL_apply hl))
    (reduce_trans (match_complete hv cls hcls hu ⟨ps, r, hmem, hm⟩) (ck_reduce hr)), ck_val hr⟩

end

/-! ### Deciding `Ck` -/

/-- The variant type `y` has a case `m` without premises. -/
def caseB (S : Store) (y : Id) (m : Mixop) : Bool :=
  match lookupTyp S y with
  | some ⟨[], [.mk [] [] (.variant tcs)]⟩ =>
    tcs.any fun | .mk m' (.mk _ (.mk [] [])) => decide (m' = m) | _ => false
  | _ => false

theorem caseB_sound {S : Store} {y : Id} {m : Mixop} (h : caseB S y m = true) :
    ∃ tcs t', lookupTyp S y = some ⟨[], [.mk [] [] (.variant tcs)]⟩ ∧ .mk m (.mk t' trueqpr) ∈ tcs := by
  unfold caseB at h
  split at h
  · rename_i tcs hy
    obtain ⟨c, hc, hc'⟩ := List.any_eq_true.mp h
    obtain ⟨m', tp⟩ := c
    obtain ⟨t', qp⟩ := tp
    obtain ⟨qs, prs⟩ := qp
    cases qs <;> cases prs <;> simp at hc'
    subst hc'
    exact ⟨tcs, t', hy, hc⟩
  · cases h

mutual
def ckB (S : Store) : Exp → Bool
  | .num _ => true
  | .bool _ => true
  | .text _ => true
  | .tup es => ckBL S es
  | .inj (.var y []) m e none => caseB S y m && ckB S e
  | .inj (.var _ []) _ e (some (.mk [] [])) => ckB S e
  | .opt none => true
  | .opt (some e) => ckB S e
  | .list es => ckBL S es
  | _ => false
def ckBL (S : Store) : List Exp → Bool
  | [] => true
  | e :: es => ckB S e && ckBL S es
end

mutual
theorem ckB_sound {S : Store} : ∀ e, ckB S e = true → Ck S e
  | .num n, _ => .num n
  | .bool b, _ => .bool b
  | .text t, _ => .text t
  | .tup es, h => .tup (ckBL_sound es (by simpa [ckB] using h))
  | .list es, h => .list (ckBL_sound es (by simpa [ckB] using h))
  | .opt none, _ => .none
  | .opt (some e), h => .some (ckB_sound e (by simpa [ckB] using h))
  | .inj t m e qp, h => by
    cases t
    case var y as =>
      cases as with
      | nil =>
        cases qp with
        | none =>
          simp only [ckB, Bool.and_eq_true] at h
          obtain ⟨tcs, t', hy, hm⟩ := caseB_sound h.1
          exact .injU hy hm (ckB_sound e h.2)
        | some q =>
          obtain ⟨qs, prs⟩ := q
          cases qs <;> cases prs <;> simp [ckB] at h
          exact .inj (ckB_sound e h)
      | cons => simp [ckB] at h
    all_goals simp [ckB] at h
  | .var _, h | .un _ _, h | .bin _ _ _, h | .cmp _ _ _, h | .lift _, h | .str _ _, h
  | .sel _ _, h | .len _, h | .mem _ _, h | .cat _ _, h | .acc _ _, h | .upd _ _ _, h
  | .ext _ _ _, h | .call _ _, h | .iter _ _ _, h | .cvt _ _ _, h | .sub _ _ _, h
  | .match_ _ _, h => by simp [ckB] at h
theorem ckBL_sound {S : Store} : ∀ es, ckBL S es = true → ∀ e ∈ es, Ck S e
  | [], _, _, he => by simp at he
  | e :: es, h, e', he => by
    simp only [ckBL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with he' | he'
    · rw [he']; exact ckB_sound e h.1
    · exact ckBL_sound es h.2 e' he'
end

end DefIL
