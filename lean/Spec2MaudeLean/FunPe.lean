import Spec2MaudeLean.FunPm

/-!
# Conditions of a constructor that are met (step H7 of `PLAN.md`)

`evC` evaluates a condition such as `m < 2^$M(N) /\ 2 - 2^($E(N) - 1) = exp`; it survives substitution (`evC_sub`),
and what it finds is what the expression reduces to (`evC_red`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- The values of a condition. -/
inductive CV | n (k : ℕ) | z (k : ℤ) | b (x : Bool) | t (l : List CV)

mutual
def CV.e : CV → Exp
  | .n k => nE k
  | .z k => .num (.int k)
  | .b x => .bool x
  | .t l => .tup (CV.es l)
def CV.es : List CV → List Exp
  | [] => []
  | v :: l => v.e :: CV.es l
end

def cvBin : Binop → CV → CV → Option CV
  | .num .sub, .z a, .z b => some (.z (a - b))
  | .num .pow, .n a, .n b => some (.n (a ^ b))
  | .bool .and, .b a, .b b => some (.b (a && b))
  | _, _, _ => none
def cvCmp : Cmpop → CV → CV → Option CV
  | .num .lt, .n a, .n b => some (.b (decide (a < b)))
  | .num .le, .z a, .z b => some (.b (decide (a ≤ b)))
  | .num .le, .n a, .n b => some (.b (decide (a ≤ b)))
  | .poly .eq, .z a, .z b => some (.b (decide (a = b)))
  | _, _, _ => none
def cvCvt : NumTyp → NumTyp → CV → Option CV
  | .nat, .int, .n a => some (.z a)
  | .int, .nat, .z a => if 0 ≤ a then some (.n a.toNat) else none
  | _, _, _ => none

mutual
def evC (T : Id → Option ℕ) (n : ℕ) (η : Id → Option CV) : Exp → Option CV
  | .num (.nat k) => some (.n k)
  | .num (.int k) => some (.z k)
  | .bool x => some (.b x)
  | .var x => η x
  | .bin o a b => (evC T n η a).bind fun v => (evC T n η b).bind (cvBin o v)
  | .cmp o a b => (evC T n η a).bind fun v => (evC T n η b).bind (cvCmp o v)
  | .cvt a t t' => (evC T n η a).bind (cvCvt t t')
  | .sel a i => (evC T n η a).bind fun | .t l => l[i]? | _ => none
  | .tup es => (evL T n η es).map .t
  | .call f [.exp a] => (evC T n η a).bind fun | .n k => if k = n then (T f).map .n else none | _ => none
  | _ => none
def evL (T : Id → Option ℕ) (n : ℕ) (η : Id → Option CV) : List Exp → Option (List CV)
  | [] => some []
  | e :: es => (evC T n η e).bind fun v => (evL T n η es).map (v :: ·)
end

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {n : ℕ} {T : Id → Option ℕ} {η η' : Id → Option CV}

mutual
theorem CV.val : ∀ v : CV, IsVal v.e
  | .n _ | .z _ => .num _
  | .b _ => .bool _
  | .t l => .tup _ (CV.vals l)
theorem CV.vals : ∀ l : List CV, ∀ e ∈ CV.es l, IsVal e
  | [], _, h => by simp [CV.es] at h
  | v :: l, e, h => by
    simp only [CV.es, List.mem_cons] at h
    rcases h with rfl | h
    exacts [v.val, CV.vals l e h]
end

theorem CV.es_get : ∀ {l : List CV} {i : ℕ} {v : CV}, l[i]? = some v → (CV.es l)[i]? = some v.e
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; simp [CV.es, h]
  | _ :: l, i + 1, _, h => by simp at h; simpa [CV.es] using CV.es_get h

/-- What a substitution does to the variables that are evaluated. -/
def SbC (T : Id → Option ℕ) (n : ℕ) (s : Subst) (η η' : Id → Option CV) : Prop :=
  s.fun_ = [] ∧ ∀ x v, η x = some v → (∃ a, Last s.exp x a ∧ evC T n η' a = some v) ∨ ((∀ a, (x, a) ∉ s.exp) ∧ η' x = some v)

mutual
theorem evC_sub {s : Subst} (hs : SbC T n s η η') : ∀ (e : Exp) {e' : Exp} {v : CV}, SubstR Fresh (.exp s e e') → evC T n η e = some v → evC T n η' e' = some v
  | .num (.nat _), _, _, h, hv | .num (.int _), _, _, h, hv | .bool _, _, _, h, hv => by cases h; simpa [evC] using hv
  | .var x, _, v, h, hv => by
    simp only [evC] at hv
    rcases hs.2 x v hv with ⟨a, h1, h2⟩ | ⟨h1, h2⟩ <;> cases h with
    | exp_VAR_subst h h' => first | rwa [last_uniq h' h1] | exact (h1 _ h).elim
    | exp_VAR h => first | simpa [evC] using h2 | (obtain ⟨p, q, h3, -⟩ := h1; exact (h a (by rw [h3]; simp)).elim)
  | .bin o a b, _, v, h, hv => by
    cases h with | exp_BIN h₁ h₂ =>
    simp only [evC, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨u, h1, w, h2, h3⟩ := hv
    exact ⟨u, evC_sub hs a h₁ h1, w, evC_sub hs b h₂ h2, h3⟩
  | .cmp o a b, _, v, h, hv => by
    cases h with | exp_CMP h₁ h₂ =>
    simp only [evC, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨u, h1, w, h2, h3⟩ := hv
    exact ⟨u, evC_sub hs a h₁ h1, w, evC_sub hs b h₂ h2, h3⟩
  | .cvt a t t', _, v, h, hv => by
    cases h with | exp_CVT h =>
    simp only [evC, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨u, h1, h2⟩ := hv
    exact ⟨u, evC_sub hs a h h1, h2⟩
  | .sel a i, _, v, h, hv => by
    cases h with | exp_SEL h =>
    simp only [evC, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨u, h1, h2⟩ := hv
    exact ⟨u, evC_sub hs a h h1, h2⟩
  | .tup es, _, v, h, hv => by
    cases h with | exp_TUP hl h =>
    simp only [evC, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨u, h1, h2⟩ := hv
    exact ⟨u, evL_sub hs es hl h h1, h2⟩
  | .call f [.exp a], _, v, h, hv => by
    obtain ⟨as', rfl, hl, h2⟩ := call_sub hs.1 h
    match as', hl with
    | [a'], _ =>
      have h3 := h2 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h3
      cases h3 with | arg_EXP h3 =>
      simp only [evC, Option.bind_eq_some_iff] at hv ⊢
      obtain ⟨u, h1, h4⟩ := hv
      exact ⟨u, evC_sub hs a h3 h1, h4⟩
theorem evL_sub {s : Subst} (hs : SbC T n s η η') : ∀ (es : List Exp) {es' : List Exp} {l : List CV}, es.length = es'.length →
    All2 (fun a b => SubstR Fresh (.exp s a b)) es es' → evL T n η es = some l → evL T n η' es' = some l
  | [], [], _, _, _, h => h
  | e :: es, e' :: es', l, hl, h, hv => by
    simp only [evL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨v, h1, l', h2, rfl⟩ := hv
    exact ⟨v, evC_sub hs e (h 0 (by simp) (by simp)) h1, l', evL_sub hs es (by simpa using hl) (fun i a b => h (i + 1) (by simpa using a) (by simpa using b)) h2, rfl⟩
end

theorem red_l {F : Exp → Exp} (hF : ∀ {e e'}, Holds Fresh Bi (.stepExp S e (some e')) → Holds Fresh Bi (.stepExp S (F e) (some (F e'))))
    (h : Holds Fresh Bi (.reduceExp S e (some e'))) : Holds Fresh Bi (.reduceExp S (F e) (some (F e'))) := reduce_lift F hF h

mutual
theorem evC_red (hT : ∀ f k, T f = some k → Holds Fresh Bi (.reduceExp S (.call f (aN n)) (some (nE k)))) :
    ∀ (e : Exp) {v : CV}, evC T n (fun _ => none) e = some v → Holds Fresh Bi (.reduceExp S e (some v.e))
  | .num (.nat _), _, h | .num (.int _), _, h | .bool _, _, h => by simp only [evC, Option.some.injEq] at h; subst h; exact .reduceExp_refl
  | .var x, _, h => by simp [evC] at h
  | .bin o a b, v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, w, h2, h3⟩ := h
    refine reduce_trans (red_l (F := fun e => .bin o e b) (fun h => .stepExp_BIN_ctx1 h) (evC_red hT a h1))
      (reduce_trans (red_l (F := fun e => .bin o u.e e) (fun h => .stepExp_BIN_ctx2 h) (evC_red hT b h2)) (reduce_one ?_))
    unfold cvBin at h3; split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3 <;> subst h3
    · exact .stepExp_BIN_NUM (by simp [numbin])
    · exact .stepExp_BIN_NUM (by simp [numbin])
    · exact .stepExp_BIN_BOOL
  | .cmp o a b, v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, w, h2, h3⟩ := h
    refine reduce_trans (red_l (F := fun e => .cmp o e b) (fun h => .stepExp_CMP_ctx1 h) (evC_red hT a h1))
      (reduce_trans (red_l (F := fun e => .cmp o u.e e) (fun h => .stepExp_CMP_ctx2 h) (evC_red hT b h2)) (reduce_one ?_))
    unfold cvCmp at h3; split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3 <;> subst h3
    · exact .stepExp_CMP_NUM (by simp [numcmp])
    · exact .stepExp_CMP_NUM (by simp [numcmp])
    · exact .stepExp_CMP_NUM (by simp [numcmp])
    · rename_i x y
      by_cases hxy : x = y
      · subst hxy
        rw [show (CV.b (decide (x = x))).e = .bool true by simp [CV.e]]
        exact .stepExp_CMP_EQ_true (.num _) (.num _) (.num _)
      · rw [show (CV.b (decide (x = y))).e = .bool false by simp [CV.e, hxy]]
        exact .stepExp_CMP_EQ_false (.num _) (.num _) (fun h => by cases h; exact hxy rfl)
  | .cvt a t t', v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h3⟩ := h
    refine reduce_trans (red_l (F := fun e => .cvt e t t') (fun h => .stepExp_CVT_ctx h) (evC_red hT a h1)) (reduce_one ?_)
    unfold cvCvt at h3; split at h3
    · simp only [Option.some.injEq] at h3; subst h3; exact .stepExp_CVT_NUM_good (by simp [numcvt, numcvtInt])
    · split_ifs at h3 with h4
      simp only [Option.some.injEq] at h3; subst h3; exact .stepExp_CVT_NUM_good (by simp [numcvt, numcvtNat, h4])
    · cases h3
  | .sel a i, v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h3⟩ := h
    split at h3
    · rename_i l
      exact reduce_trans (red_l (F := fun e => .sel e i) (fun h => .stepExp_SEL_ctx h) (evC_red hT a h1))
        (reduce_one (.stepExp_SEL_tup (CV.vals l) (CV.es_get h3)))
    · cases h3
  | .tup es, v, h => by
    simp only [evC, Option.map_eq_some_iff] at h
    obtain ⟨l, h1, rfl⟩ := h
    simpa [CV.e] using evL_red hT es h1 []
  | .call f [.exp a], v, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h3⟩ := h
    split at h3
    · split_ifs at h3 with h4
      obtain ⟨k, h5, rfl⟩ := Option.map_eq_some_iff.mp h3
      rw [h4] at h1
      exact reduce_trans (red_l (F := fun e => .call f [.exp e]) (fun h => .stepExp_CALL_ctx (n := 0) rfl (.stepArg_EXP_ctx h)) (evC_red hT a h1)) (hT f k h5)
    · cases h3
theorem evL_red (hT : ∀ f k, T f = some k → Holds Fresh Bi (.reduceExp S (.call f (aN n)) (some (nE k)))) :
    ∀ (es : List Exp) {l : List CV}, evL T n (fun _ => none) es = some l → ∀ ds : List Exp, Holds Fresh Bi (.reduceExp S (.tup (ds ++ es)) (some (.tup (ds ++ CV.es l))))
  | [], _, h, ds => by simp only [evL, Option.some.injEq] at h; subst h; exact .reduceExp_refl
  | e :: es, l, h, ds => by
    simp only [evL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, h1, l', h2, rfl⟩ := h
    refine reduce_trans (red_l (F := fun e => .tup (ds ++ e :: es)) (fun h => ?_) (evC_red hT e h1)) ?_
    · rename_i a a'
      have := Holds.stepExp_TUP_ctx (Fresh := Fresh) (Bi := Bi) (S := S) (es := ds ++ a :: es) (n := ds.length) (by simp) h
      simpa using this
    · simpa [CV.es] using evL_red hT es h2 (ds ++ [v.e])
end

/-! ## Substitutions of evaluated expressions exist -/

mutual
theorem evC_ex {s : Subst} (hs : s.fun_ = []) : ∀ (e : Exp) {v : CV}, evC T n η e = some v → ∃ e', SubstR Fresh (.exp s e e')
  | .num _, _, _ => ⟨_, .exp_num⟩
  | .bool _, _, _ => ⟨_, .exp_BOOL⟩
  | .var x, _, _ => by
    by_cases h : ∃ a, (x, a) ∈ s.exp
    · obtain ⟨a, h⟩ := h; obtain ⟨t, h, hl⟩ := Last.ex h; exact ⟨t, .exp_VAR_subst h hl⟩
    · exact ⟨_, .exp_VAR fun a h' => h ⟨a, h'⟩⟩
  | .bin o a b, _, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, w, h2, -⟩ := h
    obtain ⟨a', ha⟩ := evC_ex hs a h1; obtain ⟨b', hb⟩ := evC_ex hs b h2; exact ⟨_, .exp_BIN ha hb⟩
  | .cmp o a b, _, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, w, h2, -⟩ := h
    obtain ⟨a', ha⟩ := evC_ex hs a h1; obtain ⟨b', hb⟩ := evC_ex hs b h2; exact ⟨_, .exp_CMP ha hb⟩
  | .cvt a t t', _, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, -⟩ := h
    obtain ⟨a', ha⟩ := evC_ex hs a h1; exact ⟨_, .exp_CVT ha⟩
  | .sel a i, _, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, -⟩ := h
    obtain ⟨a', ha⟩ := evC_ex hs a h1; exact ⟨_, .exp_SEL ha⟩
  | .tup es, _, h => by
    simp only [evC, Option.map_eq_some_iff] at h
    obtain ⟨l, h1, -⟩ := h
    obtain ⟨es', hl, h⟩ := evL_ex hs es h1; exact ⟨_, .exp_TUP hl h⟩
  | .call f [.exp a], _, h => by
    simp only [evC, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, -⟩ := h
    obtain ⟨a', ha⟩ := evC_ex hs a h1
    exact ⟨_, .exp_CALL (.inr ⟨by simp [hs], rfl⟩) (as' := [.exp a']) rfl (all2_one (.arg_EXP ha))⟩
theorem evL_ex {s : Subst} (hs : s.fun_ = []) : ∀ (es : List Exp) {l : List CV}, evL T n η es = some l →
    ∃ es', es.length = es'.length ∧ All2 (fun a b => SubstR Fresh (.exp s a b)) es es'
  | [], _, _ => ⟨[], rfl, fun _ h => by simp at h⟩
  | e :: es, _, h => by
    simp only [evL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, h1, l', h2, -⟩ := h
    obtain ⟨e', he⟩ := evC_ex hs e h1; obtain ⟨es', hl, h⟩ := evL_ex hs es h2
    exact ⟨e' :: es', by simp [hl], fun i a b => by
      cases i with
      | zero => exact he
      | succ i => exact h i (by simpa using a) (by simpa using b)⟩
end

mutual
theorem evC_val : ∀ v : CV, evC T n η v.e = some v
  | .n _ | .z _ | .b _ => by simp [CV.e, evC]
  | .t l => by simp [CV.e, evC, evL_val l]
theorem evL_val : ∀ l : List CV, evL T n η (CV.es l) = some l
  | [] => by simp [CV.es, evL]
  | v :: l => by simp [CV.es, evL, evC_val v, evL_val l]
end

/-! ## New names -/

def bsOf (qv : List (Id × Typ)) : List TypBind := qv.map fun q => .mk q.1 q.2

theorem refB_ex (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) : ∀ (qv : List (Id × Typ)) (xs : List Id), (∀ q ∈ qv, TyOk S q.2) →
    ∃ ys : List Id, ys.length = qv.length ∧ ys.Nodup ∧ (∀ y ∈ ys, y ∉ xs) ∧
      SubstR Fresh (.refreshTypbinds (bsOf qv) (bsOf (ys.zip (qv.map (·.2)))) (ren (qv.map (·.1)) ys))
  | [], _, _ => ⟨[], rfl, .nil, by simp, .refreshTypbinds_nil⟩
  | q :: qv, xs, h => by
    obtain ⟨y, hy, hn⟩ := hF xs
    obtain ⟨ys, a, b, c, d⟩ := refB_ex hF qv (y :: xs) fun q hq => h q (.tail _ hq)
    refine ⟨y :: ys, by simp [a], List.nodup_cons.mpr ⟨fun h => c y h (.head _), b⟩, fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      exacts [hn, fun h => c z hz (.tail _ h)]
    · refine .refreshTypbinds_cons (tb₁ := .mk q.1 q.2) (s₁ := { exp := [(q.1, .var y)] }) (ubs := bsOf qv) ⟨y, ⟨hy, rfl⟩, rfl⟩ rfl (fun i i₁ i₂ => ?_) d
      simp only [bsOf, List.getElem_map]
      exact .typbind (tyOk_subst (h _ (.tail _ (List.getElem_mem _))) rfl)

theorem refP_ex (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) : ∀ (qv : List (Id × Typ)) (xs : List Id), (∀ q ∈ qv, TyOk S q.2) →
    ∃ ys : List Id, ys.length = qv.length ∧ ys.Nodup ∧ (∀ y ∈ ys, y ∉ xs) ∧
      SubstR Fresh (.refreshParams (qps qv) (qps (ys.zip (qv.map (·.2)))) (ren (qv.map (·.1)) ys))
  | [], _, _ => ⟨[], rfl, .nil, by simp, .refreshParams_nil⟩
  | q :: qv, xs, h => by
    obtain ⟨y, hy, hn⟩ := hF xs
    obtain ⟨ys, a, b, c, d⟩ := refP_ex hF qv (y :: xs) fun q hq => h q (.tail _ hq)
    refine ⟨y :: ys, by simp [a], List.nodup_cons.mpr ⟨fun h => c y h (.head _), b⟩, fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      exacts [hn, fun h => c z hz (.tail _ h)]
    · refine .refreshParams_cons (p₁ := .exp q.1 q.2) (s₁ := { exp := [(q.1, .var y)] }) (qs := qps qv) ⟨y, ⟨hy, rfl⟩, rfl⟩ (fun h => ?_) rfl (fun i i₁ i₂ => ?_) d
      · simp only [qps, List.map_map, List.mem_map, Function.comp_apply] at h
        obtain ⟨⟨z, t⟩, h, h'⟩ := h
        exact c z (List.of_mem_zip h).1 (by rw [show z = y from h']; exact .head _)
      · simp only [qps, List.getElem_map]
        exact .param_EXP (tyOk_subst (h _ (.tail _ (List.getElem_mem _))) rfl)

/-! ## One substitution for all names -/

/-- The values of the names `ks`. -/
def look (ks : List Id) (vs : List CV) (x : Id) : Option CV := (ks.zip vs).lookup x

theorem look_get : ∀ {ks : List Id} {vs : List CV}, ks.Nodup → ∀ {i} (h₁ : i < ks.length) (h₂ : i < vs.length), look ks vs ks[i] = some vs[i]
  | k :: ks, v :: vs, hn, 0, _, _ => by simp [look]
  | k :: ks, v :: vs, hn, i + 1, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h₁ h₂
    have hk : ks[i] ≠ k := fun h => (List.nodup_cons.mp hn).1 (h ▸ List.getElem_mem h₁)
    have := look_get (List.nodup_cons.mp hn).2 h₁ h₂
    simp only [look, List.zip_cons_cons, List.getElem_cons_succ] at this ⊢
    rw [List.lookup_cons, beq_false_of_ne hk]; exact this

theorem look_some : ∀ {ks : List Id} {vs : List CV} {x v}, look ks vs x = some v → ∃ i, ∃ (h₁ : i < ks.length) (h₂ : i < vs.length), x = ks[i] ∧ v = vs[i]
  | [], _, _, _, h => by simp [look] at h
  | _ :: _, [], _, _, h => by simp [look] at h
  | k :: ks, v :: vs, x, u, h => by
    simp only [look, List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; exact ⟨0, by simp, by simp, by simpa using hk, rfl⟩
    · obtain ⟨i, h₁, h₂, a, b⟩ := look_some (ks := ks) (vs := vs) h
      exact ⟨i + 1, by simpa using h₁, by simpa using h₂, by simpa using a, by simpa using b⟩

theorem last_zip {ks : List Id} {es : List Exp} (hn : ks.Nodup) {i : ℕ} (h₁ : i < ks.length) (h₂ : i < es.length) : Last (ks.zip es) ks[i] es[i] := by
  have hm : (ks[i], es[i]) ∈ ks.zip es := List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  obtain ⟨t, -, h⟩ := Last.ex hm
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem (Last.mem h)
  simp only [List.length_zip] at hj
  simp only [List.getElem_zip, Prod.mk.injEq] at he
  obtain rfl := nodup_get hn he.1
  rw [he.2]; exact h

/-- Replacing the names `ks` by expressions with the same values. -/
theorem sbC_zip {s : Subst} {ks : List Id} {es : List Exp} {vs : List CV} (hf : s.fun_ = []) (hs : s.exp = ks.zip es) (hn : ks.Nodup) (hl : ks.length = es.length)
    (h : ∀ i (_ : i < ks.length) (h₂ : i < es.length) (h₃ : i < vs.length), evC T n η' es[i] = some vs[i]) : SbC T n s (look ks vs) η' := by
  refine ⟨hf, fun x v hx => .inl ?_⟩
  obtain ⟨i, h₁, h₃, rfl, rfl⟩ := look_some hx
  exact ⟨es[i], hs ▸ last_zip hn h₁ (by omega), h i h₁ (by omega) h₃⟩

theorem zip_app {ks ks' : List Id} {es es' : List Exp} (h : ks.length = es.length) : (ks ++ ks').zip (es ++ es') = ks.zip es ++ ks'.zip es' := List.zip_append h

/-! ## A constructor whose condition holds -/

/-- The types and values of the quantified variables. -/
def GvOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (qv : List (Id × Typ)) (w : List CV) : Prop :=
  qv.length = w.length ∧ ∀ i (h₁ : i < qv.length) (h₂ : i < w.length), TyOk S qv[i].2 ∧ Holds Fresh Bi (.okExp (storeenv S) w[i].e qv[i].2)

theorem mem_zip_get {α β : Type} {l : List α} {l' : List β} {x : α × β} (h : x ∈ l.zip l') : ∃ i, ∃ (h₁ : i < l.length) (h₂ : i < l'.length), x = (l[i], l'[i]) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_zip] at hi
  exact ⟨i, by omega, by omega, by simp⟩

theorem ren_eq (ks ys : List Id) : (ren ks ys).exp = ks.zip (ys.map .var) := by
  simp [ren]

/-- **The quantified variables are guessed and the condition holds.** -/
theorem guess_ok {us : List Id} {qv : List (Id × Typ)} {w : List CV} {c : Exp} (hq : GvOk Fresh Bi S qv w) (hl : us.length = qv.length) (hn : us.Nodup)
    (hT : ∀ f k, T f = some k → Holds Fresh Bi (.reduceExp S (.call f (aN n)) (some (nE k)))) (hc : evC T n (look us w) c = some (.b true)) :
    QRed Fresh Bi S (.mk (qps (us.zip (qv.map (·.2)))) [.if_ c]) trueqpr := by
  obtain ⟨hw, ho⟩ := hq
  let s : Subst := { exp := us.zip (w.map CV.e) }
  have hsb : SbC T n s (look us w) (fun _ => none) := sbC_zip rfl rfl hn (by simp [hl, hw]) fun i _ h₂ h₃ => by simp [evC_val]
  obtain ⟨c', h1⟩ := evC_ex (Fresh := Fresh) (s := s) rfl c hc
  have h2 := evC_sub hsb c h1 hc
  have hln : (qps (us.zip (qv.map (·.2)))).length = qv.length := by simp [qps, hl]
  have hqs : ∀ i (h₁ : i < (qps (us.zip (qv.map (·.2)))).length) (h₂ : i < us.length) (h₃ : i < qv.length),
      (qps (us.zip (qv.map (·.2))))[i] = .exp us[i] qv[i].2 := by intro i h₁ h₂ h₃; simp [qps]
  refine .head (.stepQuantprems_guess (s := s) (s' := {}) (prs' := [.if_ c]) (prs'' := [.if_ c']) ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ?_ rfl (all2_one (.prem_IF h1))) (prems_if (by simpa [CV.e] using evC_red hT c' h2))
  · refine .okSubst (as' := w.map fun q => .exp q.e) (ps' := qps (us.zip (qv.map (·.2))))
      (ss := (qps (us.zip (qv.map (·.2)))).zipWith (fun p q => { exp := [(p.name, CV.e q)] }) w) (by simp [hln, hw]) rfl (by simp [hln, hw]) ?_ ?_ ?_
    · intro i a b
      rw [hqs i a (by omega) (by omega)]
      simp only [List.getElem_map]
      have hl1 := last_zip hn (es := w.map CV.e) (i := i) (by omega) (by simp at b ⊢; omega)
      simp only [List.getElem_map] at hl1
      exact .arg_EXP (.exp_VAR_subst (Last.mem hl1) hl1)
    · intro i a b
      rw [hqs i a (by omega) (by omega)]
      exact .param_EXP (tyOk_subst (ho i (by omega) (by omega)).1 rfl)
    · intro i a b c
      simp only [List.getElem_map, List.getElem_zipWith]
      rw [hqs i b (by omega) (by omega)]
      exact .okArg_EXP (ho i (by omega) (by omega)).2
  · intro x a h
    obtain ⟨i, h₁, h₂, h3⟩ := mem_zip_get (show (x, a) ∈ us.zip (w.map CV.e) from h)
    simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
    refine ⟨by simpa using CV.val _, qv[i].2, List.mem_iff_getElem.mpr ⟨i, by omega, hqs i _ h₁ (by omega)⟩⟩
  · simpa [s, List.map_fst_zip, hl, hw] using hn
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact .refreshPrems_cons (s₁ := {}) (s := {}) .refreshPrem_IF rfl (fun _ h => by simp at h) .refreshPrems_nil

theorem all2_pick {α β : Type} {R : α → β → Prop} {xs : List α} (h : ∀ x ∈ xs, ∃ y, R x y) {a : α} {b : β} (ha : a ∈ xs) (hb : R a b) :
    ∃ ys, xs.length = ys.length ∧ All2 R xs ys ∧ b ∈ ys := by
  classical
  obtain ⟨ys, hl, h1⟩ := all2_ex (R := fun x y => R x y ∧ (x = a → y = b)) (xs := xs) fun x hx => by
    by_cases hxa : x = a
    · exact ⟨b, hxa ▸ hb, fun _ => rfl⟩
    · obtain ⟨y, hy⟩ := h x hx; exact ⟨y, hy, fun h => (hxa h).elim⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨ys, hl, fun j a b => (h1 j a b).1, List.mem_iff_getElem.mpr ⟨i, by omega, (h1 i hi (by omega)).2 rfl⟩⟩

/-- `x(n)`, a type with one parameter and one instance, stands for its cases at `n`. -/
theorem expand_pick (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {tcs : List TypCase} (hx : lookupTyp S x = some ⟨[.exp N τ], [.mk [.exp N τ'] [.exp (.var N)] (.variant tcs)]⟩)
    {K : ℕ} (hK : szTcs K tcs < K) {a b : TypCase} (ha : a ∈ tcs) (hb : SubstR Fresh (.typcase { exp := [(N, nE n)] } a b)) :
    ∃ tcs', Holds Fresh Bi (.expandTyp S (.var x (aN n)) (.variant tcs')) ∧ b ∈ tcs' := by
  obtain ⟨tcs', hl, h1, h2⟩ := all2_pick (R := fun a b => SubstR Fresh (.typcase { exp := [(N, nE n)] } a b)) (xs := tcs)
    (fun y hy => subst_ex hF K _ (.Tc y) le_rfl (by have := (sTcs K).mem y hy; simp only [Syn.sz]; omega) _) ha hb
  exact ⟨tcs', .expandTyp_def (.reduceTyp_step (.stepTyp_VAR_apply hx) (.reduceTyp_step (.stepTyp_MATCH_match (s := { exp := [(N, nE n)] }) (qs' := []) (ams := []) rfl .stepArgmatch_EXP (.deftyp_VARIANT hl h1)) .reduceTyp_refl)), h2⟩

theorem nodup_app {l l' : List Id} (h : l.Nodup) (h' : l'.Nodup) (hd : ∀ y ∈ l', y ∉ l) : (l ++ l').Nodup :=
  List.nodup_append.mpr ⟨h, h', fun a ha b hb hab => hd b hb (hab ▸ ha)⟩

theorem tupsubst_bs (e : Exp) (ys : List Id) (ts : List Typ) (hl : ys.length = ts.length) :
    tupsubst e (.tup (bsOf (ys.zip ts))) = { exp := ys.zip ((List.range ys.length).map (.sel e)) } := by
  simp only [tupsubst, bsOf]
  congr 1
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp

/-- **`x(n)` accepts the case `m` with the values `l` when its condition holds for `l` and guessed values `w`.** -/
theorem inj_ok (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {tcs : List TypCase} {bv qv : List (Id × Typ)} {l w : List CV} {c : Exp}
    (hx : lookupTyp S x = some ⟨[.exp N τ], [.mk [.exp N τ'] [.exp (.var N)] (.variant tcs)]⟩)
    {K : ℕ} (hK : szTcs K tcs < K) (ha : .mk m (.mk (.tup (bsOf bv)) (.mk (qps qv) [.if_ c])) ∈ tcs)
    (hbv : ∀ q ∈ bv, TyOk S q.2) (hq : GvOk Fresh Bi S qv w) (hl : bv.length = l.length) (hn : (N :: (bv.map (·.1) ++ qv.map (·.1))).Nodup)
    (hT : ∀ f k, T f = some k → Holds Fresh Bi (.reduceExp S (.call f (aN n)) (some (nE k))))
    (hc : evC T n (look (N :: (bv.map (·.1) ++ qv.map (·.1))) (.n n :: (l ++ w))) c = some (.b true)) :
    Holds Fresh Bi (.reduceExp S (.inj (.var x (aN n)) m (.tup (CV.es l)) none) (some (.inj (.var x (aN n)) m (.tup (CV.es l)) (some trueqpr)))) := by
  obtain ⟨hw, ho⟩ := hq
  have hqt : ∀ q ∈ qv, TyOk S q.2 := fun q h => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; exact (ho i hi (by omega)).1
  have hmt : ∀ {qv : List (Id × Typ)} {ys : List Id}, (∀ q ∈ qv, TyOk S q.2) → ys.length = qv.length → ∀ q ∈ ys.zip (qv.map (·.2)), TyOk S q.2 := fun {qv ys} h hl q hq => by
    obtain ⟨i, h₁, h₂, rfl⟩ := mem_zip_get hq
    simp only [List.length_map] at h₂
    simpa using h _ (List.getElem_mem h₂)
  obtain ⟨ys, y1, y2, -, y4⟩ := refB_ex hF bv [] hbv
  obtain ⟨zs, z1, z2, z3, z4⟩ := refP_ex hF qv (N :: ys) hqt
  have hyz : (ys ++ zs).Nodup := nodup_app y2 z2 fun y h h' => z3 y h (.tail _ h')
  -- the condition of the case at `n`
  let s₀ : Subst := { exp := [(N, nE n)] }
  let s₁ : Subst := s₀ ++ ren (bv.map (·.1)) ys ++ ren (qv.map (·.1)) zs
  have e1 : s₁.exp = (N :: (bv.map (·.1) ++ qv.map (·.1))).zip (nE n :: (ys.map .var ++ zs.map .var)) := by
    rw [List.zip_cons_cons, zip_app (by simp [y1])]; rfl
  have h1 : SbC T n s₁ (look (N :: (bv.map (·.1) ++ qv.map (·.1))) (.n n :: (l ++ w))) (look (ys ++ zs) (l ++ w)) := by
    refine sbC_zip rfl e1 hn (by simp [y1, z1]) fun i h₁ h₂ h₃ => ?_
    match i with
    | 0 => simp [evC]
    | i + 1 =>
      simp only [List.getElem_cons_succ]
      have : i < (ys ++ zs).length := by simp at h₂ ⊢; omega
      have h3 := look_get (vs := l ++ w) hyz this (by simpa using h₃)
      rw [← h3]
      simp only [← List.map_append, List.getElem_map, evC]
  obtain ⟨c₁, c1⟩ := evC_ex (Fresh := Fresh) (s := s₁) rfl c hc
  have c1' := evC_sub h1 c c1 hc
  obtain ⟨tcs', hx', hm⟩ := expand_pick (Bi := Bi) hF hx hK ha (b := .mk m (.mk (.tup (bsOf (ys.zip (bv.map (·.2))))) (.mk (qps (zs.zip (qv.map (·.2)))) [.if_ c₁]))) (by
    refine .typcase (.typprems (.refreshTyp_TUP y4) z4 (fun q hq => ?_) (s''' := {}) (prs' := [.if_ c]) ?_ (.typ_TUP rfl fun i a b => ?_) rfl (fun i a b => ?_) rfl (all2_one (.prem_IF c1)))
    · simp only [qps, List.mem_map] at hq
      obtain ⟨⟨z, t⟩, hq, rfl⟩ := hq
      have hz := z3 z (List.of_mem_zip hq).1
      refine ⟨fun u hu => ?_, fun u hu => by cases hu⟩
      rcases List.mem_append.mp (show (u, Exp.var z) ∈ [(N, nE n)] ++ (bv.map (·.1)).zip (ys.map .var) from hu) with h | h
      · simp [nE] at h
      · have := (List.of_mem_zip h).2; simp at this; exact hz (.tail _ this)
    · exact .refreshPrems_cons (s₁ := {}) (s := {}) .refreshPrem_IF rfl (fun _ h => by simp at h) .refreshPrems_nil
    · simp only [bsOf, List.getElem_map]
      exact .typbind (tyOk_subst (hmt hbv y1 _ (List.getElem_mem _)) rfl)
    · simp only [qps, List.getElem_map]
      exact .param_EXP (tyOk_subst (hmt hqt z1 _ (List.getElem_mem _)) rfl))
  -- the payload is put into the condition
  obtain ⟨us, u1, u2, -, u4⟩ := refP_ex hF (zs.zip (qv.map (·.2))) [] (hmt hqt z1)
  have hzl : (zs.zip (qv.map (·.2))).length = qv.length := by simp [z1]
  have hz1 : (zs.zip (qv.map (·.2))).map (·.1) = zs := List.map_fst_zip (by simp [z1])
  have hz2 : (zs.zip (qv.map (·.2))).map (·.2) = qv.map (·.2) := List.map_snd_zip (by simp [z1])
  rw [hz1, hz2] at u4; rw [hzl] at u1
  let s₂ : Subst := tupsubst (.tup (CV.es l)) (.tup (bsOf (ys.zip (bv.map (·.2))))) ++ ren zs us
  have hts := tupsubst_bs (.tup (CV.es l)) ys (bv.map (·.2)) (by simp [y1])
  have e2 : s₂.exp = (ys ++ zs).zip ((List.range ys.length).map (.sel (.tup (CV.es l))) ++ us.map .var) := by
    rw [zip_app (by simp)]; simp only [s₂, hts]; rfl
  have h2 : SbC T n s₂ (look (ys ++ zs) (l ++ w)) (look us w) := by
    refine sbC_zip (by simp only [s₂, hts]; rfl) e2 hyz (by simp [u1, z1]) fun i h₁ h₂ h₃ => ?_
    by_cases hi : i < ys.length
    · have hi' : i < l.length := by omega
      rw [List.getElem_append_left (by simpa using hi), List.getElem_append_left hi']
      simp [evC, evL_val, hi']
    · have : i - ys.length < us.length := by simp at h₁; omega
      have h3 := look_get (vs := w) u2 this (by omega)
      rw [List.getElem_append_right (by simpa using hi), List.getElem_append_right (by omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, evC]
      simpa [y1, hl] using h3
  obtain ⟨c₂, c2⟩ := evC_ex (Fresh := Fresh) (s := s₂) (by simp only [s₂, hts]; rfl) c₁ c1'
  have c2' := evC_sub h2 c₁ c2 c1'
  refine .reduceExp_step (.stepExp_INJ hx' hm (qp' := .mk (qps (us.zip (qv.map (·.2)))) [.if_ c₂]) ?_) (qred_lift (guess_ok ⟨hw, ho⟩ u1 u2 hT c2') _ _ _)
  refine .quantprems u4 (fun q hq => ⟨fun u hu => ?_, fun u hu => ?_⟩) rfl (fun i a b => ?_) rfl (all2_one (.prem_IF c2))
  · rw [hts] at hu
    have := (List.of_mem_zip hu).2; simp at this
  · rw [hts] at hu; cases hu
  · simp only [qps, List.getElem_map]
    exact .param_EXP (tyOk_subst (hmt hqt u1 _ (List.getElem_mem _)) (by rw [hts]))

/-- A case without a condition. -/
theorem inj_tr (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {tcs : List TypCase} {t₀ : Typ} {e : Exp}
    (hx : lookupTyp S x = some ⟨[.exp N τ], [.mk [.exp N τ'] [.exp (.var N)] (.variant tcs)]⟩)
    {K : ℕ} (hK : szTcs K tcs < K) (ha : .mk m (.mk t₀ (.mk [] [])) ∈ tcs) :
    Holds Fresh Bi (.reduceExp S (.inj (.var x (aN n)) m e none) (some (.inj (.var x (aN n)) m e (some trueqpr)))) := by
  obtain ⟨b, hb⟩ := subst_ex hF K _ (.Tc (.mk m (.mk t₀ (.mk [] [])))) le_rfl (by have := (sTcs K).mem _ ha; simp only [Syn.sz]; omega) { exp := [(N, nE n)] }
  obtain ⟨tcs', hx', hm⟩ := expand_pick (Bi := Bi) hF hx hK ha hb
  cases hb with | typcase hb =>
  cases hb with | typprems k₁ k₂ kc k₃ k₄ kl k₅ kl' k₆ =>
  cases k₂; cases k₃
  obtain rfl := List.length_eq_zero_iff.mp kl.symm
  obtain rfl := List.length_eq_zero_iff.mp kl'.symm
  exact reduce_one (.stepExp_INJ hx' hm (.quantprems .refreshParams_nil (by intro q h; simp at h) rfl (fun _ h => by simp at h) rfl (fun _ h => by simp at h)))

end

end RuleTr
