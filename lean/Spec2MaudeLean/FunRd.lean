import Spec2MaudeLean.FunRo
import Spec2MaudeLean.RuleEq

/-!
# Two values of a type have their records in the same order (step H7 of `PLAN.md`)

`A`: names of types whose values contain no records (`nsT`). Every other type has one definition
(`GoodS`), so records at the same position of two values have the same fields in the same order
(`vx_rod`). `patT`: a pattern of a declared type, whose variables have the types of their positions;
then a value of the type and the pattern are in the same order (`rop_pat`), as `call_sound` needs.
-/

namespace RuleTr

set_option linter.unusedSectionVars false

open Formal DefIL RelEv Goal
variable [Maude.Mbs]

set_option autoImplicit true
set_option relaxedAutoImplicit true

mutual
/-- No records in the values of the type. -/
def nsT (A : List Id) : Typ → Bool
  | .op _ => true
  | .tup tbs => nsBs A tbs
  | .iter t _ => nsT A t
  | .var x _ => A.contains x
  | .match_ .. => false
def nsBs (A : List Id) : List TypBind → Bool
  | [] => true
  | .mk _ t :: l => nsT A t && nsBs A l
end

theorem nsBs_iff : ∀ {l : List TypBind}, nsBs A l = true ↔ ∀ b ∈ l, nsT A b.t = true
  | [] => by simp [nsBs]
  | .mk _ t :: l => by simp [nsBs, nsBs_iff, TypBind.t]

def nsD (A : List Id) : DefTyp → Bool
  | .alias_ t => nsT A t
  | .struct _ => false
  | .variant tcs => tcs.all fun tc => nsT A tc.tp.t

mutual
/-- No unfolded definition in the type. -/
def nmT : Typ → Bool
  | .op _ => true
  | .tup tbs => nmBs tbs
  | .iter t _ => nmT t
  | .var _ _ => true
  | .match_ .. => false
def nmBs : List TypBind → Bool
  | [] => true
  | .mk _ t :: l => nmT t && nmBs l
end

theorem nmBs_iff : ∀ {l : List TypBind}, nmBs l = true ↔ ∀ b ∈ l, nmT b.t = true
  | [] => by simp [nmBs]
  | .mk _ t :: l => by simp [nmBs, nmBs_iff, TypBind.t]

/-- The only definition of a type: names are used once. -/
def oneD : DefTyp → Bool
  | .alias_ t => nmT t
  | .struct tfs => decide (tfs.map TypField.a).Nodup && tfs.all fun f => nmT f.tp.t
  | .variant tcs => decide (tcs.map TypCase.m).Nodup && tcs.all fun f => nmT f.tp.t

def GoodS (S : Store) (A : List Id) : Prop := ∀ x ps insts, lookupTyp S x = some ⟨ps, insts⟩ →
  (x ∈ A → ∀ i ∈ insts, nsD A i.dt = true) ∧ (x ∉ A → ∀ i ∈ insts, insts = [i] ∧ oneD i.dt = true)

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {A : List Id}

/-- Values without records are in order with everything. -/
theorem vx_ns (hG : GoodS S A) (h : VX S t v) :
    (nsT A t = true ∨ ∃ x as insts, t = .match_ x as insts ∧ ∀ i ∈ insts, nsD A i.dt = true) → ∀ u, ROd u (strip v) := by
  induction h with
  | num => exact fun _ _ => .num
  | bool => exact fun _ _ => .bool
  | text => exact fun _ _ => .text
  | list _ _ ih =>
    rintro (h | ⟨_, _, _, h, -⟩) u
    · simp only [strip, stripL_eq]
      exact .list fun us _ i h₁ h₂ => by rw [List.getElem_map]; exact ih _ (List.getElem_mem _) (.inl (by simpa [nsT] using h)) _
    · cases h
  | @opt o t h ih =>
    rintro (h' | ⟨_, _, _, h', -⟩) u
    · cases o with
      | none => exact .none
      | some v => simp only [strip]; exact .some fun _ _ => ih v rfl (.inl (by simpa [nsT] using h')) _
    · cases h'
  | tup hl _ ih =>
    rintro (h | ⟨_, _, _, h, -⟩) u
    · simp only [nsT, nsBs_iff] at h
      simp only [strip, stripL_eq]
      exact .tup fun us _ i h₁ h₂ => by
        rw [List.getElem_map]; exact ih i (by simpa using h₂) (by simp at h₂; omega) (.inl (h _ (List.getElem_mem _))) _
    · cases h
  | var hx _ ih =>
    rintro (h | ⟨_, _, _, h, -⟩) u
    · exact ih (.inr ⟨_, _, _, rfl, (hG _ _ _ hx).1 (by simpa [nsT] using h)⟩) u
    · cases h
  | mAl hi _ ih =>
    rintro (h | ⟨_, _, _, h, h'⟩) u
    · cases h
    · cases h; exact ih (.inl (by simpa [nsD, Inst.dt] using h' _ hi)) u
  | mVar t hi hm _ ih =>
    rintro (h | ⟨_, _, _, h, h'⟩) u
    · cases h
    · cases h
      have := h' _ hi
      simp only [nsD, Inst.dt, List.all_eq_true] at this
      simp only [strip]; exact .inj fun _ _ _ _ => ih (.inl (this _ hm)) _
  | mStr t hi =>
    rintro (h | ⟨_, _, _, h, h'⟩) u
    · cases h
    · cases h; have := h' _ hi; simp [nsD, Inst.dt] at this

theorem map_nodup_inj {l : List α} {f : α → β} (h : (l.map f).Nodup) (ha : a ∈ l) (hb : b ∈ l) (he : f a = f b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have : (l.map f)[i]'(by simpa using hi) = (l.map f)[j]'(by simpa using hj) := by simpa using he
  have := (List.Nodup.getElem_inj_iff h).mp this
  subst this; rfl

theorem atoms_eq {l : List ExpField} {tfs : List TypField} (h1 : l.length = tfs.length)
    (h2 : ∀ i (h₁ : i < l.length) (h₂ : i < tfs.length), l[i].a = tfs[i].a) : (l.map stripFd).map ExpField.a = tfs.map TypField.a := by
  refine List.ext_getElem (by simp [h1]) fun i h₁ h₂ => ?_
  simp only [List.length_map] at h₁ h₂
  simpa [stripFd, ExpField.a] using h2 i h₁ h₂

/-- **Two values of a type.** -/
theorem vx_rod (hG : GoodS S A) (h : VX S t w) :
    (nmT t = true ∨ ∃ x as i, t = .match_ x as [i] ∧ oneD i.dt = true) → ∀ u, VX S t u → ROd (strip u) (strip w) := by
  induction h with
  | num => exact fun _ _ _ => .num
  | bool => exact fun _ _ _ => .bool
  | text => exact fun _ _ _ => .text
  | list hi _ ih =>
    rintro (h | ⟨_, _, _, h, -⟩) u hu
    · cases hu with
      | list _ hu =>
        simp only [strip, stripL_eq]
        refine .list fun us he i h₁ h₂ => ?_
        cases he
        rw [List.getElem_map, List.getElem_map]
        exact ih _ (List.getElem_mem _) (.inl (by simpa [nmT] using h)) _ (hu _ (List.getElem_mem _))
      | opt => cases hi
    · cases h
  | @opt o t h ih =>
    rintro (h' | ⟨_, _, _, h', -⟩) u hu
    · cases o with
      | none => exact .none
      | some v =>
        cases hu with
        | list hi => cases hi
        | @opt o' _ hu =>
          cases o' with
          | none => simp only [strip]; exact .some fun _ he => by cases he
          | some u => simp only [strip]; exact .some fun _ he => by cases he; exact ih v rfl (.inl (by simpa [nmT] using h')) _ (hu u rfl)
    · cases h'
  | tup hl _ ih =>
    rintro (h | ⟨_, _, _, h, -⟩) u hu
    · simp only [nmT, nmBs_iff] at h
      cases hu with
      | tup hl' hu =>
        simp only [strip, stripL_eq]
        refine .tup fun us he i h₁ h₂ => ?_
        cases he
        rw [List.getElem_map, List.getElem_map]
        simp only [List.length_map] at h₁ h₂
        exact ih i h₂ (by omega) (.inl (h _ (List.getElem_mem _))) _ (hu i h₁ (by omega))
    · cases h
  | @var x ps insts v as hx hv ih =>
    rintro (h | ⟨_, _, _, h, -⟩) u hu
    · cases hu with
      | var hx' hu =>
        rw [hx] at hx'; cases hx'
        by_cases ha : x ∈ A
        · exact vx_ns hG hv (.inr ⟨_, _, _, rfl, (hG _ _ _ hx).1 ha⟩) _
        · obtain ⟨i, hi, -⟩ := vx_match hv
          obtain ⟨rfl, h2⟩ := (hG _ _ _ hx).2 ha i hi
          exact ih (.inr ⟨_, _, _, rfl, h2⟩) u hu
    · cases h
  | mAl hi _ ih =>
    rintro (h | ⟨_, _, _, h, h'⟩) u hu
    · cases h
    · cases h
      simp only [List.mem_singleton] at hi; subst hi
      cases hu with
      | mAl hi hu => simp at hi; obtain ⟨-, -, rfl⟩ := hi; exact ih (.inl (by simpa [oneD, Inst.dt] using h')) u hu
      | mVar _ hi => simp at hi
      | mStr _ hi => simp at hi
  | mVar t hi hm _ ih =>
    rintro (h | ⟨_, _, _, h, h'⟩) u hu
    · cases h
    · cases h
      simp only [List.mem_singleton] at hi; subst hi
      simp only [oneD, Inst.dt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
      simp only [strip]
      cases hu with
      | mAl hi hu => simp at hi
      | mVar _ hi hm' hu =>
        simp at hi; obtain ⟨-, -, rfl⟩ := hi
        simp only [strip]
        refine .inj fun _ _ _ he => ?_
        simp only [Exp.inj.injEq] at he
        obtain ⟨-, he, rfl, -⟩ := he
        obtain rfl := map_nodup_inj h'.1 hm' hm he
        exact ih (.inl (h'.2 _ hm)) _ hu
      | mStr _ hi => simp at hi
  | @mStr _ _ _ x as tfs efs t hi hl ha _ ih =>
    rintro (h | ⟨_, _, _, h, h'⟩) u hu
    · cases h
    · cases h
      simp only [List.mem_singleton] at hi; subst hi
      simp only [oneD, Inst.dt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
      cases hu with
      | mAl hi hu => simp at hi
      | mVar _ hi => simp at hi
      | @mStr _ _ _ _ _ _ gs _ hi hl' ha' hu =>
        simp at hi; obtain ⟨-, -, rfl⟩ := hi
        simp only [strip, stripF_eq]
        refine .str (fun _ fs he => ?_) fun _ fs he i h₁ h₂ => ?_
        · cases he
          rw [atoms_eq hl' ha', atoms_eq hl ha]; exact ⟨rfl, h'.1⟩
        · cases he
          simp only [List.length_map] at h₁ h₂
          simpa [stripFd, ExpField.e] using ih i h₂ (by omega) (.inl (h'.2 _ (List.getElem_mem _))) _ (hu i h₁ (by omega))

/-! ## `VX` and `ValOf` -/

mutual
theorem ns_nm : ∀ t, nsT A t = true → nmT t = true
  | .op _, _ => rfl
  | .tup tbs, h => nsBs_nm tbs h
  | .iter t _, h => ns_nm t h
  | .var _ _, _ => rfl
  | .match_ .., h => by cases h
theorem nsBs_nm : ∀ l, nsBs A l = true → nmBs l = true
  | [], _ => rfl
  | .mk _ t :: l, h => by
    simp only [nsBs, nmBs, Bool.and_eq_true] at h ⊢
    exact ⟨ns_nm t h.1, nsBs_nm l h.2⟩
end

def nmD : DefTyp → Prop
  | .alias_ t => nmT t = true
  | .struct tfs => ∀ f ∈ tfs, nmT f.tp.t = true
  | .variant tcs => ∀ f ∈ tcs, nmT f.tp.t = true

theorem good_nm (hG : GoodS S A) (hx : lookupTyp S x = some ⟨ps, insts⟩) : ∀ i ∈ insts, nmD i.dt := by
  intro i hi
  by_cases ha : x ∈ A
  · have := (hG _ _ _ hx).1 ha i hi
    generalize i.dt = d at this
    cases d with
    | alias_ t => exact ns_nm _ this
    | struct => cases this
    | variant tcs => simp only [nsD, List.all_eq_true] at this; exact fun f hf => ns_nm _ (this f hf)
  · have := ((hG _ _ _ hx).2 ha i hi).2
    generalize i.dt = d at this
    cases d <;> simp only [oneD, Bool.and_eq_true, List.all_eq_true] at this
    exacts [this, this.2, this.2]

theorem tc_mem {tc : TypCase} {tcs : List TypCase} (h : tc ∈ tcs) : .mk tc.m (.mk tc.tp.t tc.tp.qp) ∈ tcs := by
  obtain ⟨m, ⟨t', qp⟩⟩ := tc; exact h

theorem vx_valOf (hG : GoodS S A) (hT : GtS S) (h : VX S t v) : IsVal v → gt S t = true →
    (nmT t = true → ValOf S t v) ∧ ∀ x as insts, t = .match_ x as insts → (∀ i ∈ insts, nmD i.dt) →
      ∀ y ps as', lookupTyp S y = some ⟨ps, insts⟩ → ps.all isExpParam = true → ValOf S (.var y as') v := by
  induction h with
  | @num o n h =>
    refine fun _ _ => ⟨fun _ => ?_, by simp⟩
    cases o <;> cases n <;> first | (cases h; done) | constructor
  | bool => exact fun _ _ => ⟨fun _ => .bool _, by simp⟩
  | text => exact fun _ _ => ⟨fun _ => .text _, by simp⟩
  | @list it vs t hi h ih =>
    refine fun hv hg => ⟨fun hn => ?_, by simp⟩
    cases hv with
    | list _ hv =>
      have key : ∀ v ∈ vs, ValOf S t v := fun v hm => (ih v hm (hv v hm) (by simpa [gt] using hg)).1 (by simpa [nmT] using hn)
      cases it with
      | quest => cases hi
      | star => exact .list key
      | plus => exact .plus (by simpa [lsOk] using hi) key
      | sup y e => exact .sup y e key
  | opt h ih =>
    refine fun hv hg => ⟨fun hn => ?_, by simp⟩
    cases hv with
    | opt _ hv => exact .opt fun v hm => (ih v hm (hv v hm) (by simpa [gt] using hg)).1 (by simpa [nmT] using hn)
  | tup hl h ih =>
    refine fun hv hg => ⟨fun hn => ?_, by simp⟩
    simp only [gt, gtBs_iff] at hg
    simp only [nmT, nmBs_iff] at hn
    cases hv with
    | tup _ hv => exact .tup hl fun i h₁ h₂ => (ih i h₁ h₂ (hv _ (List.getElem_mem _)) (hg _ (List.getElem_mem _))).1 (hn _ (List.getElem_mem _))
  | var hx h ih =>
    refine fun hv hg => ⟨fun _ => ?_, by simp⟩
    simp only [gt, Bool.and_eq_true, hx] at hg
    exact (ih hv (by simp only [gt, Bool.and_eq_true, gtIs_iff]; exact ⟨rfl, hT _ _ _ hx hg.2⟩)).2 _ _ _ rfl (good_nm hG hx) _ _ _ hx hg.2
  | mAl hi h ih =>
    refine fun hv hg => ⟨(fun hn => by cases hn), fun x as insts he hn y ps as' hx hp => ?_⟩
    cases he
    simp only [gt, Bool.and_eq_true, gtIs_iff] at hg
    have h1 := hg.2 _ hi
    simp only [gtI, gtD, Bool.and_eq_true] at h1
    exact .syn hx hp hi ((ih hv h1.2).1 (hn _ hi))
  | mVar t hi hm h ih =>
    refine fun hv hg => ⟨(fun hn => by cases hn), fun x as insts he hn y ps as' hx hp => ?_⟩
    cases he
    simp only [gt, Bool.and_eq_true, gtIs_iff] at hg
    have h1 := hg.2 _ hi
    simp only [gtI, gtD, Bool.and_eq_true, gtCs_iff] at h1
    cases hv with
    | inj _ _ _ hv =>
      exact .inj t hx hp hi (tc_mem hm) ((ih hv (h1.2 _ hm)).1 (hn _ hi _ hm))
  | mStr t hi hl ha h ih =>
    refine fun hv hg => ⟨(fun hn => by cases hn), fun x as insts he hn y ps as' hx hp => ?_⟩
    cases he
    simp only [gt, Bool.and_eq_true, gtIs_iff] at hg
    have h1 := hg.2 _ hi
    simp only [gtI, gtD, Bool.and_eq_true, gtFs_iff] at h1
    cases hv with
    | str _ _ hq hv =>
      exact .str t hx hp hi hl (fun i h₁ h₂ => ⟨ha i h₁ h₂, hq _ (List.getElem_mem _)⟩)
        fun i h₁ h₂ => (ih i h₁ h₂ (hv _ (List.getElem_mem _)) (h1.2 _ (List.getElem_mem _)).1).1 (hn _ hi _ (List.getElem_mem _))

/-! ## Patterns -/

/-- `a` is `b`, or an alias of it (through closed names). -/
def alT (S : Store) : ℕ → Typ → Typ → Bool
  | 0, a, b => tyB a b
  | n + 1, a, b => tyB a b || match a with
    | .var x [] => match decl S x with | some (.alias_ t) => tyOkB S 8 t && alT S n t b | _ => false
    | _ => false

inductive AlT (S : Store) : Typ → Typ → Prop
  | refl : AlT S t t
  | step (h : lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ t)]⟩) (ht : TyOk S t) (h' : AlT S t t') : AlT S (.var x []) t'

theorem alT_sound : ∀ {n a b}, alT S n a b = true → AlT S a b
  | 0, _, _, h => by rw [alT] at h; rw [tyB_eq h]; exact .refl
  | n + 1, a, b, h => by
    unfold alT at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [tyB_eq h]; exact .refl
    · split at h
      · split at h
        · rename_i h'
          rw [Bool.and_eq_true] at h
          exact .step (decl_eq h') (tyOkB_sound h.1) (alT_sound h.2)
        · cases h
      · cases h

theorem AlT.vx (h : AlT S t t') (hv : VX S t' v) : VX S t v := by
  induction h with
  | refl => exact hv
  | step h _ _ ih => exact .var h (.mAl (.head _) (ih hv))

mutual
/-- `p` is a pattern of the type `t`: each variable has the type of its position. -/
def patT (S : Store) (qv : List (Id × Typ)) : Typ → Exp → Bool
  | t, .var x => nmT t && qv.all fun q => q.1 != x || alT S 8 t q.2
  | .tup tbs, .tup es => patTs S qv tbs es
  | .var x [], .inj _ m e _ => match declV S x with
    | some tcs => decide (tcs.map TypCase.m).Nodup && tcs.any (fun tc => tc.m == m) && tcs.all fun tc => tc.m != m || patT S qv tc.tp.t e
    | none => false
  | _, .num _ | _, .bool _ | _, .text _ => true
  | _, _ => false
def patTs (S : Store) (qv : List (Id × Typ)) : List TypBind → List Exp → Bool
  | [], [] => true
  | .mk _ t :: tbs, e :: es => (patT S qv t e && tyOkB S 8 t) && patTs S qv tbs es
  | _, _ => false
end

theorem patTs_iff : ∀ {tbs : List TypBind} {es : List Exp}, patTs S qv tbs es = true →
    tbs.length = es.length ∧ ∀ i (h₁ : i < tbs.length) (h₂ : i < es.length), patT S qv tbs[i].t es[i] = true ∧ TyOk S tbs[i].t
  | [], [], _ => ⟨rfl, by simp⟩
  | .mk _ t :: tbs, e :: es, h => by
    simp only [patTs, Bool.and_eq_true] at h
    obtain ⟨a, b⟩ := patTs_iff h.2
    refine ⟨by simp [a], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero => exact ⟨h.1.1, tyOkB_sound h.1.2⟩
    | succ i => exact b i (by simpa using h₁) (by simpa using h₂)
  | [], _ :: _, h | _ :: _, [], h => by simp [patTs] at h

theorem rop_pat (hG : GoodS S A) (hT : GtS S) {qv : List (Id × Typ)} (hq : ∀ q ∈ qv, gt S q.2 = true) :
    ∀ (n : ℕ) (e : Exp) (t : Typ) (v : Exp), sizeOf e ≤ n → patT S qv t e = true → VX S t v → ROp (QV Fresh Bi S (qps qv)) (strip v) e := by
  intro n
  induction n with
  | zero => intro e _ _ h; cases e <;> simp at h
  | succ n ih =>
    intro e t v hn hp hv
    cases e with
    | var x =>
      simp only [patT, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
      refine .var ?_
      rintro w ⟨t₁, t₂, u, h1, h2, h3, rfl⟩
      simp only [qps, List.mem_map, Param.exp.injEq] at h1
      obtain ⟨q, h4, h5, rfl⟩ := h1
      have h6 := alT_sound ((hp.2 q h4).resolve_left fun h => h h5)
      obtain ⟨-, h7⟩ := vx_reach hT h2 (hq q h4)
      have h8 := h7 _ (valOf_vx h3)
      exact vx_rod hG (h6.vx h8) (.inl hp.1) _ hv
    | tup es =>
      cases t with
      | tup tbs =>
        simp only [patT] at hp
        obtain ⟨h1, h2⟩ := patTs_iff hp
        cases hv with
        | tup hl h =>
          simp only [strip, stripL_eq]
          refine .tup fun us he i h₁ h₂ => ?_
          cases he
          simp only [List.length_map] at h₁
          rw [List.getElem_map]
          have := List.sizeOf_lt_of_mem (List.getElem_mem h₂)
          simp at hn
          exact ih _ _ _ (by omega) (h2 i (by omega) h₂).1 (h i h₁ (by omega))
      | _ => simp [patT] at hp
    | inj t' m e q =>
      unfold patT at hp; split at hp
      all_goals first | (rename_i he; cases he; done) | skip
      · rename_i x _ _ _ _ he
        cases he
        split at hp
        · rename_i tcs hd
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
          cases hv with
          | var hx h =>
            rw [declV_eq hd] at hx; cases hx
            cases h with
            | mAl hi => simp at hi
            | mStr _ hi => simp at hi
            | mVar _ hi hm h =>
              simp at hi; obtain ⟨-, -, rfl⟩ := hi
              simp only [strip]
              refine .inj fun _ _ _ he => ?_
              simp only [Exp.inj.injEq] at he
              obtain ⟨-, he, rfl, -⟩ := he
              simp at hn
              exact ih _ _ _ (by omega) ((hp.2 _ hm).resolve_left fun h => h he) h
        · cases hp
      · cases hp
    | num => exact .data rfl .num
    | bool => exact .data rfl .bool
    | text => exact .data rfl .text
    | _ => first | (simp [patT] at hp; done) | (unfold patT at hp; cases hp)

end

/-! ## The tests on the store -/

def gtSB (S : Store) : Bool := S.typ.all fun p => match p.2 with | ⟨ps, insts⟩ => !ps.all isExpParam || insts.all (gtI S)

theorem gtSB_sound (h : gtSB S = true) : GtS S := by
  intro x ps insts hl hp i hi
  have := List.all_eq_true.mp h _ (Encode.lookup_mem hl)
  simp only [hp, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  exact this i hi

/-- Names whose types may contain records, found by iteration. -/
def recN (S : Store) : ℕ → List Id
  | 0 => S.typ.map (·.1)
  | n + 1 => let A := recN S n
    A.filter fun x => match lookupTyp S x with | some ⟨_, insts⟩ => insts.all fun i => nsD A i.dt | none => false

def goodB (S : Store) (A : List Id) : Bool := S.typ.all fun p => match p.2 with
  | ⟨_, insts⟩ => if A.contains p.1 then insts.all fun i => nsD A i.dt else match insts with | [] => true | [i] => oneD i.dt | _ => false

theorem goodB_sound (h : goodB S A = true) : GoodS S A := by
  intro x ps insts hl
  have := List.all_eq_true.mp h _ (Encode.lookup_mem hl)
  simp only [List.contains_eq_mem, decide_eq_true_eq] at this
  constructor
  · intro ha i hi
    simp only [ha, if_true, List.all_eq_true] at this; exact this i hi
  · intro ha i hi
    simp only [ha, if_false] at this
    split at this
    · cases hi
    · simp only [List.mem_singleton] at hi; subst hi; exact ⟨rfl, this⟩
    · cases this

end RuleTr
