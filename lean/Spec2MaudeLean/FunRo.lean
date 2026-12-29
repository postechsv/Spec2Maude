import Spec2MaudeLean.FunMa
import Spec2MaudeLean.RuleWt

/-!
# Values of a type, also of an unfolded type (step H7 of `PLAN.md`)

`VX S t v`: `v` is a value of `t`, where `t` may be an unfolded definition (`match_`). Unlike `ValOf`,
it survives reduction and the substitution of values, read backwards (`vx_reach`): what is a value of
the reduced type is a value of the type. `gt`: only expressions are parameters and arguments.
-/

namespace RuleTr

set_option linter.unusedSectionVars false

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

def isExpArg : Arg → Bool | .exp _ => true | _ => false

def _root_.Formal.Inst.dt : Inst → DefTyp | .mk _ _ dt => dt

def isQt : Iter → Bool | .quest => true | _ => false

def numK : NumTyp → Num → Bool
  | .nat, .nat _ | .int, .int _ | .rat, .rat _ | .real, .real _ => true
  | _, _ => false

/-- An iteration that holds lists of the length `n`. -/
def lsOk (n : ℕ) : Iter → Bool | .quest => false | .plus => n != 0 | _ => true

/-- `v` is a value of `t`. -/
inductive VX (S : Store) : Typ → Exp → Prop
  | num (h : numK o n = true) : VX S (.op (.num o)) (.num n)
  | bool (b : Bool) : VX S (.op .bool) (.bool b)
  | text (s : String) : VX S (.op .text) (.text s)
  | list (hi : lsOk vs.length it = true) (h : ∀ v ∈ vs, VX S t v) : VX S (.iter t it) (.list vs)
  | opt (h : ∀ v ∈ o, VX S t v) : VX S (.iter t .quest) (.opt o)
  | tup {tbs : List TypBind} {vs : List Exp} (hl : vs.length = tbs.length)
      (h : ∀ i (h₁ : i < vs.length) (h₂ : i < tbs.length), VX S tbs[i].t vs[i]) : VX S (.tup tbs) (.tup vs)
  | var (hx : lookupTyp S x = some ⟨ps, insts⟩) (h : VX S (.match_ x [] insts) v) : VX S (.var x as) v
  | mAl (hi : .mk qs ias (.alias_ t) ∈ insts) (h : VX S t v) : VX S (.match_ x as insts) v
  | mVar {tcs : List TypCase} (t : Typ) (hi : .mk qs ias (.variant tcs) ∈ insts) (hm : tc ∈ tcs) (h : VX S tc.tp.t e) :
      VX S (.match_ x as insts) (.inj t tc.m e q)
  | mStr {tfs : List TypField} {efs : List ExpField} (t : Typ) (hi : .mk qs ias (.struct tfs) ∈ insts) (hl : efs.length = tfs.length)
      (ha : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), efs[i].a = tfs[i].a)
      (h : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), VX S tfs[i].tp.t efs[i].e) : VX S (.match_ x as insts) (.str t efs)

mutual
def gt (S : Store) : Typ → Bool
  | .op _ => true
  | .tup tbs => gtBs S tbs
  | .iter t _ => gt S t
  | .var x as => as.all isExpArg && match lookupTyp S x with | some ⟨ps, _⟩ => ps.all isExpParam | none => true
  | .match_ _ as insts => as.all isExpArg && gtIs S insts
def gtBs (S : Store) : List TypBind → Bool
  | [] => true
  | .mk _ t :: l => gt S t && gtBs S l
def gtIs (S : Store) : List Inst → Bool
  | [] => true
  | .mk qs as dt :: l => (qs.all isExpParam && as.all isExpArg && gtD S dt) && gtIs S l
def gtD (S : Store) : DefTyp → Bool
  | .alias_ t => gt S t
  | .struct tfs => gtFs S tfs
  | .variant tcs => gtCs S tcs
def gtFs (S : Store) : List TypField → Bool
  | [] => true
  | .mk _ (.mk t (.mk [] [])) :: l => gt S t && gtFs S l
  | _ => false
def gtCs (S : Store) : List TypCase → Bool
  | [] => true
  | .mk _ (.mk t _) :: l => gt S t && gtCs S l
end

def gtI (S : Store) : Inst → Bool | .mk qs as dt => qs.all isExpParam && as.all isExpArg && gtD S dt

theorem gtBs_iff : ∀ {l : List TypBind}, gtBs S l = true ↔ ∀ b ∈ l, gt S b.t = true
  | [] => by simp [gtBs]
  | .mk _ t :: l => by simp [gtBs, gtBs_iff, TypBind.t]
theorem gtIs_iff : ∀ {l : List Inst}, gtIs S l = true ↔ ∀ b ∈ l, gtI S b = true
  | [] => by simp [gtIs]
  | .mk _ _ t :: l => by simp [gtIs, gtIs_iff, gtI]
theorem gtFs_iff : ∀ {l : List TypField}, gtFs S l = true ↔ ∀ b ∈ l, gt S b.tp.t = true ∧ b.tp.qp = trueqpr
  | [] => by simp [gtFs]
  | .mk _ (.mk t (.mk [] [])) :: l => by simp [gtFs, gtFs_iff, TypField.tp, TypPrems.t, TypPrems.qp, trueqpr]
  | .mk _ (.mk t (.mk (_ :: _) _)) :: l | .mk _ (.mk t (.mk [] (_ :: _))) :: l => by simp [gtFs, TypField.tp, TypPrems.qp, trueqpr]
theorem gtCs_iff : ∀ {l : List TypCase}, gtCs S l = true ↔ ∀ b ∈ l, gt S b.tp.t = true
  | [] => by simp [gtCs]
  | .mk _ (.mk t _) :: l => by simp [gtCs, gtCs_iff, TypCase.tp, TypPrems.t]

/-- Every declaration without type parameters has only `gt` types. -/
def GtS (S : Store) : Prop := ∀ x ps insts, lookupTyp S x = some ⟨ps, insts⟩ → ps.all isExpParam = true → ∀ i ∈ insts, gtI S i = true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

theorem vx_match (h : VX S (.match_ x as insts) v) : ∃ i ∈ insts, ∀ x' as' insts', i ∈ insts' → VX S (.match_ x' as' insts') v := by
  cases h with
  | mAl hi h => exact ⟨_, hi, fun _ _ _ hi => .mAl hi h⟩
  | mVar t hi hm h => exact ⟨_, hi, fun _ _ _ hi => .mVar t hi hm h⟩
  | mStr t hi hl ha h => exact ⟨_, hi, fun _ _ _ hi => .mStr t hi hl ha h⟩

/-- `v` is a value of the definition `dt`. -/
def VD (S : Store) (dt : DefTyp) (v : Exp) : Prop := VX S (.match_ "" [] [.mk [] [] dt]) v

theorem vd_of (h : VX S (.match_ x as insts) v) : ∃ i ∈ insts, VD S i.dt v := by
  cases h with
  | mAl hi h => exact ⟨_, hi, .mAl (.head _) h⟩
  | mVar t hi hm h => exact ⟨_, hi, .mVar t (.head _) hm h⟩
  | mStr t hi hl ha h => exact ⟨_, hi, .mStr t (.head _) hl ha h⟩

theorem of_vd {i : Inst} (hi : i ∈ insts) (h : VD S i.dt v) : VX S (.match_ x as insts) v := by
  obtain ⟨qs, ias, dt⟩ := i
  unfold VD at h
  cases h with
  | mAl h1 h => simp only [List.mem_singleton, Inst.mk.injEq, Inst.dt] at h1; obtain ⟨-, -, rfl⟩ := h1; exact .mAl hi h
  | mVar t h1 hm h => simp only [List.mem_singleton, Inst.mk.injEq, Inst.dt] at h1; obtain ⟨-, -, rfl⟩ := h1; exact .mVar t hi hm h
  | mStr t h1 hl ha h => simp only [List.mem_singleton, Inst.mk.injEq, Inst.dt] at h1; obtain ⟨-, -, rfl⟩ := h1; exact .mStr t hi hl ha h

/-! ## Substitution -/

/-- `t'` has only values of `t`. -/
def Bk (S : Store) (t t' : Typ) : Prop := gt S t = true → gt S t' = true ∧ ∀ v, VX S t' v → VX S t v

def SubB (S : Store) : SJ → Prop
  | .refreshParams ps ps' s => ExpPs ps → s.typ = [] ∧ ExpPs ps'
  | .refreshTyp t t' s => (gt S t = true → s.typ = []) ∧ Bk S t t'
  | .refreshTypbinds bs bs' s => gtBs S bs = true → s.typ = [] ∧ bs.length = bs'.length ∧
      ∀ i (h₁ : i < bs.length) (h₂ : i < bs'.length), gt S bs'[i].t = true ∧ ∀ v, VX S bs'[i].t v → VX S bs[i].t v
  | .typ s t t' => s.typ = [] → Bk S t t'
  | .deftyp s d d' => s.typ = [] → gtD S d = true → gtD S d' = true ∧ ∀ v, VD S d' v → VD S d v
  | .typfield s f f' => s.typ = [] → f.a = f'.a ∧ Bk S f.tp.t f'.tp.t ∧ (f.tp.qp = trueqpr → f'.tp.qp = trueqpr)
  | .typcase s f f' => s.typ = [] → f.m = f'.m ∧ Bk S f.tp.t f'.tp.t
  | .typprems s p p' => s.typ = [] → Bk S p.t p'.t ∧ (p.qp = trueqpr → p'.qp = trueqpr)
  | .typbind s b b' => s.typ = [] → Bk S b.t b'.t
  | .iter _ i i' => isQt i = isQt i' ∧ ∀ n, lsOk n i = lsOk n i'
  | .arg _ a a' => isExpArg a = isExpArg a'
  | .param _ p p' => isExpParam p = isExpParam p'
  | .inst s i i' => s.typ = [] → gtI S i = true → gtI S i' = true ∧ ∀ v, VD S i'.dt v → VD S i.dt v
  | _ => True

theorem all_of_all2 {p : α → Bool} {l l' : List α} (hl : l.length = l'.length) (h : All2 (fun a b => p a = p b) l l') (ha : l.all p = true) :
    l'.all p = true := by
  rw [List.all_eq_true] at ha ⊢
  intro b hb; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [← h i (hl ▸ hi) hi]; exact ha _ (List.getElem_mem _)

theorem app_typ {s s' : Subst} (h : s.typ = []) (h' : s'.typ = []) : (s ++ s').typ = [] := by
  show s.typ ++ s'.typ = []; rw [h, h']; rfl

theorem refIter {it it' : Iter} {s : Subst} (h : RefreshIter Fresh it it' s) : s.typ = [] ∧ isQt it = isQt it' ∧ ∀ n, lsOk n it = lsOk n it' := by
  cases it with
  | sup x e => obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl, fun _ => rfl⟩
  | _ => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, fun _ => rfl⟩

theorem subB {j : SJ} (h : SubstR Fresh j) : SubB S j := by
  induction h
  case refreshParams_nil => exact fun _ => ⟨rfl, by simp [ExpPs]⟩
  case refreshParams_cons h₁ hd hl h₂ h₃ ih₂ ih₃ =>
    rename_i p₁ p₁' s₁ ps' ps qs s
    intro hp
    have h1 := hp _ (.head _)
    cases p₁ with
    | exp x t =>
      obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := h₁
      obtain ⟨a, b⟩ := ih₃ fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have h2 := ih₂ i (hl ▸ hi) hi
        rw [← show isExpParam _ = isExpParam _ from h2]; exact hp _ (.tail _ (List.getElem_mem _))
      refine ⟨app_typ rfl a, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      exacts [rfl, b q hq]
    | _ => simp [isExpParam] at h1
  case refreshTyp_TUP ih =>
    refine ⟨fun h => (ih (by simpa [gt] using h)).1, fun h => ?_⟩
    obtain ⟨-, hl, a⟩ := ih (by simpa [gt] using h)
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [gt, gtBs_iff]; intro b hb; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb; exact (a i (hl ▸ hi) hi).1
    · cases hv with
      | tup hl' h' => exact .tup (by omega) fun i h₁ h₂ => (a i h₂ (by omega)).2 _ (h' i h₁ (by omega))
  case refreshTypbinds_nil => exact fun _ => ⟨rfl, rfl, by simp⟩
  case refreshTypbinds_cons h₁ hl h₂ h₃ ih₂ ih₃ =>
    rename_i tb₁ tb₁' s₁ tbs ubs tbs' s
    intro hp
    obtain ⟨x, t⟩ := tb₁
    obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := h₁
    simp only [gtBs, Bool.and_eq_true] at hp
    rw [gtBs_iff] at hp
    have h2 := fun i h₁ h₂ => ih₂ i h₁ h₂ rfl (hp.2 _ (List.getElem_mem h₁))
    obtain ⟨a, b, c⟩ := ih₃ (gtBs_iff.mpr fun q hq => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq; exact (h2 i (hl ▸ hi) hi).1)
    refine ⟨app_typ rfl a, by simp [hl, b], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero => exact ⟨hp.1, fun _ h => h⟩
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h₁ h₂
      simp only [List.getElem_cons_succ]
      exact ⟨(c i (hl ▸ h₁) h₂).1, fun v hv => (h2 i h₁ (hl ▸ h₁)).2 v ((c i (hl ▸ h₁) h₂).2 v hv)⟩
  case refreshTyp_VAR | refreshTyp_optyp | refreshTyp_ITER | refreshTyp_MATCH => exact ⟨fun _ => rfl, fun h => ⟨h, fun _ h => h⟩⟩
  case typ_VAR_subst h _ => intro hs; rw [hs] at h; cases h
  case typ_VAR hl _ ih =>
    intro _ h
    simp only [gt, Bool.and_eq_true] at h ⊢
    refine ⟨⟨all_of_all2 hl ih h.1, h.2⟩, fun v hv => ?_⟩
    cases hv with | var hx h => exact .var hx h
  case typ_optyp => exact fun _ h => ⟨h, fun _ h => h⟩
  case typ_TUP hl _ ih =>
    intro hs h
    simp only [gt, gtBs_iff] at h ⊢
    have h2 := fun i h₁ h₂ => ih i h₁ h₂ hs (h _ (List.getElem_mem h₁))
    refine ⟨fun b hb => ?_, fun v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb; exact (h2 i (hl ▸ hi) hi).1
    · cases hv with
      | tup hl' h' => exact .tup (by omega) fun i h₁ h₂ => (h2 i h₂ (by omega)).2 _ (h' i h₁ (by omega))
  case typ_ITER h₁ _ _ ih₂ ih₃ =>
    intro hs h
    obtain ⟨a, b⟩ := refIter h₁
    obtain ⟨c, d⟩ := ih₂ (app_typ hs a) (by simpa [gt] using h)
    have e := b.1.trans ih₃.1
    have e' := fun n => (b.2 n).trans (ih₃.2 n)
    refine ⟨by simpa [gt] using c, fun v hv => ?_⟩
    cases hv with
    | list hi h' => exact .list ((e' _).trans hi) fun v hv => d v (h' v hv)
    | opt h' =>
      have h3 : isQt _ = true := e
      unfold isQt at h3; split at h3
      · exact .opt fun v hv => d v (h' v hv)
      · cases h3
  case typ_MATCH hl _ hl' _ ih₁ ih₂ =>
    intro hs h
    simp only [gt, gtIs_iff, Bool.and_eq_true] at h ⊢
    have h2 := fun i h₁ h₂ => ih₂ i h₁ h₂ hs (h.2 _ (List.getElem_mem h₁))
    refine ⟨⟨all_of_all2 hl ih₁ h.1, fun b hb => ?_⟩, fun v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb; exact (h2 i (hl' ▸ hi) hi).1
    · obtain ⟨i, hi, hv⟩ := vd_of hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      exact of_vd (List.getElem_mem (hl' ▸ hj)) ((h2 j (hl' ▸ hj) hj).2 v hv)
  case deftyp_ALIAS ih =>
    intro hs h
    obtain ⟨a, b⟩ := ih hs (by simpa [gtD] using h)
    refine ⟨by simpa [gtD] using a, fun v hv => ?_⟩
    unfold VD at hv ⊢
    cases hv with
    | mAl hi h => simp at hi; obtain ⟨-, -, rfl⟩ := hi; exact .mAl (.head _) (b v h)
    | mVar _ hi => simp at hi
    | mStr _ hi => simp at hi
  case deftyp_STRUCT hl _ ih =>
    intro hs h
    simp only [gtD, gtFs_iff] at h ⊢
    have h2 := fun i h₁ h₂ => ih i h₁ h₂ hs
    refine ⟨fun b hb => ?_, fun v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb; exact ⟨((h2 i (hl ▸ hi) hi).2.1 (h _ (List.getElem_mem _)).1).1, (h2 i (hl ▸ hi) hi).2.2 (h _ (List.getElem_mem _)).2⟩
    · unfold VD at hv ⊢
      cases hv with
      | mAl hi => simp at hi
      | mVar _ hi => simp at hi
      | mStr t hi hl' ha h' =>
        simp at hi; obtain ⟨-, -, rfl⟩ := hi
        exact .mStr t (.head _) (by omega) (fun i h₁ h₂ => (ha i h₁ (by omega)).trans (h2 i h₂ (by omega)).1.symm)
          fun i h₁ h₂ => ((h2 i h₂ (by omega)).2.1 (h _ (List.getElem_mem _)).1).2 _ (h' i h₁ (by omega))
  case deftyp_VARIANT hl _ ih =>
    intro hs h
    simp only [gtD, gtCs_iff] at h ⊢
    have h2 := fun i h₁ h₂ => ih i h₁ h₂ hs
    refine ⟨fun b hb => ?_, fun v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb; exact ((h2 i (hl ▸ hi) hi).2 (h _ (List.getElem_mem _))).1
    · unfold VD at hv ⊢
      cases hv with
      | mAl hi => simp at hi
      | mStr _ hi => simp at hi
      | mVar t hi hm h' =>
        simp at hi; obtain ⟨-, -, rfl⟩ := hi
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        rw [← (h2 i (hl ▸ hi) hi).1]
        exact .mVar t (.head _) (List.getElem_mem _) (((h2 i (hl ▸ hi) hi).2 (h _ (List.getElem_mem _))).2 _ h')
  case typfield ih => exact fun hs => ⟨rfl, ih hs⟩
  case typcase ih => exact fun hs => ⟨rfl, (ih hs).1⟩
  case typbind ih => exact fun hs => ih hs
  case iter_QUEST | iter_STAR | iter_PLUS | iter_SUP => exact ⟨rfl, fun _ => rfl⟩
  case arg_TYP | arg_EXP | arg_FUN | arg_GRAM => rfl
  case param_TYP | param_EXP | param_FUN | param_GRAM => rfl
  case typprems h₂ _ h₃ _ hl _ hl' _ ih₁ _ _ ih₄ _ _ =>
    intro hs
    refine ⟨fun h => ?_, fun h => ?_⟩
    swap
    · simp only [TypPrems.qp, trueqpr, QuantPrems.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      cases h₂; cases h₃
      exact ⟨List.eq_nil_of_length_eq_zero hl.symm, List.eq_nil_of_length_eq_zero hl'.symm⟩
    obtain ⟨a, b⟩ := ih₁.2 h
    obtain ⟨c, d⟩ := ih₄ hs a
    exact ⟨c, fun v hv => b v (d v hv)⟩
  case inst hl _ hl' _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro hs h
    simp only [gtI, Bool.and_eq_true] at h ⊢
    obtain ⟨a, b⟩ := ih₁ (by simpa [ExpPs] using h.1.1)
    obtain ⟨c, d⟩ := ih₄ (app_typ hs a) h.2
    exact ⟨⟨⟨all_of_all2 hl ih₂ (by simpa [ExpPs] using b), all_of_all2 hl' ih₃ h.1.2⟩, c⟩, d⟩
  all_goals trivial

/-! ## Steps -/

theorem stepArg_exp (h : Holds Fresh Bi (.stepArg S a (some a'))) : isExpArg a = isExpArg a' := by cases h <;> rfl
theorem stepParam_exp (h : Holds Fresh Bi (.stepParam S a (some a'))) : isExpParam a = isExpParam a' := by cases h <;> rfl

theorem all_set' {p : α → Bool} {l : List α} {n : ℕ} (ha : l.all p = true) (h : p a = true) : (l.set n a).all p = true := by
  rw [List.all_eq_true] at ha ⊢
  intro b hb; rcases List.mem_or_eq_of_mem_set hb with hb | rfl
  exacts [ha b hb, h]

theorem all_get {p : α → Bool} {l : List α} {n : ℕ} (ha : l.all p = true) (h : l[n]? = some a) : p a = true :=
  List.all_eq_true.mp ha _ (List.mem_of_getElem? h)

def AM (ams : List ArgMatch) : Prop := ∀ m ∈ ams, isExpArg m.1 = true ∧ isExpArg m.2 = true

/-- Matching expression arguments does not bind types. -/
def ArgB : J → Prop
  | .stepArgmatchPlain _ ams (some ams') => AM ams → AM ams'
  | .stepArgmatch _ qs ams s qs' (some ams') => ExpPs qs → AM ams → s.typ = [] ∧ ExpPs qs' ∧ AM ams'
  | .stepExpmatch _ qs _ s qs' (some _) => ExpPs qs → s.typ = [] ∧ ExpPs qs'
  | _ => True

theorem expPs_subst {qs qs' : List Param} {s : Subst} (hl : qs.length = qs'.length) (h : All2 (fun a b => SubstR Fresh (.param s a b)) qs qs') (hq : ExpPs qs) :
    ExpPs qs' := by
  have := all_of_all2 (p := isExpParam) hl (fun i h₁ h₂ => subB (S := {}) (h i h₁ h₂)) (by simpa [ExpPs] using hq)
  simpa [ExpPs] using this

theorem expPs_app {a b : List Param} : ExpPs (a ++ b) ↔ ExpPs a ∧ ExpPs b := by simp [ExpPs, or_imp, forall_and]
theorem am_app {a b : List ArgMatch} : AM (a ++ b) ↔ AM a ∧ AM b := by
  simp only [AM, List.mem_append, or_imp, forall_and]; tauto

theorem argB {j : J} (h : Holds Fresh Bi j) : ArgB j := by
  induction h
  case stepArgmatch_plain ih => exact fun hq ha => ⟨rfl, hq, ih ha⟩
  case stepArgmatch_ctx _ hl h₁ hl' h₂ h₃ ih =>
    intro hq ha
    simp only [expPs_app] at hq ⊢
    simp only [am_app, List.append_assoc] at ha ⊢
    obtain ⟨a, b, c⟩ := ih hq.1.2 (by have := ha.2; exact fun m hm => this m (by simp at hm; simp [hm]))
    refine ⟨a, ⟨⟨hq.1.1, b⟩, expPs_subst hl h₁ hq.2⟩, ha.1, c, fun m hm => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have h4 := ha.2 _ (.tail _ (List.getElem_mem (hl' ▸ hi)))
    rw [← show isExpArg _ = isExpArg _ from subB (S := {}) (h₂ i (hl' ▸ hi) hi), ← show isExpArg _ = isExpArg _ from subB (S := {}) (h₃ i (hl' ▸ hi) hi)]
    exact h4
  case stepArgmatch_TYP => intro hq _; have := hq _ (.head _); simp [isExpParam] at this
  case stepArgmatch_EXP | stepArgmatch_FUN | stepArgmatch_GRAM => exact fun _ _ => ⟨rfl, by simp [ExpPs], by simp [AM]⟩
  case stepArgmatch_EXP_exp ih =>
    intro hq _; obtain ⟨a, b⟩ := ih hq
    exact ⟨a, b, by simp [AM, isExpArg]⟩
  case stepArgmatchPlain_ctx1 h _ =>
    intro ha; have := ha _ (.head _)
    simpa [AM, ← stepArg_exp h] using this
  case stepArgmatchPlain_ctx2 h _ =>
    intro ha; have := ha _ (.head _)
    simpa [AM, ← stepArg_exp h] using this
  case stepExpmatch_plain => exact fun hq => ⟨rfl, hq⟩
  case stepExpmatch_ctx _ hl h₁ _ _ _ ih =>
    intro hq
    simp only [expPs_app] at hq ⊢
    obtain ⟨a, b⟩ := ih hq.1.2
    exact ⟨a, ⟨hq.1.1, b⟩, expPs_subst hl h₁ hq.2⟩
  case stepExpmatch_ITER_QUEST_some =>
    refine fun hq => ⟨rfl, expPs_app.mpr ⟨fun q h => ?_, hq⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; simp [isExpParam]
  case stepExpmatch_ITER_QUEST_none => exact fun hq => ⟨rfl, hq⟩
  case stepExpmatch_ITER_SUP =>
    refine fun hq => ⟨rfl, expPs_app.mpr ⟨fun q h => ?_, hq⟩⟩
    simp only [concat, List.mem_flatten, List.mem_map] at h
    obtain ⟨l, ⟨xs, -, rfl⟩, h⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; simp [isExpParam]
  all_goals first
    | trivial
    | (simp only [ArgB]; done)

theorem am_zip {as as' : List Arg} (h : as.all isExpArg = true) (h' : as'.all isExpArg = true) : AM (as.zip as') := by
  rw [List.all_eq_true] at h h'
  rintro ⟨a, b⟩ hm; exact ⟨h _ (List.of_mem_zip hm).1, h' _ (List.of_mem_zip hm).2⟩

theorem am_all {ams : List ArgMatch} (c : AM ams) : (ams.map (·.1)).all isExpArg = true ∧ (ams.map (·.2)).all isExpArg = true := by
  simp only [List.all_map, List.all_eq_true]; exact ⟨fun m hm => (c m hm).1, fun m hm => (c m hm).2⟩

theorem gtI_step (h : Holds Fresh Bi (.stepInst S i (some i'))) (h0 : gtI S i = true) : gtI S i' = true ∧ i.dt = i'.dt := by
  cases h with
  | stepInst_INST_ctx1 hn h =>
    simp only [gtI, Bool.and_eq_true] at h0 ⊢
    exact ⟨⟨⟨all_set' h0.1.1 (stepParam_exp h ▸ all_get h0.1.1 hn), h0.1.2⟩, h0.2⟩, rfl⟩
  | stepInst_INST_ctx2 hn h =>
    simp only [gtI, Bool.and_eq_true] at h0 ⊢
    exact ⟨⟨⟨h0.1.1, all_set' h0.1.2 (stepArg_exp h ▸ all_get h0.1.2 hn)⟩, h0.2⟩, rfl⟩

/-- **A step of a type keeps its values, read backwards.** -/
def StepB (S : Store) : J → Prop
  | .stepTyp S' t (some t') => S' = S → Bk S t t'
  | _ => True

theorem stepB (hG : GtS S) {j : J} (h : Holds Fresh Bi j) : StepB S j := by
  induction h
  case stepTyp_VAR_apply hx =>
    rintro rfl h
    simp only [gt, Bool.and_eq_true, hx, gtIs_iff] at h ⊢
    exact ⟨⟨h.1, hG _ _ _ hx h.2⟩, fun v hv => .var hx (by obtain ⟨i, hi, h⟩ := vx_match hv; exact h _ _ _ hi)⟩
  case stepTyp_MATCH_alias =>
    rintro rfl h
    simp only [gt, gtIs, gtD, Bool.and_eq_true] at h
    exact ⟨h.2.1.2, fun v hv => .mAl (.head _) hv⟩
  case stepTyp_MATCH_match h₁ h₂ _ =>
    rintro rfl h
    simp only [gt, gtIs, gtD, Bool.and_eq_true] at h ⊢
    obtain ⟨a, b, c⟩ := argB h₁ (by simpa [ExpPs] using h.2.1.1.1) (am_zip h.1 h.2.1.1.2)
    obtain ⟨d, e⟩ := subB h₂ a h.2.1.2
    obtain ⟨c1, c2⟩ := am_all c
    refine ⟨⟨c1, ⟨⟨by simpa [ExpPs] using b, c2⟩, d⟩, ⟨⟨by simp, c1⟩, h.1, h.2.2⟩, trivial⟩, fun v hv => ?_⟩
    obtain ⟨i, hi, hv⟩ := vd_of hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact of_vd (.head _) (e v hv)
    · unfold VD at hv
      cases hv with
      | mAl hi h =>
        simp [Inst.dt] at hi; obtain ⟨-, -, rfl⟩ := hi
        obtain ⟨i, hi, h⟩ := vx_match h; exact h _ _ _ (.tail _ hi)
      | mVar _ hi => simp [Inst.dt] at hi
      | mStr _ hi => simp [Inst.dt] at hi
  case stepTyp_MATCH_match_fail =>
    rintro rfl h
    simp only [gt, gtIs, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, h.2.2⟩, fun v hv => by obtain ⟨i, hi, h⟩ := vx_match hv; exact h _ _ _ (.tail _ hi)⟩
  case stepTyp_MATCH_guess hd hl h₂ h₃ _ _ _ _ _ _ _ _ =>
    rintro rfl h
    simp only [gt, gtIs, Bool.and_eq_true] at h ⊢
    have hq := h.2.1.1.1
    simp only [List.all_eq_true] at hq
    obtain ⟨d, e⟩ := subB h₃ (List.eq_nil_iff_forall_not_mem.mpr fun ⟨x, y⟩ h' => by have := hq _ (hd.1 x y h'); simp [isExpParam] at this) h.2.1.2
    refine ⟨⟨h.1, ⟨⟨by simp, all_of_all2 hl (fun i a b => subB (S := {}) (h₂ i a b)) h.2.1.1.2⟩, d⟩, trivial⟩, fun v hv => ?_⟩
    obtain ⟨i, hi, hv⟩ := vd_of hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact of_vd (.head _) (e v hv)
  case stepTyp_VAR_ctx hn h _ =>
    rintro rfl h'
    simp only [gt, Bool.and_eq_true] at h' ⊢
    refine ⟨⟨all_set' h'.1 (stepArg_exp h ▸ all_get h'.1 hn), h'.2⟩, fun v hv => ?_⟩
    cases hv with | var hx h => exact .var hx h
  case stepTyp_MATCH_ctx1 hn h _ =>
    rintro rfl h'
    simp only [gt, Bool.and_eq_true] at h' ⊢
    exact ⟨⟨all_set' h'.1 (stepArg_exp h ▸ all_get h'.1 hn), h'.2⟩, fun v hv => by obtain ⟨i, hi, h⟩ := vx_match hv; exact h _ _ _ hi⟩
  case stepTyp_MATCH_ctx2 hn h _ =>
    rintro rfl h'
    simp only [gt, gtIs_iff, Bool.and_eq_true] at h' ⊢
    have h0 := h'.2 _ (List.mem_of_getElem? hn)
    have key := gtI_step h h0
    refine ⟨⟨h'.1, fun b hb => ?_⟩, fun v hv => ?_⟩
    · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      exacts [h'.2 b hb, key.1]
    · obtain ⟨i, hi, h5⟩ := vd_of hv
      rcases List.mem_or_eq_of_mem_set hi with hi | he
      · exact of_vd hi h5
      · rw [he, ← key.2] at h5; exact of_vd (List.mem_of_getElem? hn) h5
  case stepTyp_TUP_ctx hn _ ih =>
    rintro rfl h
    simp only [gt, gtBs_iff] at h ⊢
    obtain ⟨a, b⟩ := ih rfl (h _ (List.mem_of_getElem? hn))
    refine ⟨fun c hc => ?_, fun v hv => ?_⟩
    · rcases List.mem_or_eq_of_mem_set hc with hc | rfl
      exacts [h c hc, a]
    · cases hv with
      | tup hl h' =>
        simp only [List.length_set] at hl
        refine .tup hl fun i h₁ h₂ => ?_
        have h3 := h' i h₁ (by simpa using h₂)
        rw [List.getElem_set] at h3
        split at h3
        · rename_i he; subst he
          obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hn
          rw [he]; exact b _ h3
        · exact h3
  case stepTyp_ITER_ctx ih =>
    rintro rfl h
    obtain ⟨a, b⟩ := ih rfl (by simpa [gt] using h)
    refine ⟨by simpa [gt] using a, fun v hv => ?_⟩
    cases hv with
    | list hi h' => exact .list hi fun v hv => b v (h' v hv)
    | opt h' => exact .opt fun v hv => b v (h' v hv)
  all_goals first
    | trivial
    | (simp only [StepB]; done)

theorem vx_reach (hG : GtS S) (h : Reach Fresh Bi S t t') : Bk S t t' := by
  induction h with
  | refl => exact fun h => ⟨h, fun _ h => h⟩
  | tail _ h ih =>
    intro hg
    obtain ⟨a, b⟩ := ih hg
    rcases h with h | ⟨s, hs, h⟩
    · obtain ⟨c, d⟩ := stepB hG h rfl a; exact ⟨c, fun v hv => b v (d v hv)⟩
    · obtain ⟨c, d⟩ := subB (S := S) h hs a; exact ⟨c, fun v hv => b v (d v hv)⟩

theorem red_reach (h : Holds Fresh Bi (.reduceTyp S t (some t'))) : Reach Fresh Bi S t t' := by
  generalize hj : J.reduceTyp S t (some t') = j at h
  induction h generalizing t with
  | reduceTyp_refl => cases hj; exact .refl
  | reduceTyp_step h _ _ ih => cases hj; exact .head (.inl h) (ih rfl)
  | _ => cases hj

theorem valOf_vx (h : ValOf S t v) : VX S t v := by
  induction h with
  | nat | int | rat | real => exact .num rfl
  | bool => exact .bool _
  | text => exact .text _
  | list _ ih | sup _ _ _ ih => exact .list rfl ih
  | plus hn _ ih => exact .list (by simpa [lsOk] using hn) ih
  | opt _ ih => exact .opt ih
  | tup hl _ ih => exact .tup hl ih
  | syn hx _ hi _ ih => exact .var hx (.mAl hi ih)
  | inj t hx _ hi hm _ ih => exact .var hx (.mVar t hi hm ih)
  | str t hx _ hi hl ha _ ih => exact .var hx (.mStr t hi hl (fun i a b => (ha i a b).1) ih)

/-- A well-typed value is a value of the declared shape. -/
theorem wt_vx (hG : GtS S) (h : WT Fresh Bi S t v) : gt S t = true → VX S t v := by
  induction h with
  | nat | int => exact fun _ => .num rfl
  | bool => exact fun _ => .bool _
  | text => exact fun _ => .text _
  | list _ _ ih => exact fun h => .list rfl fun v hv => ih v hv (by simpa [gt] using h)
  | none => exact fun _ => .opt (by simp)
  | some _ _ ih => exact fun h => .opt fun v hv => by cases hv; exact ih (by simpa [gt] using h)
  | tupNil => exact fun _ => .tup rfl (by simp)
  | tupCons _ hs _ ih₁ ih₂ =>
    intro h
    simp only [gt, gtBs, Bool.and_eq_true] at h
    obtain ⟨a, b⟩ := subB (S := S) hs rfl (by simpa [gt] using h.2)
    cases b _ (ih₂ a) with
    | tup hl h' =>
      refine .tup (by simp [hl]) fun i h₁ h₂ => ?_
      cases i with
      | zero => exact ih₁ h.1
      | succ i => exact h' i (by simpa using h₁) (by simpa using h₂)
  | inj _ hx hm _ _ _ ih =>
    intro h
    cases hx with
    | expandTyp_def hr =>
      obtain ⟨a, b⟩ := vx_reach hG (red_reach hr) h
      simp only [gt, gtIs, gtD, gtCs_iff, Bool.and_eq_true] at a
      exact b _ (.mVar _ (.head _) hm (ih (a.2.1.2 _ hm)))
  | str _ hx hl ha _ ih =>
    intro h
    cases hx with
    | expandTyp_def hr =>
      obtain ⟨a, b⟩ := vx_reach hG (red_reach hr) h
      simp only [gt, gtIs, gtD, gtFs_iff, Bool.and_eq_true] at a
      exact b _ (.mStr _ (.head _) hl (fun i h₁ h₂ => (ha i h₁ h₂).1) fun i h₁ h₂ => ih i h₁ h₂ (a.2.1.2 _ (List.getElem_mem _)).1)
  | conv _ hr _ ih =>
    intro h
    obtain ⟨a, b⟩ := vx_reach hG (red_reach hr) h
    exact b _ (ih a)

end

end RuleTr
