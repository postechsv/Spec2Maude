import Spec2MaudeLean.MtPat

/-!
# Matching steps (step H7 of `PLAN.md`)

`Mt η ems`: with the shapes `η` every value of `ems` has the shape of its pattern. A successful step
changes the pairs into pairs that match for the corresponding values (`Dc`, in both directions), and
a failing step means that nothing matches (`mt_fail`).
-/

namespace RuleTr

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} [Flag]

def Mt (η : Id → Exp) (ems : List ExpMatch) : Prop := ∀ p ∈ ems, ish η p.1 = ish η p.2

/-- A pattern variable occurs once, and in no earlier value or pattern. -/
def Sc : List ExpMatch → Prop
  | [] => True
  | p :: ems => (pvs p.2).Nodup ∧ (∀ x ∈ pvs p.2, x ∉ pvs p.1) ∧ (∀ q ∈ ems, ∀ x ∈ pvs q.2, x ∉ pvs p.1 ∧ x ∉ pvs p.2) ∧ Sc ems

def nm (qs : List Param) : List Id := qs.map Param.name

structure PM (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (N : Id → Prop) (ems : List ExpMatch) : Prop where
  l : ∀ p ∈ ems, core p.1 = true ∧ wn Fresh Bi S p.1
  r : ∀ p ∈ ems, pt p.2 = true ∧ wn Fresh Bi S p.2
  sc : Sc ems
  n : ∀ p ∈ ems, ∀ x, x ∈ pvs p.1 ∨ x ∈ pvs p.2 → N x

theorem sc_app : ∀ {a b : List ExpMatch}, Sc (a ++ b) ↔ Sc a ∧ Sc b ∧ ∀ q ∈ b, ∀ x ∈ pvs q.2, ∀ p ∈ a, x ∉ pvs p.1 ∧ x ∉ pvs p.2
  | [], b => by simp [Sc]
  | p :: a, b => by
    simp only [List.cons_append, Sc, sc_app (a := a), List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨⟨h1, h2, fun q hq => h3 q (.inl hq), h4⟩, h5, fun q hq x hx p' hp => ?_⟩
      rcases hp with rfl | hp
      exacts [h3 q (.inr hq) x hx, h6 q hq x hx p' hp]
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
      refine ⟨h1, h2, fun q hq x hx => ?_, h4, h5, fun q hq x hx p' hp => h6 q hq x hx p' (.inr hp)⟩
      rcases hq with hq | hq
      exacts [h3 q hq x hx, h6 q hq x hx p (.inl rfl)]

/-- Parts of one pair. -/
theorem sc_of {l r : List Id} (hd : ∀ x ∈ r, x ∉ l) : ∀ {ems : List ExpMatch}, (ems.flatMap fun p => pvs p.2).Nodup → (∀ p ∈ ems, ∀ x ∈ pvs p.1, x ∈ l) →
    (∀ p ∈ ems, ∀ x ∈ pvs p.2, x ∈ r) → Sc ems
  | [], _, _, _ => trivial
  | p :: ems, hn, h1, h2 => by
    simp only [List.flatMap_cons] at hn
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
    refine ⟨n1, fun x hx hx' => hd x (h2 p (.head _) x hx) (h1 p (.head _) x hx'), fun q hq x hx => ⟨fun hx' => hd x (h2 q (.tail _ hq) x hx) (h1 p (.head _) x hx'),
      fun hx' => n3 x hx' x (List.mem_flatMap.mpr ⟨q, hq, hx⟩) rfl⟩, sc_of hd n2 (fun p hp => h1 p (.tail _ hp)) fun p hp => h2 p (.tail _ hp)⟩

/-- A step of one pair without a substitution. -/
def PlainOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (ems ems' : List ExpMatch) : Prop :=
  ∀ N, PM Fresh Bi S N ems → PM Fresh Bi S N ems' ∧ ∀ η, Sh η → (Mt η ems' ↔ Mt η ems)

theorem pm_one {N : Id → Prop} {a p : Exp} (h : PM Fresh Bi S N [(a, p)]) : (core a = true ∧ wn Fresh Bi S a) ∧ (pt p = true ∧ wn Fresh Bi S p) ∧ (pvs p).Nodup ∧ (∀ x ∈ pvs p, x ∉ pvs a) ∧
    (∀ x ∈ pvs a, N x) ∧ ∀ x ∈ pvs p, N x :=
  ⟨h.l _ (.head _), h.r _ (.head _), h.sc.1, h.sc.2.1, fun x hx => h.n _ (.head _) x (.inl hx), fun x hx => h.n _ (.head _) x (.inr hx)⟩

theorem pm_mk {N : Id → Prop} {a p : Exp} (h1 : core a = true ∧ wn Fresh Bi S a) (h2 : pt p = true ∧ wn Fresh Bi S p) (h3 : (pvs p).Nodup) (h4 : ∀ x ∈ pvs p, x ∉ pvs a)
    (h5 : ∀ x ∈ pvs a, N x) (h6 : ∀ x ∈ pvs p, N x) : PM Fresh Bi S N [(a, p)] :=
  ⟨by simpa using h1, by simpa using h2, ⟨h3, h4, by simp, trivial⟩, by simpa using fun x (h : x ∈ pvs a ∨ x ∈ pvs p) => h.elim (h5 x) (h6 x)⟩

/-- The pairs of two lists. -/
theorem pm_zip {N : Id → Prop} {as ps : List Exp} (hl : as.length = ps.length) (h1 : ∀ a ∈ as, core a = true ∧ wn Fresh Bi S a) (h2 : ∀ p ∈ ps, pt p = true ∧ wn Fresh Bi S p)
    (h3 : (ps.flatMap pvs).Nodup) (h4 : ∀ x ∈ ps.flatMap pvs, x ∉ as.flatMap pvs) (h5 : ∀ x ∈ as.flatMap pvs, N x) (h6 : ∀ x ∈ ps.flatMap pvs, N x) :
    PM Fresh Bi S N (as.zip ps) := by
  have m1 : ∀ p ∈ as.zip ps, p.1 ∈ as := fun p hp => (List.of_mem_zip hp).1
  have m2 : ∀ p ∈ as.zip ps, p.2 ∈ ps := fun p hp => (List.of_mem_zip hp).2
  have e : (as.zip ps).flatMap (fun p => pvs p.2) = ps.flatMap pvs := by
    have : (as.zip ps).map (·.2) = ps := List.map_snd_zip (by omega)
    conv_rhs => rw [← this]
    simp [List.flatMap_def, List.map_map, Function.comp_def]
  refine ⟨fun p hp => h1 _ (m1 p hp), fun p hp => h2 _ (m2 p hp), sc_of h4 (by rw [e]; exact h3) (fun p hp x hx => List.mem_flatMap.mpr ⟨_, m1 p hp, hx⟩)
    fun p hp x hx => List.mem_flatMap.mpr ⟨_, m2 p hp, hx⟩, fun p hp x hx => ?_⟩
  rcases hx with hx | hx
  exacts [h5 x (List.mem_flatMap.mpr ⟨_, m1 p hp, hx⟩), h6 x (List.mem_flatMap.mpr ⟨_, m2 p hp, hx⟩)]

theorem mt_zip {η : Id → Exp} {as ps : List Exp} (hl : as.length = ps.length) : Mt η (as.zip ps) ↔ as.map (ish η) = ps.map (ish η) := by
  constructor
  · intro h
    refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
    simp only [List.length_map] at h₁ h₂
    simp only [List.getElem_map]
    exact h (as[i], ps[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hi
    have := congrArg (·[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < as.length by omega), List.getElem?_eq_getElem (show i < ps.length by omega), Option.map_some, Option.some.injEq] at this
    simpa using this

omit [Flag] in
theorem mt_one {η : Id → Exp} {a p : Exp} : Mt η [(a, p)] ↔ ish η a = ish η p := by simp [Mt]

/-- A step of a value keeps its shape. -/
theorem core_ish (hη : Sh η) (hc : core a = true) (hw : wn Fresh Bi S a) (h : Holds Fresh Bi (.stepExp S a (some a'))) :
    (core a' = true ∧ wn Fresh Bi S a') ∧ pvs a' = pvs a ∧ ish η a' = ish η a := by
  have hc' := core_step hc h
  obtain ⟨-, h2, h3, h4⟩ := (pt_step a (core_pt hc) hw).1 _ h
  refine ⟨⟨hc', h2⟩, h3, (h4 η).resolve_right fun h => ?_⟩
  rw [ish_core hη hc] at h; simp at h

theorem sm_iff {a b c : Exp} (h : Sm b c) (hd : isData a = true) : a = b ↔ a = c := by
  rw [eq_comm, h.data hd, eq_comm]

theorem okI_star_sup' {P : Exp → Bool} {l : List Exp} {w : Exp} (h : l.length = n) : (Exp.list l = if okI P (.sup y (.num (.nat n))) w then w else junk) ↔ Exp.list l = if okI P .star w then w else junk := by
  constructor
  · intro h'
    split at h'
    · rename_i h1; subst h'; simp only [okI, Bool.and_eq_true] at h1
      have h2 : okI P .star (.list l) = true := h1.2
      rw [if_pos h2]
    · cases h'
  · intro h'
    split at h'
    · rename_i h1; subst h'; simp only [okI] at h1
      have h2 : okI P (.sup y (.num (.nat n))) (.list l) = true := by simp [okI, h, h1]
      rw [if_pos h2]
    · cases h'

theorem catS_list {l : List Exp} {a b : Exp} : Exp.list l = catS a b ↔ ∃ x y, a = .list x ∧ b = .list y ∧ l = x ++ y := by
  unfold catS; split
  · simp
  · rename_i h
    constructor
    · intro h'; cases h'
    · rintro ⟨x, y, rfl, rfl, -⟩; exact (h x y rfl rfl).elim

/-- **A successful step of one pair without a substitution.** -/
theorem plain_some (h : Holds Fresh Bi (.stepExpmatchPlain S ems (some ems'))) : PlainOk Fresh Bi S ems ems' := by
  intro N hpm
  cases h with
  | stepExpmatchPlain_ctx1 h =>
    obtain ⟨⟨a1, a2⟩, b, c, d, e, f⟩ := pm_one hpm
    obtain ⟨g1, g2, -⟩ := core_ish (η := fun _ => .bool true) (fun _ => rfl) a1 a2 h
    exact ⟨pm_mk g1 b c (by rw [g2]; exact d) (by rw [g2]; exact e) f, fun η hη => by rw [mt_one, mt_one, (core_ish hη a1 a2 h).2.2]⟩
  | stepExpmatchPlain_ctx2 h =>
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    obtain ⟨g1, g2, g3, g4⟩ := (pt_step _ b1 b2).1 _ h
    exact ⟨pm_mk ⟨a1, a2⟩ ⟨g1, g2⟩ (g3 ▸ c) (g3 ▸ d) e (g3 ▸ f), fun η hη => by rw [mt_one, mt_one]; exact sm_iff (g4 η) (ish_core hη a1)⟩
  | stepExpmatchPlain_eq h₁ h₂ h =>
    refine ⟨⟨by simp, by simp, trivial, by simp⟩, fun η _ => ⟨fun _ => ?_, fun _ => by simp [Mt]⟩⟩
    rw [mt_one, (data_ish η (isVal_data h₁)).1, (data_ish η (isVal_data h₂)).1, sameVal_strip h]
  | stepExpmatchPlain_TUP hl =>
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    simp only [core, coreL_iff] at a1; simp only [wn, wnL_iff] at a2 b2; simp only [pt, ptL_iff] at b1
    simp only [pvs, pvsL_eq] at c d e f
    exact ⟨pm_zip hl (fun a h => ⟨a1 a h, a2 a h⟩) (fun a h => ⟨b1 a h, b2 a h⟩) c d e f, fun η _ => by rw [mt_zip hl, mt_one]; simp [ish, ishL_eq]⟩
  | stepExpmatchPlain_LIST_good hl =>
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    simp only [core, coreL_iff] at a1; simp only [wn, wnL_iff] at a2 b2; simp only [pt, ptL_iff] at b1
    simp only [pvs, pvsL_eq] at c d e f
    exact ⟨pm_zip hl (fun a h => ⟨a1 a h, a2 a h⟩) (fun a h => ⟨b1 a h, b2 a h⟩) c d e f, fun η _ => by rw [mt_zip hl, mt_one]; simp [ish, ishL_eq]⟩
  | stepExpmatchPlain_INJ_good h =>
    subst h
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    exact ⟨pm_mk ⟨a1, a2.2⟩ ⟨b1, b2.2⟩ c d e f, fun η _ => by simp [mt_one, ish]⟩
  | stepExpmatchPlain_OPT_good_none =>
    exact ⟨⟨by simp, by simp, trivial, by simp⟩, fun η _ => by simp [Mt, ish]⟩
  | stepExpmatchPlain_OPT_good_some =>
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    exact ⟨pm_mk ⟨a1, a2⟩ ⟨b1, b2⟩ c d e f, fun η _ => by simp [mt_one, ish]⟩
  | stepExpmatchPlain_STR hl hq hm =>
    rename_i efs _ _ efs'
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    simp only [core, coreF_iff] at a1; simp only [wn, wnF_iff] at a2 b2; simp only [pt, ptF_iff] at b1
    have fm : ∀ l : List ExpField, l.flatMap (fun f => pvs f.e) = (l.map (·.e)).flatMap pvs := fun l => by simp [List.flatMap_def, List.map_map, Function.comp_def]
    simp only [pvs, pvsF_eq, fm] at c d e f
    refine ⟨pm_zip (by simpa using hl) (fun a h => ?_) (fun a h => ?_) c d e f, fun η _ => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h; exact ⟨a1 g hg, (a2.2 g hg).2⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h; exact ⟨b1 g hg, (b2.2 g hg).2⟩
    · rw [mt_zip (by simpa using hl), mt_one]
      simp only [ish, ishF_eq, Exp.str.injEq, true_and, List.map_map]
      constructor
      · intro h
        refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
        have h1 := congrArg (·[i]?) h; have h2 := congrArg (·[i]?) hm
        simp only [List.length_map] at h₁ h₂
        simp [h₁, h₂] at h1 h2
        simp [ishFd, h1, h2]
      · intro h
        refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
        have h1 := congrArg (·[i]?) h
        simp only [List.length_map] at h₁ h₂
        simp [h₁, h₂, ishFd] at h1
        simp [h1.2]
  | stepExpmatchPlain_CAT_left_good hl =>
    rename_i es₁ es₁' es₂ e₂'
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    simp only [core, coreL_iff, List.mem_append] at a1; simp only [wn, wnL_iff, List.mem_append] at a2 b2; simp only [pt, ptL_iff, Bool.and_eq_true] at b1
    simp only [pvs, pvsL_eq, List.flatMap_append, List.mem_append] at c d e f
    obtain ⟨c1, c2, c3⟩ := List.nodup_append.mp c
    refine ⟨⟨?_, ?_, ⟨by simpa [pvs, pvsL_eq] using c1, ?_, ?_, c2, ?_, by simp, trivial⟩, ?_⟩, fun η _ => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, core, coreL_iff, wn, wnL_iff]
      exact ⟨⟨fun a h => a1 a (.inl h), fun a h => a2 a (.inl h)⟩, fun a h => a1 a (.inr h), fun a h => a2 a (.inr h)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, pt, ptL_iff, wn, wnL_iff]
      exact ⟨⟨b1.1, b2.1⟩, b1.2, b2.2⟩
    · simp only [pvs, pvsL_eq]; exact fun x hx hx' => d x (.inl hx) (.inl hx')
    · simp only [List.mem_singleton, forall_eq, pvs, pvsL_eq]
      exact fun x hx => ⟨fun hx' => d x (.inr hx) (.inl hx'), fun hx' => c3 x hx' x hx rfl⟩
    · simp only [pvs, pvsL_eq]; exact fun x hx hx' => d x (.inr hx) (.inr hx')
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, pvs, pvsL_eq]
      exact ⟨fun x h => h.elim (fun h => e x (.inl h)) (fun h => f x (.inl h)), fun x h => h.elim (fun h => e x (.inr h)) (fun h => f x (.inr h))⟩
    · simp only [Mt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ish, ishL_eq, List.map_append, catS_list]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, _, rfl, h2.symm, by simp at h1; rw [h1]⟩
      · rintro ⟨x, y, h1, h2, h3⟩
        cases h1
        obtain ⟨h4, h5⟩ := List.append_inj h3 (by simp [hl])
        exact ⟨by rw [h4], by rw [h2, h5]⟩
  | stepExpmatchPlain_CAT_right_good hl =>
    rename_i es₂ es₂' e₁' es₁
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    cases e₁' with
    | list ps =>
      simp only [core, coreL_iff, List.mem_append] at a1; simp only [wn, wnL_iff, List.mem_append] at a2 b2; simp only [pt, ptL_iff, Bool.and_eq_true] at b1
      simp only [pvs, pvsL_eq, List.flatMap_append, List.mem_append] at c d e f
      obtain ⟨c1, c2, c3⟩ := List.nodup_append.mp c
      refine ⟨⟨?_, ?_, ⟨by simpa [pvs, pvsL_eq] using c1, ?_, ?_, by simpa [pvs, pvsL_eq] using c2, ?_, by simp, trivial⟩, ?_⟩, fun η _ => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, core, coreL_iff, wn, wnL_iff]
        exact ⟨⟨fun a h => a1 a (.inl h), fun a h => a2 a (.inl h)⟩, fun a h => a1 a (.inr h), fun a h => a2 a (.inr h)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, pt, ptL_iff, wn, wnL_iff]
        exact ⟨⟨b1.1, b2.1⟩, b1.2, b2.2⟩
      · simp only [pvs, pvsL_eq]; exact fun x hx hx' => d x (.inl hx) (.inl hx')
      · simp only [List.mem_singleton, forall_eq, pvs, pvsL_eq]
        exact fun x hx => ⟨fun hx' => d x (.inr hx) (.inl hx'), fun hx' => c3 x hx' x hx rfl⟩
      · simp only [pvs, pvsL_eq]; exact fun x hx hx' => d x (.inr hx) (.inr hx')
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, pvs, pvsL_eq]
        exact ⟨fun x h => h.elim (fun h => e x (.inl h)) (fun h => f x (.inl h)), fun x h => h.elim (fun h => e x (.inr h)) (fun h => f x (.inr h))⟩
      · simp only [Mt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ish, ishL_eq, List.map_append, catS_list]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨_, _, rfl, rfl, by simp at h1 h2; rw [h1, h2]⟩
        · rintro ⟨x, y, h1, h2, h3⟩
          cases h1; cases h2
          obtain ⟨h4, h5⟩ := List.append_inj' h3 (by simp [hl])
          exact ⟨by rw [h4], by rw [h5]⟩
    | _ => simp [pt] at b1
  | stepExpmatchPlain_ITER_STAR hn hy hyp =>
    obtain ⟨a, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
    rename_i eps
    match eps, b1, b2, c, d, f, hyp with
    | [.mk z t q], b1, b2, c, d, f, hyp =>
      simp only [pt, ptE, Bool.and_eq_true] at b1
      refine ⟨pm_mk a ⟨by simp only [pt, ptE, itP, neI, b1.2.1.1, b1.2.2]; simpa [ExpPull.x] using hyp, b2⟩ c d e f, fun η _ => ?_⟩
      rw [mt_one, mt_one]
      simp only [ish, ishL_eq, ishE, itS]
      exact okI_star_sup' (by simpa using hn)
    | [], b1, _, _, _, _, _ => simp [pt, ptE] at b1
    | _ :: _ :: _, b1, _, _, _, _, _ => simp [pt, ptE] at b1
  | _ => have := (hpm.r _ (.head _)).1; simp [pt, itP] at this

/-- **A failing step of one pair: nothing matches.** -/
theorem plain_none (h : Holds Fresh Bi (.stepExpmatchPlain S ems none)) (hpm : PM Fresh Bi S N ems) (k : Flag.on) (hη : Sh η) : ¬ Mt η ems := by
  intro hm
  cases h with
  | stepExpmatchPlain_ctx_fail1 h =>
    obtain ⟨⟨a1, a2⟩, -⟩ := pm_one hpm
    have := (pt_step _ (core_pt a1) a2).2 h k η
    rw [ish_core hη a1] at this; cases this
  | stepExpmatchPlain_ctx_fail2 h =>
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -⟩ := pm_one hpm
    have := (pt_step _ b1 b2).2 h k η
    rw [mt_one] at hm
    rw [← hm, ish_core hη a1] at this; cases this
  | stepExpmatchPlain_neq h₁ h₂ h =>
    rw [mt_one, (data_ish η (isVal_data h₁)).1, (data_ish η (isVal_data h₂)).1] at hm
    exact h (strip_sameVal h₁ h₂ hm)
  | stepExpmatchPlain_INJ_bad h => rw [mt_one] at hm; simp only [ish, Exp.inj.injEq] at hm; exact h hm.2.1
  | stepExpmatchPlain_OPT_bad h =>
    rename_i eo eo'
    rw [mt_one] at hm
    cases eo <;> cases eo' <;> simp [ish] at h hm
  | stepExpmatchPlain_LIST_bad hl =>
    rw [mt_one] at hm; simp only [ish, ishL_eq, Exp.list.injEq] at hm
    exact hl (by simpa using congrArg List.length hm)
  | stepExpmatchPlain_CAT_left_bad hl =>
    rw [mt_one] at hm; simp only [ish, ishL_eq, catS_list] at hm
    obtain ⟨x, y, h1, -, h3⟩ := hm; cases h1
    have := congrArg List.length h3; simp at this; omega
  | stepExpmatchPlain_CAT_right_bad hl =>
    rw [mt_one] at hm; simp only [ish, ishL_eq, catS_list] at hm
    obtain ⟨x, y, -, h1, h3⟩ := hm; cases h1
    have := congrArg List.length h3; simp at this; omega
  | _ => have := (hpm.r _ (.head _)).1; simp [pt, itP] at this

/-! ## Steps with a substitution -/

/-- `Ex`, for the variables in `N`. -/
def ExN (N : Id → Prop) (s : Subst) (η' η : Id → Exp) : Prop :=
  (∀ x a, (x, a) ∈ s.exp → η x = ish η' a) ∧ ∀ x, N x → (∀ a, (x, a) ∉ s.exp) → η x = η' x

/-- The result of a matching step with the substitution `s`. -/
structure Dc (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (N : Id → Prop) (qs : List Param) (ems : List ExpMatch) (s : Subst)
    (qs' : List Param) (ems' : List ExpMatch) : Prop where
  ps : ∀ q ∈ qs', isExpParam q = true
  ty : s.typ = []
  fn : s.fun_ = []
  va : ∀ x a, (x, a) ∈ s.exp → (core a = true ∧ wn Fresh Bi S a) ∧ (∃ p ∈ ems, x ∈ pvs p.2) ∧ ∀ y ∈ pvs a, ∃ p ∈ ems, y ∈ pvs p.1
  va' : ∀ x a, (x, a) ∈ s.exp → ∀ y ∈ pvs a, ∀ b, (y, b) ∉ s.exp
  nd : (s.exp.map Prod.fst).Nodup
  nx : ∀ x ∈ nm qs, x ∈ nm qs' ∨ ∃ a, (x, a) ∈ s.exp
  pm : PM Fresh Bi S (fun x => (N x ∧ ∀ a, (x, a) ∉ s.exp) ∨ x ∈ nm qs') ems'
  lv : ∀ p ∈ ems', ∀ y ∈ pvs p.1, (∃ p ∈ ems, y ∈ pvs p.1) ∨ (y ∈ nm qs' ∧ y ∉ nm qs)
  rv : ∀ p ∈ ems', ∀ y ∈ pvs p.2, (∃ p ∈ ems, y ∈ pvs p.2) ∨ (y ∈ nm qs' ∧ y ∉ nm qs)
  fw : ∀ η' η, Sh η' → ExN N s η' η → Mt η' ems' → Mt η ems
  bw : ∀ η, Sh η → Mt η ems → ∃ η', Sh η' ∧ ExN N s η' η ∧ Mt η' ems' ∧ ∀ x, (x ∈ nm qs' → x ∈ nm qs) → η' x = η x

theorem exN_nil {N : Id → Prop} {η : Id → Exp} : ExN N {} η η := ⟨by simp, fun _ _ _ => rfl⟩

theorem exN_ish {N : Id → Prop} {s : Subst} {η' η : Id → Exp} (h : ExN N s η' η) {p : Exp} (hp : pt p = true) (hN : ∀ x ∈ pvs p, N x) :
    ∃ η₂, Ex s η' η₂ ∧ ish η₂ p = ish η p := by
  classical
  refine ⟨fun x => if (∃ a, (x, a) ∈ s.exp) then η x else η' x, ⟨fun x a hx => ?_, fun x hx => ?_⟩, ish_congr hp fun x hx => ?_⟩
  · simp only [show ∃ a, (x, a) ∈ s.exp from ⟨a, hx⟩, if_true]; exact h.1 x a hx
  · have : ¬ ∃ a, (x, a) ∈ s.exp := by simpa using hx
    simp only [this, if_false]
  · by_cases hx' : ∃ a, (x, a) ∈ s.exp
    · simp [hx']
    · simp only [hx', if_false]; exact (h.2 x (hN x hx) (by simpa using hx')).symm

theorem zip_vars {as ps : List Exp} : (∀ p ∈ as.zip ps, ∀ y ∈ pvs p.1, y ∈ as.flatMap pvs) ∧ ∀ p ∈ as.zip ps, ∀ y ∈ pvs p.2, y ∈ ps.flatMap pvs :=
  ⟨fun p hp y hy => List.mem_flatMap.mpr ⟨_, (List.of_mem_zip hp).1, hy⟩, fun p hp y hy => List.mem_flatMap.mpr ⟨_, (List.of_mem_zip hp).2, hy⟩⟩

theorem flatMap_e (l : List ExpField) : (l.map (·.e)).flatMap pvs = l.flatMap fun f => pvs f.e := by simp [List.flatMap_def, List.map_map, Function.comp_def]

/-- Values and patterns keep their own variables. -/
theorem plain_vars {N : Id → Prop} (h : Holds Fresh Bi (.stepExpmatchPlain S ems (some ems'))) (hpm : PM Fresh Bi S N ems) :
    (∀ p ∈ ems', ∀ y ∈ pvs p.1, ∃ p ∈ ems, y ∈ pvs p.1) ∧ ∀ p ∈ ems', ∀ y ∈ pvs p.2, ∃ p ∈ ems, y ∈ pvs p.2 := by
  cases h with
  | stepExpmatchPlain_ctx1 h =>
    obtain ⟨⟨a1, a2⟩, -⟩ := pm_one hpm
    simp [(core_ish (η := fun _ => .bool true) (fun _ => rfl) a1 a2 h).2.1]
  | stepExpmatchPlain_ctx2 h =>
    obtain ⟨-, ⟨b1, b2⟩, -⟩ := pm_one hpm
    simp [((pt_step _ b1 b2).1 _ h).2.2.1]
  | stepExpmatchPlain_eq => simp
  | stepExpmatchPlain_TUP hl => simp only [List.mem_singleton, exists_eq_left, pvs, pvsL_eq]; exact zip_vars
  | stepExpmatchPlain_LIST_good hl => simp only [List.mem_singleton, exists_eq_left, pvs, pvsL_eq]; exact zip_vars
  | stepExpmatchPlain_INJ_good h => simp [pvs]
  | stepExpmatchPlain_OPT_good_none => simp
  | stepExpmatchPlain_OPT_good_some => simp [pvs]
  | stepExpmatchPlain_STR hl hq hm => simp only [List.mem_singleton, exists_eq_left, pvs, pvsF_eq, ← flatMap_e]; exact zip_vars
  | stepExpmatchPlain_CAT_left_good hl =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left, pvs, pvsL_eq, List.flatMap_append, List.mem_append]
    exact ⟨⟨fun _ h => .inl h, fun _ h => .inr h⟩, fun _ h => .inl h, fun _ h => .inr h⟩
  | stepExpmatchPlain_CAT_right_good hl =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left, pvs, pvsL_eq, List.flatMap_append, List.mem_append]
    exact ⟨⟨fun _ h => .inl h, fun _ h => .inr h⟩, fun _ h => .inl h, fun _ h => .inr h⟩
  | stepExpmatchPlain_ITER_STAR hn hy hyp => simp [pvs]
  | _ => have := (hpm.r _ (.head _)).1; simp [pt, itP] at this

theorem plain_dc {N : Id → Prop} {qs : List Param} (hq : ∀ q ∈ qs, isExpParam q = true) (hpm : PM Fresh Bi S N ems) (h : Holds Fresh Bi (.stepExpmatchPlain S ems (some ems'))) : Dc Fresh Bi S N qs ems {} qs ems' := by
  have hv := plain_vars h hpm
  obtain ⟨h1, h2⟩ := plain_some h N hpm
  refine ⟨hq, rfl, rfl, by simp, by simp, by simp, fun x h => .inl h, ⟨h1.l, h1.r, h1.sc, fun p hp x hx => .inl ⟨h1.n p hp x hx, by simp⟩⟩, fun p hp y hy => .inl (hv.1 p hp y hy), fun p hp y hy => .inl (hv.2 p hp y hy),
    fun η' η hη he hm => ?_, fun η hη hm => ⟨η, hη, exN_nil, (h2 η hη).mpr hm, fun _ _ => rfl⟩⟩
  intro p hp
  have h3 := (h2 η' hη).mp hm p hp
  rw [ish_congr (core_pt (hpm.l p hp).1) fun x hx => he.2 x (hpm.n p hp x (.inl hx)) (by simp), ish_congr (hpm.r p hp).1 fun x hx => he.2 x (hpm.n p hp x (.inr hx)) (by simp)]
  exact h3

/-! ## List patterns -/

theorem ones {xss : List (List Id)} (h : ∀ xs ∈ xss, xs.length = 1) : ∃ xs : List Id, xss = xs.map fun x => [x] := by
  induction xss with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨xs, rfl⟩ := ih fun x hx => h x (.tail _ hx)
    match a, h a (.head _) with
    | [x], _ => exact ⟨x :: xs, rfl⟩

theorem okS_true {b c : Exp} (h : c = if okS b w then w else junk) (hd : isData c = true) : okS b w = true ∧ c = w := by
  split at h
  · exact ⟨‹_›, h⟩
  · subst h; cases hd

/-- The variables `xs` get the shapes `cs`. -/
def upd (η : Id → Exp) (xs : List Id) (cs : List Exp) : Id → Exp := fun x => ((xs.zip cs).lookup x).getD (η x)

theorem lookup_zip {xs : List Id} {cs : List Exp} (hn : xs.Nodup) (hl : xs.length = cs.length) (i : ℕ) (h₁ : i < xs.length) (h₂ : i < cs.length) :
    (xs.zip cs).lookup xs[i] = some cs[i] := by
  induction xs generalizing cs i with
  | nil => simp at h₁
  | cons x xs ih =>
    cases cs with
    | nil => simp at h₂
    | cons c cs =>
      simp only [List.nodup_cons] at hn
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem_cons_succ, List.zip_cons_cons]
        have hne : xs[i]'(by simpa using h₁) ≠ x := fun h => hn.1 (h ▸ List.getElem_mem _)
        have hb : (xs[i]'(by simpa using h₁) == x) = false := by simpa using hne
        rw [List.lookup_cons, hb]; exact ih hn.2 (by simpa using hl) i (by simpa using h₁) (by simpa using h₂)

theorem lookup_none {xs : List Id} {cs : List Exp} (h : x ∉ xs) : (xs.zip cs).lookup x = none := by
  rw [List.lookup_eq_none_iff]
  rintro ⟨a, b⟩ hp
  have := (List.of_mem_zip hp).1
  simp only [bne_iff_ne, ne_eq, beq_iff_eq]
  rintro rfl; exact h this

theorem upd_in {η : Id → Exp} {xs : List Id} {cs : List Exp} (hn : xs.Nodup) (hl : xs.length = cs.length) (i : ℕ) (h₁ : i < xs.length) (h₂ : i < cs.length) :
    upd η xs cs xs[i] = cs[i] := by simp [upd, lookup_zip hn hl i h₁ h₂]
theorem upd_out {η : Id → Exp} {xs : List Id} {cs : List Exp} (h : x ∉ xs) : upd η xs cs x = η x := by simp [upd, lookup_none h]
theorem upd_sh {η : Id → Exp} (hη : Sh η) {xs : List Id} {cs : List Exp} (hc : ∀ c ∈ cs, isData c = true) : Sh (upd η xs cs) := by
  intro x
  unfold upd
  cases h : (xs.zip cs).lookup x with
  | none => exact hη x
  | some c =>
    have : ∀ l : List (Id × Exp), l.lookup x = some c → (x, c) ∈ l := by
      intro l; induction l with
      | nil => simp
      | cons p l ih =>
        obtain ⟨y, d⟩ := p
        rw [List.lookup_cons]
        by_cases hy : (x == y) = true
        · simp only [hy, if_true, Option.some.injEq]; rintro rfl; simp at hy; subst hy; exact .head _
        · simp only [hy]; exact fun h => .tail _ (ih h)
    exact hc c (List.of_mem_zip (this _ h)).2

/-- **The pairs of a list and `x*`**: each element with its own variable, and the list of the variables with the iterated pattern. -/
theorem iter_dc {N : Id → Prop} {qs : List Param} {b : Exp} {z : Id} {t : Typ} {q : Exp} {it : Iter} {a : Exp} {es es' : List Exp} {xs : List Id} {W : List Exp → Exp}
    (hq : ∀ q ∈ qs, isExpParam q = true) (hN : ∀ x ∈ xs, ¬ N x) (hqd : ∀ x ∈ xs, x ∉ nm qs) (hnd : xs.Nodup)
    (hpm : PM Fresh Bi S N [(a, .iter b it [.mk z t q])]) (hl : es.length = es'.length) (hl' : xs.length = es.length)
    (hc : ∀ e ∈ es, core e = true ∧ wn Fresh Bi S e) (hv : ∀ x, (∃ e ∈ es, x ∈ pvs e) ↔ x ∈ pvs a)
    (hi : ∀ i (h₁ : i < es'.length) (h₂ : i < xs.length), pt es'[i] = true ∧ wn Fresh Bi S es'[i] ∧ pvs es'[i] = [xs[i]] ∧
      ∀ η, ish η es'[i] = if okS b (η xs[i]) then η xs[i] else junk)
    (hWc : core (W (xs.map .var)) = true ∧ wn Fresh Bi S (W (xs.map .var))) (hWv : pvs (W (xs.map .var)) = xs)
    {mid : List ExpMatch} {MidP : Prop} (hmid : ∀ p ∈ mid, (core p.1 = true ∧ wn Fresh Bi S p.1) ∧ (pt p.2 = true ∧ wn Fresh Bi S p.2) ∧ pvs p.1 = [] ∧ pvs p.2 = [])
    (hmid' : ∀ η, Mt η mid ↔ MidP)
    (hW : ∀ (η : Id → Exp) (cs : List Exp), (∀ c ∈ cs, isData c = true) → (∀ i (h : i < es.length) (h' : i < cs.length), ish η es[i] = cs[i]) → cs.length = es.length →
      ∀ w, (ish η a = itS b it w ↔ (MidP ∧ ∀ c ∈ cs, okS b c = true) ∧ (∀ η', (∀ i (h : i < xs.length) (h' : i < cs.length), η' xs[i] = cs[i]) → ish η' (W (xs.map .var)) = w)))
    (hps : ∀ q ∈ qs', isExpParam q = true) (hnm : nm qs' = xs ++ nm qs) :
    Dc Fresh Bi S N qs [(a, .iter b it [.mk z t q])] {} qs' (es.zip es' ++ mid ++ [(W (xs.map .var), q)]) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c, d, e, f⟩ := pm_one hpm
  simp only [pvs, pvsE, List.append_nil] at c d f
  simp only [pt, ptE, Bool.and_eq_true] at b1
  have hz : ∀ p ∈ es.zip es', ∃ i, ∃ (h₁ : i < es.length) (h₂ : i < es'.length), p = (es[i], es'[i]) := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; simp at hi; exact ⟨i, by omega, by omega, by simp⟩
  have hle : ∀ p ∈ es.zip es', ∀ x ∈ pvs p.1, x ∈ pvs a := fun p hp x hx => (hv x).mp ⟨_, (List.of_mem_zip hp).1, hx⟩
  have hre : ∀ p ∈ es.zip es', ∀ x ∈ pvs p.2, x ∈ xs := fun p hp x hx => by
    obtain ⟨i, h₁, h₂, rfl⟩ := hz p hp
    rw [(hi i h₂ (by omega)).2.2.1] at hx; simp at hx; subst hx; exact List.getElem_mem _
  have hfm : (es.zip es').flatMap (fun p => pvs p.2) = xs := by
    have : (es.zip es').map (·.2) = es' := List.map_snd_zip (by omega)
    have h2 : (es.zip es').flatMap (fun p => pvs p.2) = es'.flatMap pvs := by
      conv_rhs => rw [← this]
      simp [List.flatMap_def, List.map_map, Function.comp_def]
    rw [h2, List.flatMap_def, show es'.map pvs = xs.map (fun x => [x]) from List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
      simp only [List.length_map] at h₁ h₂; simpa using (hi i h₁ h₂).2.2.1]
    clear * -; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  have hle' : ∀ p ∈ es.zip es' ++ mid, ∀ x ∈ pvs p.1, x ∈ pvs a := fun p hp x hx => by
    rcases List.mem_append.mp hp with hp | hp
    · exact hle p hp x hx
    · rw [(hmid p hp).2.2.1] at hx; cases hx
  have hre' : ∀ p ∈ es.zip es' ++ mid, ∀ x ∈ pvs p.2, x ∈ xs := fun p hp x hx => by
    rcases List.mem_append.mp hp with hp | hp
    · exact hre p hp x hx
    · rw [(hmid p hp).2.2.2] at hx; cases hx
  have hfm' : (es.zip es' ++ mid).flatMap (fun p => pvs p.2) = xs := by
    rw [List.flatMap_append, hfm, List.flatMap_eq_nil_iff.mpr fun p hp => (hmid p hp).2.2.2, List.append_nil]
  have hsc : Sc (es.zip es' ++ mid ++ [(W (xs.map .var), q)]) := by
    refine sc_app.mpr ⟨sc_of (l := pvs a) (r := xs) (fun x hx hx' => hN x hx (e x hx')) (by rw [hfm']; exact hnd) hle' hre', ⟨c, ?_, by simp, trivial⟩, ?_⟩
    · intro x hx hx'; rw [hWv] at hx'; exact hN x hx' (f x hx)
    · simp only [List.mem_singleton, forall_eq]
      exact fun x hx p hp => ⟨fun hx' => d x hx (hle' p hp x hx'), fun hx' => hN x (hre' p hp x hx') (f x hx)⟩
  refine ⟨hps, rfl, rfl, by simp, by simp, by simp, fun x h => .inl (by rw [hnm]; exact List.mem_append_right _ h), ⟨?_, ?_, hsc, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      exacts [hc _ (List.of_mem_zip hp).1, (hmid p hp).1]
    · rw [List.mem_singleton.mp hp]; exact hWc
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, h₁, h₂, rfl⟩ := hz p hp; exact ⟨(hi i h₂ (by omega)).1, (hi i h₂ (by omega)).2.1⟩
      · exact (hmid p hp).2.1
    · rw [List.mem_singleton.mp hp]; exact ⟨b1.2.2, b2.2.1.2⟩
  · intro p hp x hx
    have hx' : x ∈ pvs a ∨ x ∈ xs ∨ x ∈ pvs q := by
      rcases List.mem_append.mp hp with hp | hp
      · exact hx.elim (fun h => .inl (hle' p hp x h)) fun h => .inr (.inl (hre' p hp x h))
      · rw [List.mem_singleton.mp hp] at hx; simp only [hWv] at hx; exact .inr hx
    rcases hx' with h | h | h
    exacts [.inl ⟨e x h, by simp⟩, .inr (by rw [hnm]; exact List.mem_append_left _ h), .inl ⟨f x h, by simp⟩]
  · intro p hp y hy
    rcases List.mem_append.mp hp with hp | hp
    · exact .inl ⟨_, .head _, hle' p hp y hy⟩
    · rw [List.mem_singleton.mp hp] at hy; simp only [hWv] at hy; exact .inr ⟨by rw [hnm]; exact List.mem_append_left _ hy, hqd y hy⟩
  · intro p hp y hy
    rcases List.mem_append.mp hp with hp | hp
    · have := hre' p hp y hy; exact .inr ⟨by rw [hnm]; exact List.mem_append_left _ this, hqd y this⟩
    · rw [List.mem_singleton.mp hp] at hy; exact .inl ⟨_, .head _, by simpa [pvs, pvsE] using hy⟩
  · -- back
    intro η' η hη he hm
    have hn1 : ish η a = ish η' a := ish_congr (core_pt a1) fun x hx => he.2 x (e x hx) (by simp)
    have hn2 : ish η q = ish η' q := ish_congr b1.2.2 fun x hx => he.2 x (f x hx) (by simp)
    rw [mt_one]
    show ish η a = itS b it (ish η q)
    rw [hn1, hn2]
    have hd : ∀ e ∈ es, isData (ish η' e) = true := fun e he => ish_core hη (hc e he).1
    have key : ∀ i (h : i < es.length) (h' : i < xs.length), okS b (η' xs[i]) = true ∧ ish η' es[i] = η' xs[i] := fun i h h' => by
      have h1 : ish η' es[i] = ish η' (es'[i]'(by omega)) := hm (es[i], es'[i]'(by omega)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)))
      rw [(hi i (by omega) h').2.2.2] at h1
      exact okS_true h1 (hd _ (List.getElem_mem _))
    refine (hW η' (xs.map η') (by simpa using fun x _ => hη x) (fun i h h' => by rw [List.getElem_map]; exact (key i h (by simpa using h')).2) (by simpa using hl') _).mpr ⟨⟨(hmid' η').mp fun p hp => hm p (List.mem_append_left _ (List.mem_append_right _ hp)), ?_⟩, fun η₂ h2 => ?_⟩
    · intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (key i (by omega) hi).1
    · have h3 : ish η₂ (W (xs.map .var)) = ish η' (W (xs.map .var)) := ish_congr (core_pt hWc.1) fun x hx => by
        rw [hWv] at hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have h4 := h2 i hi (by simpa using hi)
        rwa [List.getElem_map] at h4
      rw [h3]; exact hm (W (xs.map .var), q) (List.mem_append_right _ (.head _))
  · -- forth
    intro η hη hm
    rw [mt_one] at hm
    have hd : ∀ c ∈ es.map (ish η), isData c = true := by simpa using fun e he => ish_core hη (hc e he).1
    obtain ⟨⟨h0, h1⟩, h2⟩ := (hW η (es.map (ish η)) hd (fun i h h' => by simp) (by simp) _).mp hm
    have hin := fun i (h₁ : i < xs.length) => upd_in (η := η) hnd (cs := es.map (ish η)) (by simpa using hl') i h₁ (by simpa [← hl'] using h₁)
    have hout : ∀ x, N x → upd η xs (es.map (ish η)) x = η x := fun x hx => upd_out fun h => hN x h hx
    refine ⟨upd η xs (es.map (ish η)), upd_sh hη hd, ⟨by simp, fun x hx _ => (hout x hx).symm⟩, fun p hp => ?_, fun x hx => upd_out fun h => hqd x h (hx (by rw [hnm]; exact List.mem_append_left _ h))⟩
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, h₁, h₂, rfl⟩ := hz p hp
        show ish _ es[i] = ish _ es'[i]
        rw [(hi i h₂ (by omega)).2.2.2, hin i (by omega), List.getElem_map, if_pos (h1 _ (List.mem_map_of_mem (List.getElem_mem _)))]
        exact ish_congr (core_pt (hc _ (List.getElem_mem _)).1) fun x hx => hout x (e x ((hv x).mp ⟨_, List.getElem_mem _, hx⟩))
      · exact (hmid' _).mpr h0 p hp
    · rw [List.mem_singleton.mp hp]
      show ish _ (W (xs.map .var)) = ish _ q
      rw [h2 _ fun i h h' => hin i h]
      exact (ish_congr b1.2.2 fun x hx => hout x (f x hx)).symm

/-! ## A step inside a list of pairs -/

omit [Flag] in
theorem core_subst {s : Subst} (h : SubstR Fresh (.exp s e e')) (hs : SubD s) (hc : core e = true) : core e' = true :=
  ((den_substS (Bi := fun _ _ _ => False) (S := {}) (L := []) (L' := []) (ρ' := fun _ _ => False) h) hs).1 hc

theorem sc_map {l : List Id} : ∀ {ems ems' : List ExpMatch}, ems.length = ems'.length →
    (∀ i (h₁ : i < ems.length) (h₂ : i < ems'.length), pvs ems'[i].2 = pvs ems[i].2 ∧ ∀ x ∈ pvs ems'[i].1, x ∈ pvs ems[i].1 ∨ x ∈ l) →
    (∀ p ∈ ems, ∀ x ∈ pvs p.2, x ∉ l) → Sc ems → Sc ems'
  | [], [], _, _, _, _ => trivial
  | p :: ems, p' :: ems', hl, h, hd, ⟨h1, h2, h3, h4⟩ => by
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine ⟨by rw [h0.1]; exact h1, fun x hx hx' => ?_, fun q hq x hx => ?_, sc_map (by simpa using hl) (fun i a b => h (i + 1) (by simp; omega) (by simp; omega)) (fun p hp => hd p (.tail _ hp)) h4⟩
    · rw [h0.1] at hx
      rcases h0.2 x hx' with h | h; exacts [h2 x hx h, hd p (.head _) x hx h]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hi' : i < ems.length := by simp at hl; omega
      have h5 := h (i + 1) (by simp; omega) (by simp; omega)
      simp only [List.getElem_cons_succ] at h5
      rw [h5.1] at hx
      obtain ⟨h6, h7⟩ := h3 _ (List.getElem_mem hi') x hx
      refine ⟨fun hx' => ?_, by rw [h0.1]; exact h7⟩
      rcases h0.2 x hx' with h | h; exacts [h6 h, hd _ (.tail _ (List.getElem_mem hi')) x hx h]

theorem nm_app {a b : List Param} : nm (a ++ b) = nm a ++ nm b := by simp [nm]

theorem params_nm {s : Subst} {qs qs' : List Param} (hq : ∀ q ∈ qs, isExpParam q = true) (hl : qs.length = qs'.length) (h : All2 (fun a b => SubstR Fresh (.param s a b)) qs qs') :
    (∀ q ∈ qs', isExpParam q = true) ∧ nm qs' = nm qs := by
  have key : ∀ i (h₁ : i < qs.length) (h₂ : i < qs'.length), isExpParam qs'[i] = true ∧ qs'[i].name = qs[i].name := by
    intro i h₁ h₂
    have h3 := hq _ (List.getElem_mem h₁); have h4 := h i h₁ h₂
    generalize qs[i] = a at *; generalize qs'[i] = b at *
    cases h4 <;> simp_all [isExpParam, Param.name]
  refine ⟨fun q hq' => ?_, List.ext_getElem (by simp [nm, hl]) fun i h₁ h₂ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq'; exact (key i (by omega) hi).1
  · simp only [nm, List.length_map] at h₁ h₂; simpa [nm] using (key i h₂ h₁).2

theorem ctx_new {N : Id → Prop} {qs₁ qs qs₂ qs' qs₂' : List Param} {s : Subst} (hq2 : ∀ q ∈ qs₂, isExpParam q = true)
    (hfr : ∀ q ∈ qs', (∃ r ∈ qs, r.name = q.name) ∨ ∀ r ∈ qs₁ ++ qs₂, r.name ≠ q.name)
    (hl : qs₂.length = qs₂'.length) (h₁ : All2 (fun a b => SubstR Fresh (.param s a b)) qs₂ qs₂')
    (hN : ∀ x ∈ nm (qs₁ ++ qs' ++ qs₂'), x ∈ nm (qs₁ ++ qs ++ qs₂) ∨ ¬ N x) : ∀ x ∈ nm qs', x ∈ nm qs ∨ ¬ N x := by
  intro x hx
  obtain ⟨q, h, rfl⟩ := List.mem_map.mp hx
  rcases hfr q h with ⟨r, hr, he⟩ | h'
  · exact .inl (he ▸ List.mem_map_of_mem hr)
  · rcases hN q.name (by simp only [nm_app, List.mem_append]; exact .inl (.inr hx)) with h0 | h0
    · simp only [nm_app, List.mem_append] at h0
      rcases h0 with (h0 | h0) | h0
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp h0; exact (h' r (by simp [hr]) he).elim
      · exact .inl h0
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp h0; exact (h' r (by simp [hr]) he).elim
    · exact .inr h0

theorem dc_ctx {N : Id → Prop} {qs₁ qs qs₂ qs' qs₂' : List Param} {ems₁ ems₂ ems' ems₂' : List ExpMatch} {em : ExpMatch} {s : Subst}
    (hq : ∀ q ∈ qs₁ ++ qs ++ qs₂, isExpParam q = true) (hpm : PM Fresh Bi S N (ems₁ ++ em :: ems₂))
    (hfr : ∀ q ∈ qs', (∃ r ∈ qs, r.name = q.name) ∨ ∀ r ∈ qs₁ ++ qs₂, r.name ≠ q.name)
    (hl : qs₂.length = qs₂'.length) (h₁ : All2 (fun a b => SubstR Fresh (.param s a b)) qs₂ qs₂') (hl' : ems₂.length = ems₂'.length)
    (h₂ : All2 (fun a b => SubstR Fresh (.exp s a.1 b.1)) ems₂ ems₂') (h₃ : All2 (fun a b => SubstR Fresh (.exp s a.2 b.2)) ems₂ ems₂')
    (hN : ∀ x ∈ nm (qs₁ ++ qs' ++ qs₂'), x ∈ nm (qs₁ ++ qs ++ qs₂) ∨ ¬ N x)
    (ih : (∀ q ∈ qs, isExpParam q = true) → PM Fresh Bi S N [em] → (∀ x ∈ nm qs', x ∈ nm qs ∨ ¬ N x) → Dc Fresh Bi S N qs [em] s qs' ems') :
    Dc Fresh Bi S N (qs₁ ++ qs ++ qs₂) (ems₁ ++ em :: ems₂) s (qs₁ ++ qs' ++ qs₂') (ems₁ ++ ems' ++ ems₂') := by
  have hq0 : ∀ q ∈ qs, isExpParam q = true := fun q h => hq q (by simp [h])
  have hq1 : ∀ q ∈ qs₁, isExpParam q = true := fun q h => hq q (by simp [h])
  have hq2 : ∀ q ∈ qs₂, isExpParam q = true := fun q h => hq q (by simp [h])
  obtain ⟨hq3, hn3⟩ := params_nm hq2 hl h₁
  have hfr' : ∀ x ∈ nm qs', x ∈ nm qs ∨ (x ∉ nm qs₁ ∧ x ∉ nm qs₂) := by
    intro x hx; obtain ⟨q, h, rfl⟩ := List.mem_map.mp hx
    rcases hfr q h with ⟨r, hr, he⟩ | h
    · exact .inl (he ▸ List.mem_map_of_mem hr)
    · exact .inr ⟨fun hx => by obtain ⟨r, hr, he⟩ := List.mem_map.mp hx; exact h r (by simp [hr]) he, fun hx => by
        obtain ⟨r, hr, he⟩ := List.mem_map.mp hx; exact h r (by simp [hr]) he⟩
  have hnew : ∀ x ∈ nm qs', x ∈ nm qs ∨ ¬ N x := by
    intro x hx
    rcases hfr' x hx with h | ⟨h, h'⟩
    · exact .inl h
    · rcases hN x (by simp [nm_app, hx]) with h0 | h0
      · simp only [nm_app, List.mem_append] at h0; tauto
      · exact .inr h0
  obtain ⟨s1, s2, s3⟩ := sc_app.mp hpm.sc
  obtain ⟨t1, t2, t3, t4⟩ := s2
  have D := ih hq0 ⟨by simpa using hpm.l em (by simp), by simpa using hpm.r em (by simp), ⟨t1, t2, by simp, trivial⟩, by simpa using hpm.n em (by simp)⟩ hnew
  have hdom : ∀ x a, (x, a) ∈ s.exp → x ∈ pvs em.2 := fun x a h => by obtain ⟨-, ⟨p, hp, h⟩, -⟩ := D.va x a h; rw [List.mem_singleton.mp hp] at h; exact h
  have hran : ∀ x a, (x, a) ∈ s.exp → ∀ y ∈ pvs a, y ∈ pvs em.1 := fun x a h y hy => by obtain ⟨p, hp, h⟩ := (D.va x a h).2.2 y hy; rw [List.mem_singleton.mp hp] at h; exact h
  have hD : SubD s := ⟨D.ty, D.fn, fun x a h => (D.va x a h).1.1⟩
  have hv : ∀ x a, (x, a) ∈ s.exp → core a = true ∧ wn Fresh Bi S a := fun x a h => (D.va x a h).1
  have d1 : ∀ p ∈ ems₁, ∀ x, x ∈ pvs p.1 ∨ x ∈ pvs p.2 → ∀ a, (x, a) ∉ s.exp := fun p hp x hx a h => by
    have := s3 em (.head _) x (hdom x a h) p hp; tauto
  have d2 : ∀ p ∈ ems₂, ∀ x ∈ pvs p.2, ∀ a, (x, a) ∉ s.exp := fun p hp x hx a h => (t3 p hp x hx).2 (hdom x a h)
  have d3 : ∀ x ∈ pvs em.1, ∀ a, (x, a) ∉ s.exp := fun x hx a h => t2 x (hdom x a h) hx
  have hNem : ∀ x, x ∈ pvs em.1 ∨ x ∈ pvs em.2 → N x := hpm.n em (by simp)
  have key : ∀ i (h₁ : i < ems₂.length) (h₂' : i < ems₂'.length), core ems₂'[i].1 = true ∧ PSu Fresh Bi S s ems₂[i].1 ems₂'[i].1 ∧ PSu Fresh Bi S s ems₂[i].2 ems₂'[i].2 := fun i a b => by
    obtain ⟨p1, p2⟩ := hpm.l ems₂[i] (by simp); obtain ⟨p3, p4⟩ := hpm.r ems₂[i] (by simp)
    exact ⟨core_subst (h₂ i a b) hD p1, pt_subst hD.typ hv _ (core_pt p1) p2 (h₂ i a b), pt_subst hD.typ hv _ p3 p4 (h₃ i a b)⟩
  have hvl : ∀ i (h₁ : i < ems₂.length) (h₂' : i < ems₂'.length), pvs ems₂'[i].2 = pvs ems₂[i].2 ∧ ∀ x ∈ pvs ems₂'[i].1, x ∈ pvs ems₂[i].1 ∨ x ∈ pvs em.1 := fun i a b => by
    obtain ⟨-, k1, k2⟩ := key i a b
    refine ⟨k2.2.2.1.1 (d2 _ (List.getElem_mem a)), fun x hx => ?_⟩
    rcases k1.2.2.1.2 x hx with ⟨h, -⟩ | ⟨z, c, h, -, h'⟩
    exacts [.inl h, .inr (hran z c h x h')]
  have hn2 : ∀ p ∈ ems₂, ∀ x, x ∈ pvs p.1 ∨ x ∈ pvs p.2 → N x := fun p hp => hpm.n p (by simp [hp])
  have nw : ∀ y, y ∈ nm qs' ∧ y ∉ nm qs → ¬ N y := fun y ⟨h, h'⟩ => (hnew y h).resolve_left h'
  have hNe : ∀ {η' η : Id → Exp}, (∀ x, (x ∈ nm qs' → x ∈ nm qs) → η' x = η x) → ∀ x, N x → η' x = η x := fun h x hx =>
    h x fun hx' => (hnew x hx').resolve_right fun h => h hx
  -- the shapes of the later pairs
  have shp : ∀ {η' η : Id → Exp}, ExN N s η' η → ∀ i (h₁ : i < ems₂.length) (h₂' : i < ems₂'.length), ish η' ems₂'[i].1 = ish η ems₂[i].1 ∧ ish η' ems₂'[i].2 = ish η ems₂[i].2 := by
    intro η' η he i a b
    obtain ⟨-, k1, k2⟩ := key i a b
    obtain ⟨p1, -⟩ := hpm.l ems₂[i] (by simp); obtain ⟨p3, -⟩ := hpm.r ems₂[i] (by simp)
    obtain ⟨η₂, e1, e2⟩ := exN_ish he (core_pt p1) fun x hx => hn2 _ (List.getElem_mem a) x (.inl hx)
    obtain ⟨η₃, e3, e4⟩ := exN_ish he p3 fun x hx => hn2 _ (List.getElem_mem a) x (.inr hx)
    exact ⟨by rw [k1.2.2.2 _ _ e1, e2], by rw [k2.2.2.2 _ _ e3, e4]⟩
  have mem2 : ∀ p ∈ ems₂', ∃ i, ∃ (h₁ : i < ems₂.length) (h₂ : i < ems₂'.length), p = ems₂'[i] := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact ⟨i, by omega, hi, rfl⟩
  refine ⟨?_, D.ty, D.fn, fun x a h => ⟨hv x a h, ⟨em, by simp, hdom x a h⟩, fun y hy => ⟨em, by simp, hran x a h y hy⟩⟩, D.va', D.nd, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro q h; simp only [List.mem_append] at h; rcases h with (h | h) | h; exacts [hq1 q h, D.ps q h, hq3 q h]
  · intro x hx; simp only [nm_app, List.mem_append, hn3] at hx ⊢
    rcases hx with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact (D.nx x h).imp (fun h => .inl (.inr h)) id
    · exact .inl (.inr h)
  · intro p hp; simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact hpm.l p (by simp [hp])
    · exact D.pm.l p hp
    · obtain ⟨i, a, b, rfl⟩ := mem2 p hp; exact ⟨(key i a b).1, (key i a b).2.1.2.1⟩
  · intro p hp; simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact hpm.r p (by simp [hp])
    · exact D.pm.r p hp
    · obtain ⟨i, a, b, rfl⟩ := mem2 p hp; exact ⟨(key i a b).2.2.1, (key i a b).2.2.2.1⟩
  · refine sc_app.mpr ⟨sc_app.mpr ⟨s1, D.pm.sc, fun q hq x hx p hp => ?_⟩, sc_map hl' hvl (fun p hp x hx => (t3 p hp x hx).1) t4, fun q hq x hx p hp => ?_⟩
    · rcases D.rv q hq x hx with ⟨p', hp', h⟩ | h
      · rw [List.mem_singleton.mp hp'] at h; exact s3 em (.head _) x h p hp
      · exact ⟨fun h' => nw x h (hpm.n p (by simp [hp]) x (.inl h')), fun h' => nw x h (hpm.n p (by simp [hp]) x (.inr h'))⟩
    · obtain ⟨i, a, b, rfl⟩ := mem2 q hq
      rw [(hvl i a b).1] at hx
      rcases List.mem_append.mp hp with hp | hp
      · exact s3 _ (.tail _ (List.getElem_mem a)) x hx p hp
      · have h0 := t3 _ (List.getElem_mem a) x hx
        have hNx := hn2 _ (List.getElem_mem a) x (.inr hx)
        refine ⟨fun h' => ?_, fun h' => ?_⟩
        · rcases D.lv p hp x h' with ⟨p', hp', h⟩ | h
          · rw [List.mem_singleton.mp hp'] at h; exact h0.1 h
          · exact nw x h hNx
        · rcases D.rv p hp x h' with ⟨p', hp', h⟩ | h
          · rw [List.mem_singleton.mp hp'] at h; exact h0.2 h
          · exact nw x h hNx
  · intro p hp x hx; simp only [List.mem_append] at hp
    simp only [nm_app, List.mem_append]
    rcases hp with (hp | hp) | hp
    · exact .inl ⟨hpm.n p (by simp [hp]) x hx, d1 p hp x hx⟩
    · exact (D.pm.n p hp x hx).imp id fun h => .inl (.inr h)
    · obtain ⟨i, a, b, rfl⟩ := mem2 p hp
      rcases hx with hx | hx
      · rcases (key i a b).2.1.2.2.1.2 x hx with ⟨h, h'⟩ | ⟨z, c, h, -, h'⟩
        · exact .inl ⟨hn2 _ (List.getElem_mem a) x (.inl h), h'⟩
        · have := hran z c h x h'; exact .inl ⟨hNem x (.inl this), d3 x this⟩
      · rw [(hvl i a b).1] at hx; exact .inl ⟨hn2 _ (List.getElem_mem a) x (.inr hx), d2 _ (List.getElem_mem a) x hx⟩
  · intro p hp y hy; simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact .inl ⟨p, by simp [hp], hy⟩
    · rcases D.lv p hp y hy with ⟨p', hp', h⟩ | h
      · rw [List.mem_singleton.mp hp'] at h; exact .inl ⟨em, by simp, h⟩
      · refine .inr ⟨by simp [nm_app, h.1], fun h' => ?_⟩
        have := hfr' y h.1; simp only [nm_app, List.mem_append] at h'; have := h.2; tauto
    · obtain ⟨i, a, b, rfl⟩ := mem2 p hp
      rcases (hvl i a b).2 y hy with h | h
      · exact .inl ⟨_, List.mem_append_right _ (.tail _ (List.getElem_mem a)), h⟩
      · exact .inl ⟨em, by simp, h⟩
  · intro p hp y hy; simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact .inl ⟨p, by simp [hp], hy⟩
    · rcases D.rv p hp y hy with ⟨p', hp', h⟩ | h
      · rw [List.mem_singleton.mp hp'] at h; exact .inl ⟨em, by simp, h⟩
      · refine .inr ⟨by simp [nm_app, h.1], fun h' => ?_⟩
        have := hfr' y h.1; simp only [nm_app, List.mem_append] at h'; have := h.2; tauto
    · obtain ⟨i, a, b, rfl⟩ := mem2 p hp
      rw [(hvl i a b).1] at hy
      exact .inl ⟨_, List.mem_append_right _ (.tail _ (List.getElem_mem a)), hy⟩
  · intro η' η hη he hm p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    · have e1 := ish_congr (η := η) (η' := η') (core_pt (hpm.l p (by simp [hp])).1) fun x hx => he.2 x (hpm.n p (by simp [hp]) x (.inl hx)) (d1 p hp x (.inl hx))
      have e2 := ish_congr (η := η) (η' := η') (hpm.r p (by simp [hp])).1 fun x hx => he.2 x (hpm.n p (by simp [hp]) x (.inr hx)) (d1 p hp x (.inr hx))
      rw [e1, e2]; exact hm p (by simp [hp])
    · exact D.fw η' η hη he (fun p hp => hm p (by simp [hp])) _ (.head _)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨e1, e2⟩ := shp he i hi (by omega)
      rw [← e1, ← e2]; exact hm _ (List.mem_append_right _ (List.getElem_mem _))
  · intro η hη hm
    obtain ⟨η', h1, h2, h3, h4⟩ := D.bw η hη (fun p hp => by rw [List.mem_singleton.mp hp]; exact hm em (by simp))
    refine ⟨η', h1, h2, fun p hp => ?_, fun x hx => h4 x fun hx' => ?_⟩
    · simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · have e1 := ish_congr (η := η') (η' := η) (core_pt (hpm.l p (by simp [hp])).1) fun x hx => hNe h4 x (hpm.n p (by simp [hp]) x (.inl hx))
        have e2 := ish_congr (η := η') (η' := η) (hpm.r p (by simp [hp])).1 fun x hx => hNe h4 x (hpm.n p (by simp [hp]) x (.inr hx))
        rw [e1, e2]; exact hm p (by simp [hp])
      · exact h3 p hp
      · obtain ⟨i, a, b, rfl⟩ := mem2 p hp
        obtain ⟨e1, e2⟩ := shp h2 i a b
        rw [e1, e2]; exact hm _ (List.mem_append_right _ (.tail _ (List.getElem_mem a)))
    · have h5 := hx (by simp [nm_app, hx'])
      have := hfr' x hx'; simp only [nm_app, List.mem_append] at h5; tauto

/-! ## All steps -/

def tA (m : ExpMatch) : ArgMatch := (.exp m.1, .exp m.2)

/-- What a matching step says. -/
def MtJ (Fresh : Id → Prop) (Bi : Builtins) : J → Prop
  | .stepExpmatch S qs ems s qs' (some ems') => ∀ N : Id → Prop, (∀ q ∈ qs, isExpParam q = true) → PM Fresh Bi S N ems → (∀ x ∈ nm qs', x ∈ nm qs ∨ ¬ N x) →
      Dc Fresh Bi S N qs ems s qs' ems'
  | .stepExpmatch S _ ems _ _ none => Flag.on → ∀ N : Id → Prop, PM Fresh Bi S N ems → ∀ η, Sh η → ¬ Mt η ems
  | .stepArgmatchPlain S ams (some ams') => ∀ (N : Id → Prop) ems qs, ams = ems.map tA → (∀ q ∈ qs, isExpParam q = true) → PM Fresh Bi S N ems →
      ∃ ems', ams' = ems'.map tA ∧ Dc Fresh Bi S N qs ems {} qs ems'
  | .stepArgmatchPlain S ams none => Flag.on → ∀ (N : Id → Prop) ems, ams = ems.map tA → PM Fresh Bi S N ems → ∀ η, Sh η → ¬ Mt η ems
  | .stepArgmatch S qs ams s qs' (some ams') => ∀ (N : Id → Prop) ems, ams = ems.map tA → (∀ q ∈ qs, isExpParam q = true) → PM Fresh Bi S N ems →
      (∀ x ∈ nm qs', x ∈ nm qs ∨ ¬ N x) → ∃ ems', ams' = ems'.map tA ∧ Dc Fresh Bi S N qs ems s qs' ems'
  | .stepArgmatch S _ ams _ _ none => Flag.on → ∀ (N : Id → Prop) ems, ams = ems.map tA → PM Fresh Bi S N ems → ∀ η, Sh η → ¬ Mt η ems
  | _ => True

omit [Flag] in
theorem tA_single {ems : List ExpMatch} (h : [(a, b)] = ems.map tA) : ∃ e e', ems = [(e, e')] ∧ a = .exp e ∧ b = .exp e' := by
  match ems, h with
  | [(e, e')], h => simp [tA] at h; exact ⟨e, e', rfl, h.1, h.2⟩

theorem pm_mid {N : Id → Prop} {a b : List ExpMatch} {m : ExpMatch} (h : PM Fresh Bi S N (a ++ m :: b)) : PM Fresh Bi S N [m] :=
  ⟨by simpa using h.l m (by simp), by simpa using h.r m (by simp), ⟨(sc_app.mp h.sc).2.1.1, (sc_app.mp h.sc).2.1.2.1, by simp, trivial⟩, by simpa using h.n m (by simp)⟩

theorem pull_one {b : Exp} {it : Iter} {eps : List ExpPull} (h : pt (.iter b it eps) = true) : ∃ z t q, eps = [.mk z t q] := by
  match eps, h with
  | [.mk z t q], _ => exact ⟨z, t, q, rfl⟩
  | [], h => simp [pt, ptE] at h
  | _ :: _ :: _, h => simp [pt, ptE] at h

theorem mt_all {j : J} (h : Holds Fresh Bi j) : MtJ Fresh Bi j := by
  induction h
  case stepExpmatch_plain h _ => exact fun N hq hp _ => plain_dc hq hp h
  case stepExpmatch_plain_fail h _ => exact fun k N hp η hη => plain_none h hp k hη
  case stepExpmatch_ctx hfr hl h₁ hl' h₂ h₃ ih => exact fun N hq hp hN => dc_ctx hq hp hfr hl h₁ hl' h₂ h₃ hN fun a b c => ih N a b c
  case stepExpmatch_ctx_fail ih => exact fun k N hp η hη hm => ih k N (pm_mid hp) η hη fun p hp => by rw [List.mem_singleton.mp hp]; exact hm _ (by simp)
  case stepExpmatch_ITER_QUEST_some hl hf hnd hqd hs =>
    rename_i xs' qs e' e'' _ e _
    intro N hq hp hN
    obtain ⟨z, t, q, rfl⟩ := pull_one (hp.r _ (.head _)).1
    match xs', hl with
    | [x], _ =>
      have hb := (hp.r _ (.head _)).1; have hw := (hp.r _ (.head _)).2
      simp only [pt, ptE, Bool.and_eq_true] at hb
      have hx1 : x ∉ nm qs := fun h => by obtain ⟨r, hr, he⟩ := List.mem_map.mp h; exact hqd x (.head _) r hr he
      have hx2 : ¬ N x := (hN x (by simp [nm, Param.name])).resolve_left hx1
      obtain ⟨g1, g2, g3, g4⟩ := inst_ish (a := .var x) hb.2.1.1 hw.1 hs (fun e h => by simpa [ExpPull.x] using h.mem) ⟨.var x, by simp [ExpPull.x]⟩ rfl trivial
      obtain ⟨a1, a2⟩ := hp.l _ (.head _)
      have := iter_dc (qs' := .exp x t :: qs) (W := fun l => .opt l.head?) (es := [e]) (es' := [e'']) (xs := [x]) (mid := []) (MidP := True) hq (by simpa using hx2) (by simpa using hx1) (by simp) hp rfl rfl
        (by simpa [core, wn] using ⟨a1, a2⟩) (by simp [pvs]) (fun i h₁ h₂ => by simp at h₁; subst h₁; exact ⟨g1, g2, g3, g4⟩)
        ⟨rfl, trivial⟩ (by simp [pvs]) (by simp) (by simp [Mt]) (fun η cs hcs hi hlen w => by
          match cs, hlen with
          | [c], _ =>
            have hc := hi 0 (by simp) (by simp)
            simp only [List.getElem_cons_zero] at hc
            simp only [ish, hc, itS, List.map_cons, List.map_nil, List.head?_cons, List.mem_singleton, forall_eq, true_and]
            constructor
            · intro h
              split at h
              · rename_i ho; subst h
                refine ⟨by simpa [okI] using ho, fun η' h' => ?_⟩
                have := h' 0 (by simp) (by simp); simp at this; rw [this]
              · cases h
            · rintro ⟨h1, h2⟩
              have := h2 (fun _ => c) (fun i a b => by simp at a; subst a; rfl)
              subst this
              rw [if_pos (by simpa [okI] using h1)]) (fun q' h => by
          rcases List.mem_cons.mp h with rfl | h; exacts [rfl, hq q' h]) (by simp [nm, Param.name])
      simpa [ExpPull.t, ExpPull.e] using this
  case stepExpmatch_ITER_QUEST_none =>
    rename_i e' _ eps
    intro N hq hp hN
    obtain ⟨z, t, q, rfl⟩ := pull_one (hp.r _ (.head _)).1
    have := iter_dc (qs' := _) (W := fun l => .opt l.head?) (es := []) (es' := []) (xs := []) (mid := []) (MidP := True) hq (by simp) (by simp) (by simp) hp rfl rfl
      (by simp) (by simp [pvs]) (by simp) ⟨rfl, trivial⟩ (by simp [pvs]) (by simp) (by simp [Mt]) (fun η cs hcs hi hlen w => by
        obtain rfl := List.length_eq_zero_iff.mp hlen
        simp only [ish, itS, List.map_nil, List.head?_nil, List.not_mem_nil, false_implies, implies_true, true_and, and_true]
        constructor
        · intro h
          split at h
          · exact fun _ _ => h
          · cases h
        · intro h; have := h (fun _ => .bool true) (by simp); subst this; simp [okI]) hq (by simp)
    simpa [ExpPull.e] using this
  case stepExpmatch_ITER_SUP hn hl hk hf hnd hqd hr hs =>
    rename_i n xss' qs y e' es'' _ es eₙ eps
    intro N hq hp hN
    obtain ⟨z, t, q, rfl⟩ := pull_one (hp.r _ (.head _)).1
    obtain ⟨xs, rfl⟩ := ones fun xs h => by simpa using hk xs h
    have hcc : concat (xs.map fun x => [x]) = xs := by
      simp only [concat]; clear * -
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hcc] at hnd hqd
    have hqs : concat ((xs.map fun x => [x]).map fun xs' => List.zipWith (fun x' (ep : ExpPull) => Param.exp x' ep.t) xs' [ExpPull.mk z t q]) = xs.map fun x => .exp x t := by
      simp only [concat]; clear * -
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
    rw [hqs] at hN ⊢
    have hb := (hp.r _ (.head _)).1; have hw := (hp.r _ (.head _)).2
    simp only [pt, ptE, Bool.and_eq_true] at hb
    have hx1 : ∀ x ∈ xs, x ∉ nm qs := fun x hx h => by obtain ⟨r, hr, he⟩ := List.mem_map.mp h; exact hqd x hx r hr he
    have hx2 : ∀ x ∈ xs, ¬ N x := fun x hx => (hN x (by simp [nm, Param.name]; exact .inl hx)).resolve_left (hx1 x hx)
    obtain ⟨m, rfl⟩ : ∃ m, eₙ = .num (.nat m) := by
      have h := hb.1; unfold itP at h; split at h
      all_goals first | (cases h; done) | skip
      all_goals (rename_i he; cases he)
      exact ⟨_, rfl⟩
    obtain ⟨a1, a2⟩ := hp.l _ (.head _)
    simp only [core, coreL_iff] at a1; simp only [wn, wnL_iff] at a2
    simp only [List.length_map] at hl
    have hne := hb.2.1.2
    simp only [neI, bne_iff_ne, ne_eq] at hne
    have := iter_dc (qs' := xs.map (fun x => .exp x t) ++ qs) (W := .list) (es := es) (es' := es'') (xs := xs) (mid := [(.num (.nat n), .num (.nat m))]) (MidP := n = m) hq hx2 hx1 hnd hp (by omega) (by omega)
      (fun e he => ⟨a1 e he, a2 e he⟩) (by simp [pvs, pvsL_eq]) (fun i h₁ h₂ => by
        have h3 := hs i (by simpa using h₂) h₁
        simp only [List.getElem_map, List.map_cons, List.map_nil, ExpPull.x] at h3
        obtain ⟨g1, g2, g3, g4⟩ := inst_ish (a := .var xs[i]) hb.2.1.1 hw.1 h3 (fun e h => by
          have := h.mem; simp [Ne.symm hne] at this; exact this) ⟨.var xs[i], by simp⟩ rfl trivial
        exact ⟨g1, g2, g3, g4⟩)
      ⟨by simp only [core, coreL_iff]; simp [core], by simp only [wn, wnL_iff]; simp [wn]⟩ (by
        simp only [pvs, pvsL_eq]; clear * -
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [pvs, ih]) (by simp [core, wn, pt, pvs]) (by simp [Mt, ish]) (fun η cs hcs hi hlen w => by
          have he : es.map (ish η) = cs := List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by simp only [List.length_map] at h₁; simpa using hi i h₁ h₂
          simp only [ish, ishL_eq, he, itS]
          constructor
          · intro h
            split at h
            · rename_i ho; subst h
              simp only [okI, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ho
              refine ⟨⟨by omega, ho.2⟩, fun η' h' => congrArg _ (List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_)⟩
              simp only [List.length_map] at h₁
              simpa [ish] using h' i h₁ h₂
            · cases h
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have h4 := h3 (upd (fun _ => .bool true) xs cs) fun i a b => upd_in hnd (by omega) i a b
            have h5 : (xs.map Exp.var).map (ish (upd (fun _ => .bool true) xs cs)) = cs := List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
              simp only [List.length_map] at h₁
              simpa [ish] using upd_in (η := fun _ => .bool true) hnd (by omega) i h₁ h₂
            rw [h5] at h4; subst h4
            rw [if_pos]
            simp only [okI, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]; exact ⟨by omega, h2⟩) (fun q' h => by
        rcases List.mem_append.mp h with h | h
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; rfl
        · exact hq q' h) (by simp [nm, Param.name, Function.comp_def])
    simpa [ExpPull.e, Function.comp_def, List.mapIdx_cons] using this
  case stepArgmatchPlain_ctx1 h _ =>
    intro N ems qs he hq hp
    obtain ⟨e, e', rfl, rfl, rfl⟩ := tA_single he
    cases h with
    | stepArg_EXP_ctx h => exact ⟨[(_, e')], rfl, plain_dc hq hp (.stepExpmatchPlain_ctx1 h)⟩
  case stepArgmatchPlain_ctx2 h _ =>
    intro N ems qs he hq hp
    obtain ⟨e, e', rfl, rfl, rfl⟩ := tA_single he
    cases h with
    | stepArg_EXP_ctx h => exact ⟨[(e, _)], rfl, plain_dc hq hp (.stepExpmatchPlain_ctx2 h)⟩
  case stepArgmatchPlain_ctx_fail1 h _ =>
    intro k N ems he hp η hη
    obtain ⟨e, e', rfl, rfl, rfl⟩ := tA_single he
    cases h with
    | stepArg_EXP_ctx_fail h => exact plain_none (.stepExpmatchPlain_ctx_fail1 h) hp k hη
  case stepArgmatchPlain_ctx_fail2 h _ =>
    intro k N ems he hp η hη
    obtain ⟨e, e', rfl, rfl, rfl⟩ := tA_single he
    cases h with
    | stepArg_EXP_ctx_fail h => exact plain_none (.stepExpmatchPlain_ctx_fail2 h) hp k hη
  case stepArgmatch_plain ih => exact fun N ems he hq hp _ => ih N ems _ he hq hp
  case stepArgmatch_plain_fail ih => exact fun k N ems he hp => ih k N ems he hp
  case stepArgmatch_EXP =>
    intro N ems he hq hp _
    obtain ⟨e, e', rfl, h, h'⟩ := tA_single he
    cases h; cases h'
    rename_i x t e _
    obtain ⟨a, b, c, d, f, g⟩ := pm_one hp
    refine ⟨[], rfl, by simp, rfl, rfl, fun y b hb => by
        simp at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨a, ⟨_, .head _, by simp [pvs]⟩, fun y hy => ⟨_, .head _, hy⟩⟩, fun y b hb z hz c hc => by
        simp at hb hc; obtain ⟨rfl, rfl⟩ := hb; exact d y (by simp [pvs]) (hc.1 ▸ hz), by simp, fun y hy => .inr ⟨e, by simp [nm, Param.name] at hy; simp [hy]⟩,
      ⟨by simp, by simp, trivial, by simp⟩, by simp, by simp, fun η' η _ h _ => ?_, fun η hη hm => ?_⟩
    · rw [mt_one, ish_congr (core_pt a.1) fun y hy => h.2 y (f y hy) fun b hb => ?_]
      · exact (h.1 x e (.head _)).symm
      · simp at hb; exact d x (by simp [pvs]) (hb.1 ▸ hy)
    · refine ⟨η, hη, ⟨fun y b hb => ?_, fun _ _ _ => rfl⟩, by simp [Mt], fun _ _ => rfl⟩
      simp at hb; obtain ⟨rfl, rfl⟩ := hb; exact (mt_one.mp hm).symm
  case stepArgmatch_EXP_exp ih =>
    intro N ems he hq hp hN
    obtain ⟨e, e', rfl, h, h'⟩ := tA_single he
    cases h; cases h'
    exact ⟨_, rfl, ih N hq hp hN⟩
  case stepArgmatch_EXP_fail ih =>
    intro k N ems he hp
    obtain ⟨e, e', rfl, h, h'⟩ := tA_single he
    cases h; cases h'
    exact ih k N hp
  case stepArgmatch_ctx hfr hl h₁ hl' h₂ h₃ ih =>
    intro N ems he hq hp hN
    obtain ⟨e₁, e₂', rfl, rfl, he2⟩ := List.append_eq_map_iff.mp he
    obtain ⟨e, e₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp he2
    rename_i ams₂' _
    have : ∃ e₂' : List ExpMatch, ams₂' = e₂'.map tA := by
      refine ⟨ams₂'.map fun p => match p with | (.exp a, .exp b) => (a, b) | _ => (.bool true, .bool true), ?_⟩
      rw [List.map_map]
      refine (List.map_id _).symm.trans (List.map_congr_left fun p hp => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have a1 := h₂ i (hl' ▸ hi) hi
      have a2 := h₃ i (hl' ▸ hi) hi
      generalize ams₂'[i] = q at *
      obtain ⟨u, v⟩ := q
      simp only [List.getElem_map, tA] at a1 a2
      cases a1; cases a2; rfl
    obtain ⟨e₂', rfl⟩ := this
    have key : ∀ (e₂ e₂' : List ExpMatch) (f : ExpMatch → Exp) (g : ArgMatch → Arg), (∀ m, g (tA m) = .exp (f m)) → ∀ {s},
        All2 (fun a b => SubstR Fresh (.arg s (g a) (g b))) (e₂.map tA) (e₂'.map tA) → All2 (fun a b => SubstR Fresh (.exp s (f a) (f b))) e₂ e₂' := by
      intro e₂ e₂' f g hg s h i h₁ h₂
      have := h i (by simpa using h₁) (by simpa using h₂)
      rw [List.getElem_map, List.getElem_map, hg, hg] at this
      cases this with | arg_EXP h => exact h
    obtain ⟨ems', rfl, D⟩ := ih N [e] rfl (fun q h => hq q (List.mem_append_left _ (List.mem_append_right _ h))) (pm_mid hp)
      (ctx_new (fun q h => hq q (List.mem_append_right _ h)) hfr hl h₁ hN)
    exact ⟨e₁ ++ ems' ++ e₂', by simp, dc_ctx hq hp hfr hl h₁ (by simpa using hl') (key _ _ Prod.fst Prod.fst (fun _ => rfl) h₂)
      (key _ _ Prod.snd Prod.snd (fun _ => rfl) h₃) hN fun _ _ _ => D⟩
  case stepArgmatch_ctx_fail ih =>
    intro k N ems he hp η hη hm
    obtain ⟨e₁, e₂', rfl, rfl, he2⟩ := List.append_eq_map_iff.mp he
    obtain ⟨e, e₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp he2
    exact ih k N [e] rfl (pm_mid hp) η hη fun p hp => by rw [List.mem_singleton.mp hp]; exact hm _ (by simp)
  all_goals first
    | trivial
    | (simp only [MtJ]; done)
    | (intro N ems he hq _ _; have := hq _ (.head _); simp [isExpParam] at this; done)

end

end RuleTr
