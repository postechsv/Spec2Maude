import Spec2MaudeLean.IlDen

/-!
# Patterns of a definition with several clauses (step H7 of `PLAN.md`)

`pt p`: `p` is a pattern: data with variables, `[p₁, ..] ++ q`, and iterations `x*`, `x?` over one
variable (`idB`: the body is the variable, or again such an iteration). `ish η p`: the shape of `p`
with the shapes `η` for the variables; `junk` if an iteration has no value. `core` (`IlDen.lean`) is
the class of the matched values, which may contain the variables of list elements.
-/

namespace RuleTr

open Formal DefIL RelEv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- A term that is the shape of no value. -/
def junk : Exp := .len (.bool true)

def itP : Iter → Bool
  | .star | .quest | .sup _ (.num (.nat _)) => true
  | _ => false

/-- The index of `^(y<n)` is not `z`. -/
def neI : Iter → Id → Bool
  | .sup y _, z => y != z
  | _, _ => true

/-- The iteration body `b` returns the element `z`. -/
def idB : Id → Exp → Bool
  | z, .var y => y == z
  | z, .iter b it [.mk w _ (.var y)] => (y == z && itP it) && idB w b
  | _, _ => false

/-- The shape `c` is iterated by `it`, and its elements satisfy `P`. -/
def okI (P : Exp → Bool) : Iter → Exp → Bool
  | .star, .list l => l.all P
  | .sup _ (.num (.nat n)), .list l => l.length == n && l.all P
  | .quest, .opt none => true
  | .quest, .opt (some c) => P c
  | _, _ => false

/-- The element `c` is accepted by the body `b`. -/
def okS : Exp → Exp → Bool
  | .var _, _ => true
  | .iter b it _, c => okI (okS b) it c
  | _, _ => false

mutual
def pt : Exp → Bool
  | .var _ | .num _ | .bool _ | .text _ | .opt none => true
  | .tup es | .list es => ptL es
  | .inj _ _ e _ | .opt (some e) => pt e
  | .str _ fs => ptF fs
  | .cat (.list ps) q => ptL ps && pt q
  | .iter b it eps => itP it && ptE b it eps
  | _ => false
def ptL : List Exp → Bool
  | [] => true
  | e :: es => pt e && ptL es
def ptF : List ExpField → Bool
  | [] => true
  | .mk _ e _ :: fs => pt e && ptF fs
def ptE (b : Exp) (it : Iter) : List ExpPull → Bool
  | [.mk z _ q] => (idB z b && neI it z) && pt q
  | _ => false
end

mutual
/-- The variables of a pattern. -/
def pvs : Exp → List Id
  | .var x => [x]
  | .tup es | .list es => pvsL es
  | .inj _ _ e _ | .opt (some e) => pvs e
  | .str _ fs => pvsF fs
  | .cat a b => pvs a ++ pvs b
  | .iter _ _ eps => pvsE eps
  | _ => []
def pvsL : List Exp → List Id
  | [] => []
  | e :: es => pvs e ++ pvsL es
def pvsF : List ExpField → List Id
  | [] => []
  | .mk _ e _ :: fs => pvs e ++ pvsF fs
def pvsE : List ExpPull → List Id
  | [] => []
  | .mk _ _ e :: eps => pvs e ++ pvsE eps
end

def catS : Exp → Exp → Exp
  | .list a, .list b => .list (a ++ b)
  | _, _ => junk

def itS (b : Exp) (it : Iter) (w : Exp) : Exp := if okI (okS b) it w then w else junk

theorem itS_congr {b b' : Exp} {it it' : Iter} {w : Exp} (h1 : okS b' = okS b) (h2 : ∀ P c, okI P it' c = okI P it c) : itS b' it' w = itS b it w := by
  have : okI (okS b') it' w = okI (okS b) it w := by rw [h1, h2]
  unfold itS; simp only [this]

mutual
def ish (η : Id → Exp) : Exp → Exp
  | .var x => η x
  | .tup es => .tup (ishL η es)
  | .list es => .list (ishL η es)
  | .inj _ m e _ => .inj dT m (ish η e) none
  | .opt none => .opt none
  | .opt (some e) => .opt (some (ish η e))
  | .str _ fs => .str dT (ishF η fs)
  | .cat a b => catS (ish η a) (ish η b)
  | .iter b it eps => itS b it (ishE η eps)
  | e => e
def ishL (η : Id → Exp) : List Exp → List Exp
  | [] => []
  | e :: es => ish η e :: ishL η es
def ishF (η : Id → Exp) : List ExpField → List ExpField
  | [] => []
  | .mk a e _ :: fs => .mk a (ish η e) none :: ishF η fs
def ishE (η : Id → Exp) : List ExpPull → Exp
  | [.mk _ _ e] => ish η e
  | _ => junk
end

theorem ptL_iff : ∀ {es : List Exp}, ptL es = true ↔ ∀ e ∈ es, pt e = true
  | [] => by simp [ptL]
  | e :: es => by simp [ptL, ptL_iff]
theorem ptF_iff : ∀ {fs : List ExpField}, ptF fs = true ↔ ∀ f ∈ fs, pt f.e = true
  | [] => by simp [ptF]
  | .mk a e q :: fs => by simp [ptF, ptF_iff, ExpField.e]
theorem pvsL_eq : ∀ es : List Exp, pvsL es = es.flatMap pvs
  | [] => rfl
  | e :: es => by simp [pvsL, pvsL_eq es]
theorem pvsF_eq : ∀ fs : List ExpField, pvsF fs = fs.flatMap fun f => pvs f.e
  | [] => rfl
  | .mk a e q :: fs => by simp [pvsF, pvsF_eq fs, ExpField.e]
theorem ishL_eq (η : Id → Exp) : ∀ es : List Exp, ishL η es = es.map (ish η)
  | [] => rfl
  | e :: es => by simp [ishL, ishL_eq η es]
def ishFd (η : Id → Exp) (f : ExpField) : ExpField := .mk f.a (ish η f.e) none
theorem ishF_eq (η : Id → Exp) : ∀ fs : List ExpField, ishF η fs = fs.map (ishFd η)
  | [] => rfl
  | .mk a e q :: fs => by simp [ishF, ishF_eq η fs, ishFd, ExpField.a, ExpField.e]

inductive AtomE : Exp → Prop
  | num : AtomE (.num n)
  | bool : AtomE (.bool b)
  | text : AtomE (.text t)
  | none : AtomE (.opt none)

/-- Induction over patterns and matched values. -/
theorem exp_ind {P : Exp → Prop} (hv : ∀ x, P (.var x)) (ha : ∀ e, (∀ η, ish η e = e) → strip e = e → pvs e = [] → (∀ x, e ≠ .var x) → core e = true → isData e = true → AtomE e → P e)
    (ht : ∀ es, (∀ e ∈ es, P e) → P (.tup es)) (hl : ∀ es, (∀ e ∈ es, P e) → P (.list es)) (hi : ∀ t m e q, P e → P (.inj t m e q))
    (ho : ∀ e, P e → P (.opt (some e))) (hs : ∀ t fs, (∀ f ∈ fs, P f.e) → P (.str t fs)) (hc : ∀ ps q, (∀ p ∈ ps, P p) → P q → P (.cat (.list ps) q))
    (hit : ∀ b it z t q, P q → P (.iter b it [.mk z t q])) : ∀ (n : ℕ) e, sizeOf e ≤ n → pt e = true → P e := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e hn hp
    have many : ∀ es : List Exp, sizeOf es ≤ n → ptL es = true → ∀ e ∈ es, P e := fun es h h' e he =>
      ih e (by have := List.sizeOf_lt_of_mem he; omega) (ptL_iff.mp h' e he)
    cases e with
    | var x => exact hv x
    | num => exact ha _ (fun _ => rfl) rfl rfl (by simp) rfl rfl .num
    | bool => exact ha _ (fun _ => rfl) rfl rfl (by simp) rfl rfl .bool
    | text => exact ha _ (fun _ => rfl) rfl rfl (by simp) rfl rfl .text
    | tup es => simp at hn; exact ht es (many es (by omega) (by simpa [pt] using hp))
    | list es => simp at hn; exact hl es (many es (by omega) (by simpa [pt] using hp))
    | inj t m e q => simp at hn; exact hi _ _ _ _ (ih e (by omega) (by simpa [pt] using hp))
    | opt o => cases o with
      | none => exact ha _ (fun _ => rfl) rfl rfl (by simp) rfl rfl .none
      | some e => simp at hn; exact ho e (ih e (by omega) (by simpa [pt] using hp))
    | str t fs =>
      simp only [pt, ptF_iff] at hp
      refine hs t fs fun f hf => ih _ ?_ (hp f hf)
      have := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at hn; omega
    | cat a b => cases a with
      | list ps =>
        simp only [pt, Bool.and_eq_true] at hp; simp at hn
        exact hc ps b (many ps (by omega) hp.1) (ih b (by omega) hp.2)
      | _ => simp [pt] at hp
    | iter b it eps => match eps, hp with
      | [.mk z t q], hp =>
        simp only [pt, ptE, Bool.and_eq_true] at hp; simp at hn
        exact hit _ _ _ _ _ (ih q (by omega) hp.2.2)
      | [], hp => simp [pt, ptE] at hp
      | _ :: _ :: _, hp => simp [pt, ptE] at hp
    | _ => simp [pt] at hp

theorem core_ptN : ∀ (n : ℕ) (e : Exp), sizeOf e ≤ n → core e = true → pt e = true := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e hn hc
    cases e with
    | var | num | bool | text => rfl
    | tup es | list es =>
      simp only [core, coreL_iff] at hc; simp only [pt, ptL_iff]; simp at hn
      intro e he; have := List.sizeOf_lt_of_mem he; exact ih e (by omega) (hc e he)
    | inj t m e q => simp at hn; simp only [pt]; exact ih e (by omega) (by simpa [core] using hc)
    | opt o => cases o with
      | none => rfl
      | some e => simp at hn; simp only [pt]; exact ih e (by omega) (by simpa [core] using hc)
    | str t fs =>
      simp only [core, coreF_iff] at hc; simp only [pt, ptF_iff]
      intro f hf; have := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at hn; exact ih _ (by omega) (hc f hf)
    | _ => simp [core] at hc

theorem core_pt (h : core e = true) : pt e = true := core_ptN _ e le_rfl h

/-- The values of the variables are shapes of data. -/
def Sh (η : Id → Exp) : Prop := ∀ x, isData (η x) = true

theorem isData_junk : isData junk = false := rfl

theorem ish_core (hη : Sh η) (h : core e = true) : isData (ish η e) = true := by
  refine exp_ind (P := fun e => core e = true → isData (ish η e) = true) (fun x _ => hη x) (fun e h _ _ _ _ hd _ _ => by rw [h]; exact hd)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ e le_rfl (core_pt h) h
  · intro es ih h; simp only [core, coreL_iff] at h; simp only [ish, ishL_eq, isData, isDataL_iff, List.forall_mem_map]; exact fun e he => ih e he (h e he)
  · intro es ih h; simp only [core, coreL_iff] at h; simp only [ish, ishL_eq, isData, isDataL_iff, List.forall_mem_map]; exact fun e he => ih e he (h e he)
  · intro t m e q ih h; simp only [ish, isData]; exact ih (by simpa [core] using h)
  · intro e ih h; simp only [ish, isData]; exact ih (by simpa [core] using h)
  · intro t fs ih h; simp only [core, coreF_iff] at h
    simp only [ish, ishF_eq, isData, isDataF_iff, List.forall_mem_map]; exact fun f hf => ih f hf (h f hf)
  · intro ps q _ _ h; simp [core] at h
  · intro b it z t q _ h; simp [core] at h

theorem data_ish (η : Id → Exp) (h : isData e = true) : ish η e = strip e ∧ pvs e = [] := by
  refine exp_ind (P := fun e => isData e = true → ish η e = strip e ∧ pvs e = []) ?_ (fun e h h' h'' _ _ _ _ _ => ⟨by rw [h, h'], h''⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ e le_rfl (core_pt (core_of_data h)) h
  · intro x h; simp [isData] at h
  · intro es ih h; simp only [isData, isDataL_iff] at h
    simp only [ish, ishL_eq, strip, stripL_eq, pvs, pvsL_eq, List.flatMap_eq_nil_iff]
    exact ⟨by rw [List.map_congr_left fun e he => (ih e he (h e he)).1], fun e he => (ih e he (h e he)).2⟩
  · intro es ih h; simp only [isData, isDataL_iff] at h
    simp only [ish, ishL_eq, strip, stripL_eq, pvs, pvsL_eq, List.flatMap_eq_nil_iff]
    exact ⟨by rw [List.map_congr_left fun e he => (ih e he (h e he)).1], fun e he => (ih e he (h e he)).2⟩
  · intro t m e q ih h; obtain ⟨a, b⟩ := ih (by simpa [isData] using h); simp [ish, strip, pvs, a, b]
  · intro e ih h; obtain ⟨a, b⟩ := ih (by simpa [isData] using h); simp [ish, strip, pvs, a, b]
  · intro t fs ih h; simp only [isData, isDataF_iff] at h
    simp only [ish, ishF_eq, strip, stripF_eq, pvs, pvsF_eq, List.flatMap_eq_nil_iff]
    refine ⟨congrArg _ (List.map_congr_left fun f hf => ?_), fun f hf => (ih f hf (h f hf)).2⟩
    simp [ishFd, stripFd, (ih f hf (h f hf)).1]
  · intro ps q _ _ h; simp [isData] at h
  · intro b it z t q _ h; simp [isData] at h

theorem ish_congr {η η' : Id → Exp} (hp : pt p = true) : (∀ x ∈ pvs p, η x = η' x) → ish η p = ish η' p := by
  refine exp_ind (P := fun p => (∀ x ∈ pvs p, η x = η' x) → ish η p = ish η' p) ?_ (fun e h _ _ _ _ _ _ _ => by rw [h, h])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ p le_rfl hp
  · intro x h; exact h x (by simp [pvs])
  all_goals (try simp only [ish, ishL_eq, ishF_eq, ishE, pvs, pvsL_eq, pvsF_eq, pvsE, List.mem_flatMap, List.mem_append, List.append_nil, Exp.tup.injEq, Exp.list.injEq])
  · intro es ih h; exact List.map_congr_left fun e he => ih e he fun x hx => h x ⟨e, he, hx⟩
  · intro es ih h; exact List.map_congr_left fun e he => ih e he fun x hx => h x ⟨e, he, hx⟩
  · intro t m e q ih h; rw [ih h]
  · intro e ih h; rw [ih h]
  · intro t fs ih h; refine congrArg _ (List.map_congr_left fun f hf => ?_); simp only [ishFd]; rw [ih f hf fun x hx => h x ⟨f, hf, hx⟩]
  · intro ps q ih ih' h
    rw [ih' fun x hx => h x (.inr hx), List.map_congr_left fun e he => ih e he fun x hx => h x (.inl ⟨e, he, hx⟩)]
  · intro b it z t q ih h; rw [ih h]

/-! ## Expressions that do not fail while they are annotated -/

/-- Whether annotations have to be free of failures. A guessed value may have any annotation. -/
class Flag where
  on : Prop

section
variable (Fresh : Id → Prop) (Bi : Builtins) (S : Store) [Flag]

/-- A type after steps and substitutions. -/
def TReach : Typ → Typ → Prop :=
  Relation.ReflTransGen fun a b => Holds Fresh Bi (.stepTyp S a (some b)) ∨ ∃ s : Subst, s.typ = [] ∧ SubstR Fresh (.typ s a b)
def QReach : QuantPrems → QuantPrems → Prop :=
  Relation.ReflTransGen fun a b => Holds Fresh Bi (.stepQuantprems S a (some b)) ∨ ∃ s : Subst, SubstR Fresh (.quantprems s a b)

/-- Nothing is asked of the types: their reduction does not make an expression fail (GAP G18). -/
def TNF (_ : Typ) : Prop := (fun (_ : Id → Prop) (_ : Builtins) (_ : Store) => True) Fresh Bi S
def QNF (qp : QuantPrems) : Prop := Flag.on → ∀ qp', QReach Fresh Bi S qp qp' → ¬ Holds Fresh Bi (.stepQuantprems S qp' none)
/-- Checking the case `m` of `t` never fails. -/
def CNF (t : Typ) (m : Mixop) : Prop := ∀ t₁, TReach Fresh Bi S t t₁ → ∀ tcs t' qp e qp', Holds Fresh Bi (.expandTyp S t₁ (.variant tcs)) →
  .mk m (.mk t' qp) ∈ tcs → SubstR Fresh (.quantprems (tupsubst e t') qp qp') → QNF Fresh Bi S qp'
def FNF (t : Typ) : Prop := ∀ t₁, TReach Fresh Bi S t t₁ → ∀ tfs, Holds Fresh Bi (.expandTyp S t₁ (.struct tfs)) →
  ∀ tf ∈ tfs, ∀ e qp', SubstR Fresh (.quantprems (tupsubst e tf.tp.t) tf.tp.qp qp') → QNF Fresh Bi S qp'

/-- The types in an iteration body do not fail. -/
def wnb : Exp → Prop
  | .iter b _ [.mk _ t _] => TNF Fresh Bi S t ∧ wnb b
  | _ => True

mutual
def wn : Exp → Prop
  | .tup es | .list es => wnL es
  | .inj t m e q => (TNF Fresh Bi S t ∧ (q = none → CNF Fresh Bi S t m) ∧ ∀ qp, q = some qp → QNF Fresh Bi S qp) ∧ wn e
  | .opt (some e) => wn e
  | .str t fs => (TNF Fresh Bi S t ∧ ((∃ f ∈ fs, f.qp = none) → FNF Fresh Bi S t)) ∧ wnF fs
  | .cat a b => wn a ∧ wn b
  | .iter b _ eps => wnb Fresh Bi S b ∧ wnE eps
  | _ => True
def wnL : List Exp → Prop
  | [] => True
  | e :: es => wn e ∧ wnL es
def wnF : List ExpField → Prop
  | [] => True
  | .mk _ e q :: fs => ((∀ qp, q = some qp → QNF Fresh Bi S qp) ∧ wn e) ∧ wnF fs
def wnE : List ExpPull → Prop
  | [] => True
  | .mk _ t e :: eps => (TNF Fresh Bi S t ∧ wn e) ∧ wnE eps
end
end

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} [Flag]

theorem wnL_iff : ∀ {es : List Exp}, wnL Fresh Bi S es ↔ ∀ e ∈ es, wn Fresh Bi S e
  | [] => by simp [wnL]
  | e :: es => by simp [wnL, wnL_iff]
theorem wnF_iff : ∀ {fs : List ExpField}, wnF Fresh Bi S fs ↔ ∀ f ∈ fs, (∀ qp, f.qp = some qp → QNF Fresh Bi S qp) ∧ wn Fresh Bi S f.e
  | [] => by simp [wnF]
  | .mk a e q :: fs => by simp [wnF, wnF_iff, ExpField.e, ExpField.qp]

theorem TNF.step (_ : TNF Fresh Bi S t) (_ : Holds Fresh Bi (.stepTyp S t (some t'))) : TNF Fresh Bi S t' := trivial
theorem TNF.subst (_ : TNF Fresh Bi S t) (_ : SubstR Fresh (.typ s t t')) : TNF Fresh Bi S t' := trivial
theorem CNF.step (h : CNF Fresh Bi S t m) (h' : Holds Fresh Bi (.stepTyp S t (some t'))) : CNF Fresh Bi S t' m := fun _ h₁ => h _ (.head (.inl h') h₁)
theorem CNF.subst (h : CNF Fresh Bi S t m) (hs : s.typ = []) (h' : SubstR Fresh (.typ s t t')) : CNF Fresh Bi S t' m := fun _ h₁ => h _ (.head (.inr ⟨s, hs, h'⟩) h₁)
theorem FNF.step (h : FNF Fresh Bi S t) (h' : Holds Fresh Bi (.stepTyp S t (some t'))) : FNF Fresh Bi S t' := fun _ h₁ => h _ (.head (.inl h') h₁)
theorem FNF.subst (h : FNF Fresh Bi S t) (hs : s.typ = []) (h' : SubstR Fresh (.typ s t t')) : FNF Fresh Bi S t' := fun _ h₁ => h _ (.head (.inr ⟨s, hs, h'⟩) h₁)
theorem QNF.step (h : QNF Fresh Bi S t) (h' : Holds Fresh Bi (.stepQuantprems S t (some t'))) : QNF Fresh Bi S t' := fun k _ h₁ => h k _ (.head (.inl h') h₁)
theorem QNF.subst (h : QNF Fresh Bi S t) (h' : SubstR Fresh (.quantprems s t t')) : QNF Fresh Bi S t' := fun k _ h₁ => h k _ (.head (.inr ⟨s, h'⟩) h₁)

/-- Equal, or both no shapes of data. -/
def Sm (a b : Exp) : Prop := a = b ∨ (isData a = false ∧ isData b = false)

theorem Sm.refl (a : Exp) : Sm a a := .inl rfl
theorem Sm.trans (h : Sm a b) (h' : Sm b c) : Sm a c := by
  rcases h with rfl | ⟨h, h1⟩ <;> rcases h' with rfl | ⟨h', h2⟩
  exacts [.inl rfl, .inr ⟨h', h2⟩, .inr ⟨h, h1⟩, .inr ⟨h, h2⟩]
theorem Sm.symm (h : Sm a b) : Sm b a := h.imp Eq.symm And.symm
theorem Sm.data (h : Sm a b) (hd : isData c = true) : a = c ↔ b = c := by
  rcases h with rfl | ⟨h1, h2⟩
  · rfl
  · constructor <;> rintro rfl <;> simp_all

theorem isDataL_false {l : List Exp} : isDataL l = false ↔ ∃ e ∈ l, isData e = false := by
  rw [← Bool.not_eq_true, isDataL_iff]; push_neg; simp

theorem sm_list : ∀ {as bs : List Exp}, List.Forall₂ Sm as bs → as = bs ∨ (isDataL as = false ∧ isDataL bs = false)
  | [], [], _ => .inl rfl
  | a :: as, b :: bs, .cons h hs => by
    rcases h with rfl | ⟨h1, h2⟩
    · rcases sm_list hs with rfl | ⟨h1, h2⟩
      · exact .inl rfl
      · exact .inr (by simp [isDataL, h1, h2])
    · exact .inr (by simp [isDataL, h1, h2])

theorem Sm.tup (h : List.Forall₂ Sm as bs) : Sm (.tup as) (.tup bs) := (sm_list h).imp (by rintro rfl; rfl) (by simp [isData])
theorem Sm.list (h : List.Forall₂ Sm as bs) : Sm (.list as) (.list bs) := (sm_list h).imp (by rintro rfl; rfl) (by simp [isData])
theorem Sm.inj (h : Sm a b) : Sm (.inj t m a q) (.inj t m b q) := h.imp (by rintro rfl; rfl) (by simp [isData])
theorem Sm.some (h : Sm a b) : Sm (.opt (Option.some a)) (.opt (Option.some b)) := h.imp (by rintro rfl; rfl) (by simp [isData])

theorem catS_nd (h : isData a = false ∨ isData b = false) : isData (catS a b) = false := by
  unfold catS; split
  · simp only [isData] at h ⊢
    rw [isDataL_false]
    rcases h with h | h
    · obtain ⟨e, he, h⟩ := isDataL_false.mp h; exact ⟨e, by simp [he], h⟩
    · obtain ⟨e, he, h⟩ := isDataL_false.mp h; exact ⟨e, by simp [he], h⟩
  · rfl

theorem Sm.cat (h : Sm a b) (h' : Sm c d) : Sm (catS a c) (catS b d) := by
  rcases h with rfl | ⟨h1, h2⟩ <;> rcases h' with rfl | ⟨h3, h4⟩
  exacts [.inl rfl, .inr ⟨catS_nd (.inr h3), catS_nd (.inr h4)⟩, .inr ⟨catS_nd (.inl h1), catS_nd (.inl h2)⟩, .inr ⟨catS_nd (.inl h1), catS_nd (.inl h2)⟩]

theorem itS_nd {it : Iter} (h : isData c = false) : isData (itS b it c) = false := by unfold itS; split; exacts [h, rfl]
theorem Sm.it {it : Iter} (h : Sm c d) : Sm (itS b it c) (itS b it d) := by
  rcases h with rfl | ⟨h1, h2⟩
  exacts [.inl rfl, .inr ⟨itS_nd h1, itS_nd h2⟩]

theorem isDataF_false {l : List ExpField} : isDataF l = false ↔ ∃ e ∈ l, isData e.e = false := by
  rw [← Bool.not_eq_true, isDataF_iff]; push_neg; simp

theorem Sm.str {t : Typ} : ∀ {fs gs : List ExpField}, List.Forall₂ (fun f g => f.a = g.a ∧ f.qp = g.qp ∧ Sm f.e g.e) fs gs → Sm (.str t fs) (.str t gs)
  | [], [], _ => .inl rfl
  | .mk a e q :: fs, .mk b f r :: gs, .cons ⟨h1, h2, h3⟩ hs => by
    simp only [ExpField.a, ExpField.e, ExpField.qp] at h1 h2 h3; subst h1 h2
    rcases h3 with rfl | ⟨h3, h4⟩
    · rcases Sm.str (t := t) hs with h | ⟨h3, h4⟩
      · simp only [Exp.str.injEq, true_and] at h; subst h; exact .inl rfl
      · simp only [isData] at h3 h4; exact .inr (by simp [isData, isDataF, h3, h4])
    · exact .inr (by simp [isData, isDataF, h3, h4])

theorem sm_set {f : Exp → Exp} {es : List Exp} {n : ℕ} {e e' : Exp} (hn : es[n]? = some e) (h : Sm (f e') (f e)) :
    List.Forall₂ Sm ((es.set n e').map f) (es.map f) := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i h₁ h₂ => ?_⟩
  simp only [List.length_map, List.length_set] at h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_set]
  split
  · rename_i hi; subst hi; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hn; exact h
  · exact .refl _

theorem nd_get {f : Exp → Exp} {es : List Exp} {n : ℕ} {e : Exp} (hn : es[n]? = some e) (h : isData (f e) = false) : isDataL (es.map f) = false :=
  isDataL_false.mpr ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hn), h⟩

/-- What a step of a pattern preserves; a failing pattern is the shape of no value. -/
def PSt (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (p : Exp) : Prop :=
  (∀ p', Holds Fresh Bi (.stepExp S p (some p')) → pt p' = true ∧ wn Fresh Bi S p' ∧ pvs p' = pvs p ∧ ∀ η, Sm (ish η p') (ish η p)) ∧
    (Holds Fresh Bi (.stepExp S p none) → Flag.on → ∀ η, isData (ish η p) = false)

theorem pst_list {es : List Exp} (hp : ∀ e ∈ es, pt e = true) (hw : ∀ e ∈ es, wn Fresh Bi S e) (ih : ∀ e ∈ es, PSt Fresh Bi S e)
    {n : ℕ} {e e' : Exp} (hn : es[n]? = some e) (h : Holds Fresh Bi (.stepExp S e (some e'))) :
    (∀ e ∈ es.set n e', pt e = true) ∧ (∀ e ∈ es.set n e', wn Fresh Bi S e) ∧ (es.set n e').flatMap pvs = es.flatMap pvs ∧
      ∀ η, List.Forall₂ Sm ((es.set n e').map (ish η)) (es.map (ish η)) := by
  have hm := List.mem_of_getElem? hn
  obtain ⟨a, b, c, d⟩ := (ih e hm).1 _ h
  refine ⟨fun x hx => ?_, fun x hx => ?_, by rw [List.flatMap_def, List.flatMap_def, map_set_eq pvs hn c], fun η => sm_set hn (d η)⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl; exacts [hp x hx, a]
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl; exacts [hw x hx, b]
/-- An iteration body, by cases. -/
theorem idB_cases {z : Id} {b : Exp} (h : idB z b = true) : b = .var z ∨ ∃ b₁ it w t, b = .iter b₁ it [.mk w t (.var z)] ∧ itP it = true ∧ idB w b₁ = true := by
  cases b with
  | var y => simp only [idB, beq_iff_eq] at h; exact .inl (by rw [h])
  | iter b₁ it eps =>
    unfold idB at h; split at h
    · rename_i he; cases he
    · rename_i he; cases he
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h; exact .inr ⟨_, _, _, _, rfl, h1, h2⟩
    · cases h
  | _ => simp [idB] at h

theorem one_set {ep ep' : ExpPull} {n : ℕ} (hn : [ep][n]? = some ep₀) : ep₀ = ep ∧ [ep].set n ep' = [ep'] := by
  cases n with
  | zero => simp at hn; exact ⟨hn.symm, rfl⟩
  | succ n => simp at hn

/-- A step of an iterator: only `n` in `^n` can step, and a number does not. -/
theorem no_stepIter (h : itP it = true) : ¬ Holds Fresh Bi (.stepIter S it r) := by
  intro h'
  cases h' with
  | stepIter_SUP_ctx h' =>
    unfold itP at h; split at h
    all_goals first | (cases h; done) | skip
    all_goals (rename_i he; cases he)
    cases h'
  | stepIter_SUP_ctx_fail h' =>
    unfold itP at h; split at h
    all_goals first | (cases h; done) | skip
    all_goals (rename_i he; cases he)
    cases h'

/-- A step of an iteration body changes only types; it does not fail. -/
theorem idB_step : ∀ (n : ℕ) {b : Exp} {z : Id}, sizeOf b ≤ n → idB z b = true → wnb Fresh Bi S b →
    (∀ b', Holds Fresh Bi (.stepExp S b (some b')) → idB z b' = true ∧ wnb Fresh Bi S b' ∧ okS b' = okS b) ∧ (Holds Fresh Bi (.stepExp S b none) → Flag.on → False) := by
  intro n
  induction n with
  | zero => intro b z h; cases b <;> simp at h
  | succ n ih =>
    intro b z hn hb hw
    rcases idB_cases hb with rfl | ⟨b₁, it, w, t, rfl, hit, hb₁⟩
    · exact ⟨fun b' h => (by cases h), fun h => by cases h⟩
    · simp only [wnb] at hw; simp at hn
      obtain ⟨ih1, ih2⟩ := ih (by omega) hb₁ hw.2
      have noList : ∀ {l : List (List Exp)}, [ExpPull.mk w t (Exp.var z)].length = l.length → All2 (fun ep l => ep.e = Exp.list l) [ExpPull.mk w t (Exp.var z)] l → False := by
        intro l hl h; have := h 0 (by simp) (by simp at hl; omega); simp [ExpPull.e] at this
      have noOpt : ∀ {l : List (Option Exp)}, [ExpPull.mk w t (Exp.var z)].length = l.length → All2 (fun ep l => ep.e = Exp.opt l) [ExpPull.mk w t (Exp.var z)] l → False := by
        intro l hl h; have := h 0 (by simp) (by simp at hl; omega); simp [ExpPull.e] at this
      constructor
      · intro b' h
        cases h with
        | stepExp_ITER_QUEST_none hl hp | stepExp_ITER_QUEST_some hl hp => exact (noOpt hl hp).elim
        | stepExp_ITER_PLUS hl hp | stepExp_ITER_STAR hl hp | stepExp_ITER_SUP_good hl hp => exact (noList hl hp).elim
        | stepExp_ITER_ctx1 h =>
          obtain ⟨a, b, c⟩ := ih1 _ h
          exact ⟨by simp [idB, hit, a], ⟨hw.1, b⟩, by funext x; simp only [okS, c]⟩
        | stepExp_ITER_ctx2 h => exact (no_stepIter hit h).elim
        | stepExp_ITER_ctx3 hn h =>
          obtain ⟨rfl, he⟩ := one_set (ep' := _) hn; rw [he]
          cases h with
          | stepExppull_ctx1 h => exact ⟨by simp [idB, hit, hb₁], ⟨hw.1.step h, hw.2⟩, rfl⟩
          | stepExppull_ctx2 h => cases h
      · intro h k
        cases h with
        | stepExp_ITER_SUP_bad hl hp => exact (noList hl hp).elim
        | stepExp_ITER_ctx_fail1 h => exact ih2 h k
        | stepExp_ITER_ctx_fail2 h => exact no_stepIter hit h
        | stepExp_ITER_ctx_fail3 hn h =>
          obtain ⟨rfl, -⟩ := one_set (ep' := .mk w t (.var z)) hn
          cases h with
          | stepExppull_ctx_fail2 h => cases h

/-- The element `a` put into an iteration body. -/
theorem idB_inst : ∀ (n : ℕ) {b r a : Exp} {z : Id} {s : Subst}, sizeOf b ≤ n → idB z b = true → wnb Fresh Bi S b → SubstR Fresh (.exp s b r) →
    (∀ e, Last s.exp z e → e = a) → (∃ e, (z, e) ∈ s.exp) →
    (b = .var z ∧ r = a) ∨ ∃ b₁ it w t b₁' it' w' t', b = .iter b₁ it [.mk w t (.var z)] ∧ r = .iter b₁' it' [.mk w' t' a] ∧ itP it' = true ∧
      idB w' b₁' = true ∧ wnb Fresh Bi S b₁' ∧ TNF Fresh Bi S t' ∧ okS b₁' = okS b₁ ∧ (∀ P c, okI P it' c = okI P it c) ∧ neI it' w' = true := by
  intro n
  induction n with
  | zero => intro b _ _ _ _ h; cases b <;> simp at h
  | succ n ih =>
    intro b r a z s hn hb hw h hz hz'
    have hvar : ∀ r, SubstR Fresh (.exp s (.var z) r) → r = a := by
      intro r h
      cases h with
      | exp_VAR_subst _ h => exact hz _ h
      | exp_VAR h => obtain ⟨e, h'⟩ := hz'; exact absurd h' (h _)
    rcases idB_cases hb with rfl | ⟨b₁, it, w, t, rfl, hit, hb₁⟩
    · exact .inl ⟨rfl, hvar _ h⟩
    · right
      simp only [wnb] at hw; simp at hn
      cases h with
      | exp_ITER h₁ h₂ hd hc h₃ h₄ hl h₅ =>
        obtain ⟨w', rfl, rfl⟩ := refreshPulls_one h₂
        obtain ⟨ep, rfl, h₆⟩ := one_all2 hl h₅
        obtain ⟨-, h₁⟩ := refreshIter_inv h₁
        cases h₆ with
        | exppull h₇ h₈ =>
          obtain rfl := hvar _ h₈
          have key := ih (a := .var w') (by omega) hb₁ hw.2 h₃ (fun e he => by
              rcases Last.append he with h | ⟨h, -⟩
              · simpa using h.mem
              · exact absurd (List.mem_singleton.mpr rfl) (h _)) ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
          have hbod : ∀ x, ((b₁ = .var w ∧ x = .var w') ∨ ∃ b₂ it w₁ t b₂' it' w₂ t', b₁ = .iter b₂ it [.mk w₁ t (.var w)] ∧ x = .iter b₂' it' [.mk w₂ t' (.var w')] ∧
              itP it' = true ∧ idB w₂ b₂' = true ∧ wnb Fresh Bi S b₂' ∧ TNF Fresh Bi S t' ∧ okS b₂' = okS b₂ ∧ (∀ P c, okI P it' c = okI P it c) ∧ neI it' w₂ = true) →
              idB w' x = true ∧ wnb Fresh Bi S x ∧ okS x = okS b₁ := by
            rintro x (⟨rfl, rfl⟩ | ⟨b₂, it₂, w₂, t₂, b₂', it₂', w₂', t₂', rfl, rfl, k1, k2, k3, k4, k5, k6, k7⟩)
            · exact ⟨by simp [idB], trivial, rfl⟩
            · exact ⟨by simp [idB, k1, k2], ⟨k4, k3⟩, by funext c; simp only [okS, k5, k6]⟩
          have hbod := hbod _ key
          refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, ?_, hbod.1, hbod.2.1, hw.1.subst h₇, hbod.2.2, ?_, ?_⟩
          · rcases h₁ with ⟨rfl, -, hs⟩ | ⟨y, y', m, rfl, rfl, -⟩
            · cases h₄ with
              | iter_SUP => exact absurd rfl (hs _ _)
              | _ => exact hit
            · unfold itP at hit; split at hit
              all_goals first | (cases hit; done) | skip
              all_goals (rename_i he; cases he)
              cases h₄ with | iter_SUP h => cases h; rfl
          · intro P c
            rcases h₁ with ⟨rfl, -, hs⟩ | ⟨y, y', m, rfl, rfl, -⟩
            · cases h₄ with
              | iter_SUP => exact absurd rfl (hs _ _)
              | _ => rfl
            · unfold itP at hit; split at hit
              all_goals first | (cases hit; done) | skip
              all_goals (rename_i he; cases he)
              cases h₄ with | iter_SUP h => cases h; cases c <;> rfl
          · rcases h₁ with ⟨rfl, -, hs⟩ | ⟨y, y', m, rfl, rfl, -⟩
            · cases h₄ with
              | iter_SUP => exact absurd rfl (hs _ _)
              | _ => rfl
            · cases h₄ with
              | iter_SUP h => simp [iterVars, ExpPull.x] at hd; simpa [neI] using hd

/-- The instance of an iteration body for the element `a` is a pattern, and its shape is the one of `a` or `junk`. -/
theorem inst_ish {b r a : Exp} {z : Id} {s : Subst} (hb : idB z b = true) (hw : wnb Fresh Bi S b) (h : SubstR Fresh (.exp s b r))
    (hz : ∀ e, Last s.exp z e → e = a) (hz' : ∃ e, (z, e) ∈ s.exp) (ha : pt a = true) (hwa : wn Fresh Bi S a) :
    pt r = true ∧ wn Fresh Bi S r ∧ pvs r = pvs a ∧ ∀ η, ish η r = if okS b (ish η a) then ish η a else junk := by
  rcases idB_inst _ le_rfl hb hw h hz hz' with ⟨rfl, rfl⟩ | ⟨b₁, it, w, t, b₁', it', w', t', rfl, rfl, k1, k2, k3, k4, k5, k6, k7⟩
  · exact ⟨ha, hwa, rfl, fun η => by simp [okS]⟩
  · refine ⟨by simp [pt, ptE, k1, k2, ha, k7], ⟨k3, ⟨k4, hwa⟩, trivial⟩, by simp [pvs, pvsE], fun η => ?_⟩
    simp only [ish, ishE, itS, okS, k5, k6]
    split <;> simp_all

theorem AtomE.no (h : AtomE e) : ¬ Holds Fresh Bi (.stepExp S e r) := by intro h'; cases h <;> cases h'

theorem forall₂_same {as : List Exp} : List.Forall₂ Sm as as := List.forall₂_same.mpr fun _ _ => .refl _


theorem okI_star_sup {P : Exp → Bool} (h : l.length = n) : okI P (.sup y (.num (.nat n))) (.list l) = okI P .star (.list l) := by simp [okI, h]

/-- **Steps of patterns.** -/
theorem pt_step (p : Exp) (hp : pt p = true) (hw : wn Fresh Bi S p) : PSt Fresh Bi S p := by
  refine exp_ind (P := fun p => pt p = true → wn Fresh Bi S p → PSt Fresh Bi S p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ p le_rfl hp hp hw
  · intro x _ _; exact ⟨fun _ h => (by cases h), fun h => by cases h⟩
  · intro e _ _ _ _ _ _ ha _ _; exact ⟨fun _ h => (ha.no h).elim, fun h => (ha.no h).elim⟩
  · intro es ih hp hw
    simp only [pt, ptL_iff] at hp; simp only [wn, wnL_iff] at hw
    have ih' := fun e he => ih e he (hp e he) (hw e he)
    constructor
    · intro p' h
      cases h with
      | stepExp_TUP_ctx hn h =>
        obtain ⟨a, b, c, d⟩ := pst_list hp hw ih' hn h
        exact ⟨by simpa only [pt, ptL_iff] using a, by simpa only [wn, wnL_iff] using b, by simpa only [pvs, pvsL_eq] using c,
          fun η => by simp only [ish, ishL_eq]; exact .tup (d η)⟩
    · intro h k η
      cases h with
      | stepExp_TUP_ctx_fail hn h => simp only [ish, ishL_eq, isData]; exact nd_get hn ((ih' _ (List.mem_of_getElem? hn)).2 h k η)
  · intro es ih hp hw
    simp only [pt, ptL_iff] at hp; simp only [wn, wnL_iff] at hw
    have ih' := fun e he => ih e he (hp e he) (hw e he)
    constructor
    · intro p' h
      cases h with
      | stepExp_LIST_ctx hn h =>
        obtain ⟨a, b, c, d⟩ := pst_list hp hw ih' hn h
        exact ⟨by simpa only [pt, ptL_iff] using a, by simpa only [wn, wnL_iff] using b, by simpa only [pvs, pvsL_eq] using c,
          fun η => by simp only [ish, ishL_eq]; exact .list (d η)⟩
    · intro h k η
      cases h with
      | stepExp_LIST_ctx_fail hn h => simp only [ish, ishL_eq, isData]; exact nd_get hn ((ih' _ (List.mem_of_getElem? hn)).2 h k η)
  · intro t m e q ih hp hw
    simp only [pt] at hp; simp only [wn] at hw
    obtain ⟨⟨w1, w2, w3⟩, w4⟩ := hw
    obtain ⟨ih1, ih2⟩ := ih hp w4
    constructor
    · intro p' h
      cases h with
      | stepExp_INJ hx hm hs => exact ⟨hp, ⟨⟨w1, fun h => (by cases h), fun qp h => by cases h; exact w2 rfl _ .refl _ _ _ _ _ hx hm hs⟩, w4⟩, rfl, fun η => .refl _⟩
      | stepExp_INJ_ctx1 h => exact ⟨hp, ⟨⟨w1.step h, fun h' => (w2 h').step h, w3⟩, w4⟩, rfl, fun η => .refl _⟩
      | stepExp_INJ_ctx2 h =>
        obtain ⟨a, b, c, d⟩ := ih1 _ h
        exact ⟨a, ⟨⟨w1, w2, w3⟩, b⟩, c, fun η => by simp only [ish]; exact (d η).inj⟩
      | stepExp_INJ_ctx3 h => exact ⟨hp, ⟨⟨w1, fun h => (by cases h), fun qp h' => by cases h'; exact (w3 _ rfl).step h⟩, w4⟩, rfl, fun η => .refl _⟩
    · intro h k η
      cases h with
      | stepExp_INJ_ctx_fail2 h => simp only [ish, isData]; exact ih2 h k η
      | stepExp_INJ_ctx_fail3 h => exact (w3 _ rfl k _ .refl h).elim
  · intro e ih hp hw
    obtain ⟨ih1, ih2⟩ := ih (by simpa [pt] using hp) (by simpa [wn] using hw)
    constructor
    · intro p' h
      cases h with
      | stepExp_OPT_ctx h =>
        obtain ⟨a, b, c, d⟩ := ih1 _ h
        exact ⟨a, b, c, fun η => by simp only [ish]; exact (d η).some⟩
    · intro h k η
      cases h with
      | stepExp_OPT_ctx_fail h => simp only [ish, isData]; exact ih2 h k η
  · intro t fs ih hp hw
    simp only [pt, ptF_iff] at hp; simp only [wn, wnF_iff] at hw
    obtain ⟨⟨w1, w2⟩, w3⟩ := hw
    constructor
    · intro p' h
      cases h with
      | @stepExp_STR _ _ _ _ qps hx hl hl' ha hne hs =>
        have hz : ∀ f ∈ List.zipWith (fun (ef : ExpField) qp => ExpField.mk ef.a ef.e (some (ef.qp.getD qp))) fs qps,
            ∃ i, ∃ (h₁ : i < fs.length) (h₂ : i < qps.length), f = .mk fs[i].a fs[i].e (some (fs[i].qp.getD qps[i])) := by
          intro f hf; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf; simp at hi; exact ⟨i, by omega, by omega, by simp⟩
        refine ⟨?_, ⟨⟨w1, fun _ => w2 hne⟩, ?_⟩, ?_, fun η => ?_⟩
        · simp only [pt, ptF_iff]; intro f hf; obtain ⟨i, h₁, h₂, rfl⟩ := hz f hf; exact (show pt fs[i].e = true from hp _ (List.getElem_mem h₁))
        · rw [wnF_iff]; intro f hf; obtain ⟨i, h₁, h₂, rfl⟩ := hz f hf
          refine ⟨fun qp h => ?_, (w3 _ (List.getElem_mem h₁)).2⟩
          have h : fs[i].qp.getD qps[i] = qp := by simpa [ExpField.qp] using h
          subst h
          cases hq : fs[i].qp with
          | none => rw [Option.getD_none]; exact w2 hne _ .refl _ hx _ (List.getElem_mem (by omega)) _ _ (hs i h₁ (by omega) h₂)
          | some q => rw [Option.getD_some]; exact (w3 _ (List.getElem_mem h₁)).1 _ hq
        · simp only [pvs, pvsF_eq, List.flatMap_def]
          refine congrArg _ (List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_)
          simp [ExpField.e]
        · simp only [ish, ishF_eq]
          refine .inl (congrArg _ (List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_))
          simp [ishFd, ExpField.a, ExpField.e]
      | stepExp_STR_ctx1 h => exact ⟨by simpa only [pt, ptF_iff] using hp, ⟨⟨w1.step h, fun h' => (w2 h').step h⟩, wnF_iff.mpr w3⟩, rfl, fun η => .refl _⟩
      | @stepExp_STR_ctx2 _ ef _ ef' _ n hn h =>
        have hm := List.mem_of_getElem? hn
        have key : pt ef'.e = true ∧ ((∀ qp, ef'.qp = some qp → QNF Fresh Bi S qp) ∧ wn Fresh Bi S ef'.e) ∧ pvs ef'.e = pvs ef.e ∧ ef'.a = ef.a ∧ (∀ η, Sm (ish η ef'.e) (ish η ef.e)) ∧ (ef'.qp = none → ef.qp = none) := by
          have h1 := ih _ hm (hp _ hm) (w3 _ hm).2
          have h2 := (w3 _ hm).1
          have h3 := hp _ hm; have h4 := (w3 _ hm).2
          cases h with
          | stepExpfield_ctx1 h => obtain ⟨a, b, c, d⟩ := h1.1 _ h; exact ⟨a, ⟨h2, b⟩, c, rfl, d, id⟩
          | stepExpfield_ctx2 h => exact ⟨h3, ⟨fun qp h' => by cases h'; exact (h2 _ rfl).step h, h4⟩, rfl, rfl, fun η => .refl _, fun h => by cases h⟩
        obtain ⟨a, b, c, d, e, g⟩ := key
        refine ⟨?_, ⟨⟨w1, fun ⟨f, hf, hn'⟩ => w2 ((List.mem_or_eq_of_mem_set hf).elim (fun hf => ⟨f, hf, hn'⟩) fun he => ⟨ef, hm, g (he ▸ hn')⟩)⟩, ?_⟩, ?_, fun η => ?_⟩
        · simp only [pt, ptF_iff]; intro f hf
          rcases List.mem_or_eq_of_mem_set hf with hf | rfl; exacts [hp f hf, a]
        · rw [wnF_iff]; intro f hf
          rcases List.mem_or_eq_of_mem_set hf with hf | rfl; exacts [w3 f hf, b]
        · simp only [pvs, pvsF_eq, List.flatMap_def]; rw [map_set_eq (fun f : ExpField => pvs f.e) hn c]
        · simp only [ish, ishF_eq]
          refine .str (List.forall₂_iff_get.mpr ⟨by simp, fun i h₁ h₂ => ?_⟩)
          simp only [List.length_map, List.length_set] at h₁ h₂
          simp only [List.get_eq_getElem, List.getElem_map, List.getElem_set]
          split
          · rename_i hi; subst hi; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hn
            exact ⟨d, rfl, e η⟩
          · exact ⟨rfl, rfl, .refl _⟩
    · intro h k η
      cases h with
      | stepExp_STR_ctx_fail2 hn h =>
        have hm := List.mem_of_getElem? hn
        cases h with
        | stepExpfield_ctx_fail1 h =>
          simp only [ish, ishF_eq, isData]
          exact isDataF_false.mpr ⟨_, List.mem_map_of_mem hm, (ih _ hm (hp _ hm) (w3 _ hm).2).2 h k η⟩
        | stepExpfield_ctx_fail2 h => exact ((w3 _ hm).1 _ rfl k _ .refl h).elim
  · intro ps q ihp ihq hp hw
    simp only [pt, Bool.and_eq_true, ptL_iff] at hp
    simp only [wn, wnL_iff] at hw
    have ih' := fun e he => ihp e he (hp.1 e he) (hw.1 e he)
    obtain ⟨q1, q2⟩ := ihq hp.2 hw.2
    constructor
    · intro p' h
      cases h with
      | stepExp_CAT_list =>
        rename_i es₂
        have h2 := hp.2; have h3 := hw.2
        simp only [pt, ptL_iff] at h2; simp only [wn, wnL_iff] at h3
        refine ⟨?_, ?_, ?_, fun η => ?_⟩
        · simp only [pt, ptL_iff, List.mem_append]; rintro e (h | h); exacts [hp.1 e h, h2 e h]
        · simp only [wn, wnL_iff, List.mem_append]; rintro e (h | h); exacts [hw.1 e h, h3 e h]
        · simp [pvs, pvsL_eq]
        · exact .inl (by simp [ish, ishL_eq, catS])
      | stepExp_CAT_ctx1 h =>
        cases h with
        | stepExp_LIST_ctx hn h =>
          obtain ⟨a, b, c, d⟩ := pst_list hp.1 hw.1 ih' hn h
          refine ⟨by simp only [pt, Bool.and_eq_true, ptL_iff]; exact ⟨a, hp.2⟩, ⟨by simpa only [wn, wnL_iff] using b, hw.2⟩, ?_, fun η => ?_⟩
          · simp only [pvs, pvsL_eq, c]
          · simp only [ish, ishL_eq]; exact (Sm.list (d η)).cat (.refl _)
      | stepExp_CAT_ctx2 h =>
        obtain ⟨a, b, c, d⟩ := q1 _ h
        refine ⟨by simp only [pt, Bool.and_eq_true, ptL_iff]; exact ⟨hp.1, a⟩, ⟨by simpa only [wn, wnL_iff] using hw.1, b⟩, ?_, fun η => ?_⟩
        · simp only [pvs, c]
        · simp only [ish, ishL_eq]; exact Sm.cat (.refl _) (d η)
    · intro h k η
      cases h with
      | stepExp_CAT_ctx_fail1 h =>
        cases h with
        | stepExp_LIST_ctx_fail hn h =>
          simp only [ish, ishL_eq]
          exact catS_nd (.inl (by simp only [isData]; exact nd_get hn ((ih' _ (List.mem_of_getElem? hn)).2 h k η)))
      | stepExp_CAT_ctx_fail2 h => simp only [ish]; exact catS_nd (.inr (q2 h k η))
  · intro b it z t q ihq hp hw
    simp only [pt, ptE, Bool.and_eq_true] at hp
    obtain ⟨hit, ⟨hb, hne⟩, hq⟩ := hp
    obtain ⟨wb, ⟨wt, wq⟩, -⟩ := hw
    obtain ⟨q1, q2⟩ := ihq hq wq
    obtain ⟨b1, b2⟩ := idB_step _ le_rfl hb wb
    constructor
    · intro p' h
      cases h with
      | stepExp_ITER_QUEST_none hl hp ht =>
        obtain ⟨o, rfl, he⟩ := one_all2 hl hp
        simp only [ExpPull.e] at he; subst he
        cases o with
        | some => simp [transposeOpt] at ht
        | none => exact ⟨rfl, trivial, by simp [pvs, pvsE], fun η => .inl (by simp [ish, ishE, itS, okI])⟩
      | stepExp_ITER_QUEST_some hl hp ht hs =>
        obtain ⟨o, rfl, he⟩ := one_all2 hl hp
        simp only [ExpPull.e] at he; subst he
        cases o with
        | none => simp [transposeOpt] at ht
        | some d =>
          simp [transposeOpt] at ht; subst ht
          simp only [pt] at hq; simp only [wn] at wq
          obtain ⟨a, a', c, k⟩ := inst_ish hb wb hs (fun e h => by simpa [ExpPull.x] using h.mem) ⟨d, by simp [ExpPull.x]⟩ hq wq
          refine ⟨a, a', by simp [pvs, pvsE, c], fun η => ?_⟩
          simp only [ish, ishE, itS, okI, k]
          by_cases hc : okS b (ish η d) = true
          · simp [hc, Sm]
          · simp [hc, Sm, isData, junk]
      | stepExp_ITER_PLUS => simp [itP] at hit
      | stepExp_ITER_STAR hl hp h₀ hn _ hyp =>
        obtain ⟨l, rfl, he⟩ := one_all2 hl hp
        simp only [ExpPull.e] at he; subst he
        simp at h₀; subst h₀
        have hq' := hq
        simp only [pt] at hq'
        refine ⟨by simp [pt, ptE, itP, hb, hq', neI]; simpa [ExpPull.x] using hyp, ⟨wb, ⟨wt, wq⟩, trivial⟩, by simp [pvs, pvsE], fun η => .inl ?_⟩
        simp only [ish, ishE, itS, ishL_eq]
        rw [okI_star_sup (by simpa using hn)]
      | stepExp_ITER_SUP_good hl hp ht hr hs =>
        obtain ⟨l, rfl, he⟩ := one_all2 hl hp
        simp only [ExpPull.e] at he; subst he
        obtain ⟨hln, hcl, hcs⟩ := transpose_one ht
        rename_i res
        simp only [pt, ptL_iff] at hq; simp only [wn, wnL_iff] at wq
        have key : ∀ i (h₁ : i < res.length) (h₂ : i < l.length), pt res[i] = true ∧ wn Fresh Bi S res[i] ∧ pvs res[i] = pvs l[i] ∧
            ∀ η, ish η res[i] = if okS b (ish η l[i]) then ish η l[i] else junk := by
          intro i h₁ h₂
          have h3 := hs i (by omega) h₁
          rw [hcs i (by omega) h₂] at h3
          simp only [neI, bne_iff_ne, ne_eq] at hne
          refine inst_ish hb wb h3 (fun e h => ?_) ⟨l[i], by simp [ExpPull.x]⟩ (hq _ (List.getElem_mem h₂)) (wq _ (List.getElem_mem h₂))
          have := h.mem; simp [ExpPull.x, Ne.symm hne] at this; exact this
        refine ⟨?_, ?_, ?_, fun η => ?_⟩
        · simp only [pt, ptL_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i hi (by omega)).1
        · simp only [wn, wnL_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i hi (by omega)).2.1
        · simp only [pvs, pvsL_eq, pvsE, List.flatMap_def, List.append_nil]
          refine congrArg _ (List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_)
          simp only [List.length_map] at h₁ h₂
          simp only [List.getElem_map]; exact (key i h₁ h₂).2.2.1
        · simp only [ish, ishE, itS, ishL_eq, okI, List.length_map, hln, beq_self_eq_true, Bool.true_and]
          split
          · rename_i hall
            refine .inl (congrArg _ (List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_))
            simp only [List.length_map] at h₁ h₂
            simp only [List.getElem_map]
            rw [(key i h₁ h₂).2.2.2 η, if_pos]
            exact List.all_eq_true.mp hall _ (List.mem_map_of_mem (List.getElem_mem _))
          · rename_i hall
            refine .inr ⟨?_, rfl⟩
            simp only [List.all_eq_true, not_forall] at hall
            obtain ⟨c, hc, hc'⟩ := hall
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
            simp only [isData]
            exact isDataL_false.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem (l := res) (n := i) (by omega)), by
              rw [(key i (by omega) hi).2.2.2 η, if_neg hc']; rfl⟩
      | stepExp_ITER_ctx1 h =>
        obtain ⟨a, b, c⟩ := b1 _ h
        exact ⟨by simp [pt, ptE, hit, a, hq, hne], ⟨b, ⟨wt, wq⟩, trivial⟩, by simp [pvs, pvsE], fun η => .inl (by simp only [ish, itS, c])⟩
      | stepExp_ITER_ctx2 h => exact (no_stepIter hit h).elim
      | stepExp_ITER_ctx3 hn h =>
        obtain ⟨rfl, he⟩ := one_set (ep' := _) hn; rw [he]
        cases h with
        | stepExppull_ctx1 h => exact ⟨by simp [pt, ptE, hit, hb, hq, hne], ⟨wb, ⟨wt.step h, wq⟩, trivial⟩, by simp [pvs, pvsE], fun η => .refl _⟩
        | stepExppull_ctx2 h =>
          obtain ⟨a, b, c, d⟩ := q1 _ h
          exact ⟨by simp [pt, ptE, hit, hb, a, hne], ⟨wb, ⟨wt, b⟩, trivial⟩, by simpa [pvs, pvsE] using c, fun η => by simp only [ish, ishE]; exact (d η).it⟩
    · intro h k η
      cases h with
      | stepExp_ITER_SUP_bad hl hp hb' hn =>
        obtain ⟨l, rfl, he⟩ := one_all2 hl hp
        simp only [ExpPull.e] at he; subst he
        simp at hb'; subst hb'
        simp [ish, ishE, itS, ishL_eq, okI, hn, junk, isData]
      | stepExp_ITER_ctx_fail1 h => exact (b2 h k).elim
      | stepExp_ITER_ctx_fail2 h => exact (no_stepIter hit h).elim
      | stepExp_ITER_ctx_fail3 hn h =>
        obtain ⟨rfl, -⟩ := one_set (ep' := .mk z t q) hn
        cases h with
        | stepExppull_ctx_fail2 h => simp only [ish, ishE]; exact itS_nd (q2 h k η)

/-! ## Substitution -/

/-- The shapes `η` of the variables before the substitution `s`, `η'` after it. -/
def Ex (s : Subst) (η' η : Id → Exp) : Prop :=
  (∀ x a, (x, a) ∈ s.exp → η x = ish η' a) ∧ ∀ x, (∀ a, (x, a) ∉ s.exp) → η x = η' x

/-- The variables of `p'` are variables of `p`, or of the values that `s` puts in; without such values they are the same. -/
def VSub (s : Subst) (vs vs' : List Id) : Prop :=
  ((∀ x ∈ vs, ∀ a, (x, a) ∉ s.exp) → vs' = vs) ∧ ∀ x ∈ vs', (x ∈ vs ∧ ∀ a, (x, a) ∉ s.exp) ∨ ∃ z a, (z, a) ∈ s.exp ∧ z ∈ vs ∧ x ∈ pvs a

theorem VSub.app (h : VSub s a a') (h' : VSub s b b') : VSub s (a ++ b) (a' ++ b') := by
  refine ⟨fun hd => by rw [h.1 fun x hx => hd x (List.mem_append_left _ hx), h'.1 fun x hx => hd x (List.mem_append_right _ hx)], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases h.2 x hx with ⟨h1, h2⟩ | ⟨z, c, h1, h2, h3⟩
    exacts [.inl ⟨List.mem_append_left _ h1, h2⟩, .inr ⟨z, c, h1, List.mem_append_left _ h2, h3⟩]
  · rcases h'.2 x hx with ⟨h1, h2⟩ | ⟨z, c, h1, h2, h3⟩
    exacts [.inl ⟨List.mem_append_right _ h1, h2⟩, .inr ⟨z, c, h1, List.mem_append_right _ h2, h3⟩]

theorem VSub.nil : VSub s [] [] := ⟨fun _ => rfl, by intro x h; simp at h⟩

theorem VSub.flat {α : Type} {f : α → List Id} : ∀ {l l' : List α}, l.length = l'.length → (∀ i (h₁ : i < l.length) (h₂ : i < l'.length), VSub s (f l[i]) (f l'[i])) →
    VSub s (l.flatMap f) (l'.flatMap f)
  | [], [], _, _ => .nil
  | a :: l, b :: l', hl, h => by
    simp only [List.flatMap_cons]
    exact (h 0 (by simp) (by simp)).app (VSub.flat (by simpa using hl) fun i h₁ h₂ => h (i + 1) (by simp; omega) (by simp; omega))

/-- What a substitution of matched values does to a pattern. -/
def PSu (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (s : Subst) (p p' : Exp) : Prop :=
  pt p' = true ∧ wn Fresh Bi S p' ∧ VSub s (pvs p) (pvs p') ∧ ∀ η' η, Ex s η' η → ish η' p' = ish η p

theorem qnf_opt {q q' : Option QuantPrems} (ho : q.isSome = q'.isSome) (h : OptR (fun a b => SubstR Fresh (.quantprems s a b)) q q')
    (hq : ∀ qp, q = some qp → QNF Fresh Bi S qp) : ∀ qp, q' = some qp → QNF Fresh Bi S qp := by
  rintro qp rfl
  obtain ⟨q₀, rfl⟩ := Option.isSome_iff_exists.mp (ho.trans rfl)
  exact (hq _ rfl).subst (h _ _ rfl rfl)

theorem iter_sub {s s₁ : Subst} {it it₁ it₂ : Iter} (hit : itP it = true)
    (h₁ : (it₁ = it ∧ s₁ = {} ∧ ∀ y n, it ≠ .sup y n) ∨ ∃ y y' n, it = .sup y n ∧ it₁ = .sup y' n ∧ s₁ = { exp := [(y, .var y')] })
    (hd : (iterVars it₁ [.mk w t q]).Nodup) (h₄ : SubstR Fresh (.iter s it₁ it₂)) :
    itP it₂ = true ∧ neI it₂ w = true ∧ ∀ P c, okI P it₂ c = okI P it c := by
  rcases h₁ with ⟨rfl, -, hs⟩ | ⟨y, y', m, rfl, rfl, -⟩
  · cases h₄ with
    | iter_SUP => exact absurd rfl (hs _ _)
    | _ => exact ⟨hit, rfl, fun _ _ => rfl⟩
  · unfold itP at hit; split at hit
    all_goals first | (cases hit; done) | skip
    all_goals (rename_i he; cases he)
    cases h₄ with
    | iter_SUP h =>
      cases h
      simp [iterVars, ExpPull.x] at hd
      exact ⟨rfl, by simpa [neI] using hd, fun P c => by cases c <;> rfl⟩

theorem pt_subst {s : Subst} (hst : s.typ = []) (hs : ∀ x a, (x, a) ∈ s.exp → core a = true ∧ wn Fresh Bi S a) (p : Exp) (hp : pt p = true) (hw : wn Fresh Bi S p) :
    ∀ {p'}, SubstR Fresh (.exp s p p') → PSu Fresh Bi S s p p' := by
  refine exp_ind (P := fun p => pt p = true → wn Fresh Bi S p → ∀ {p'}, SubstR Fresh (.exp s p p') → PSu Fresh Bi S s p p') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ p le_rfl hp hp hw
  · intro x _ _ p' h
    cases h with
    | exp_VAR_subst h _ =>
      obtain ⟨h1, h2⟩ := hs _ _ h
      exact ⟨core_pt h1, h2, ⟨fun hd => absurd h (hd x (by simp [pvs]) _), fun y hy => .inr ⟨x, p', h, by simp [pvs], hy⟩⟩, fun η' η he => (he.1 _ _ h).symm⟩
    | exp_VAR h =>
      exact ⟨rfl, trivial, ⟨fun _ => rfl, fun y hy => .inl ⟨hy, by simp [pvs] at hy; subst hy; exact h⟩⟩, fun η' η he => (he.2 _ h).symm⟩
  · intro e _ _ _ _ _ _ ha _ _ p' h
    cases ha with
    | num => cases h; exact ⟨rfl, trivial, .nil, fun _ _ _ => rfl⟩
    | bool => cases h; exact ⟨rfl, trivial, .nil, fun _ _ _ => rfl⟩
    | text => cases h; exact ⟨rfl, trivial, .nil, fun _ _ _ => rfl⟩
    | none =>
      cases h with
      | exp_OPT ho h =>
        clear h; rename_i eo'
        cases eo' with
        | none => exact ⟨rfl, trivial, .nil, fun _ _ _ => rfl⟩
        | some => simp at ho
  · intro es ih hp hw p' h
    simp only [pt, ptL_iff] at hp; simp only [wn, wnL_iff] at hw
    cases h with
    | exp_TUP hl h =>
      rename_i es'
      have key : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), PSu Fresh Bi S s es[i] es'[i] := fun i h₁ h₂ =>
        ih _ (List.getElem_mem h₁) (hp _ (List.getElem_mem h₁)) (hw _ (List.getElem_mem h₁)) (h i h₁ h₂)
      refine ⟨?_, ?_, by simp only [pvs, pvsL_eq]; exact .flat hl fun i h₁ h₂ => (key i h₁ h₂).2.2.1, fun η' η he => ?_⟩
      · simp only [pt, ptL_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i (by omega) hi).1
      · simp only [wn, wnL_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i (by omega) hi).2.1
      · simp only [ish, ishL_eq]
        exact congrArg _ (List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simp at h₁ h₂; simpa using (key i h₂ h₁).2.2.2 η' η he)
  · intro es ih hp hw p' h
    simp only [pt, ptL_iff] at hp; simp only [wn, wnL_iff] at hw
    cases h with
    | exp_LIST hl h =>
      rename_i es'
      have key : ∀ i (h₁ : i < es.length) (h₂ : i < es'.length), PSu Fresh Bi S s es[i] es'[i] := fun i h₁ h₂ =>
        ih _ (List.getElem_mem h₁) (hp _ (List.getElem_mem h₁)) (hw _ (List.getElem_mem h₁)) (h i h₁ h₂)
      refine ⟨?_, ?_, by simp only [pvs, pvsL_eq]; exact .flat hl fun i h₁ h₂ => (key i h₁ h₂).2.2.1, fun η' η he => ?_⟩
      · simp only [pt, ptL_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i (by omega) hi).1
      · simp only [wn, wnL_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i (by omega) hi).2.1
      · simp only [ish, ishL_eq]
        exact congrArg _ (List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simp at h₁ h₂; simpa using (key i h₂ h₁).2.2.2 η' η he)
  · intro t m e q ih hp hw p' h
    obtain ⟨⟨w1, w2, w3⟩, w4⟩ := hw
    cases h with
    | exp_INJ h₁ h₂ ho h₃ =>
      obtain ⟨a, b, c, d⟩ := ih hp w4 h₂
      exact ⟨a, ⟨⟨w1.subst h₁, fun h => (w2 (by cases q <;> simp_all)).subst hst h₁, qnf_opt ho h₃ w3⟩, b⟩, c, fun η' η he => by simp only [ish]; rw [d η' η he]⟩
  · intro e ih hp hw p' h
    cases h with
    | exp_OPT ho h =>
      rename_i eo'
      cases eo' with
      | none => simp at ho
      | some e' =>
        obtain ⟨a, b, c, d⟩ := ih (by simpa [pt] using hp) (by simpa [wn] using hw) (h _ _ rfl rfl)
        exact ⟨a, b, c, fun η' η he => by simp only [ish]; rw [d η' η he]⟩
  · intro t fs ih hp hw p' h
    simp only [pt, ptF_iff] at hp; simp only [wn, wnF_iff] at hw
    obtain ⟨⟨w1, w2⟩, w3⟩ := hw
    cases h with
    | exp_STR h₁ hl h =>
      rename_i _ fs'
      have key : ∀ i (h₁ : i < fs.length) (h₂ : i < fs'.length), PSu Fresh Bi S s fs[i].e fs'[i].e ∧ fs'[i].a = fs[i].a ∧ (∀ qp, fs'[i].qp = some qp → QNF Fresh Bi S qp) ∧ (fs'[i].qp = none → fs[i].qp = none) := by
        intro i h₁ h₂
        have h3 := h i h₁ h₂
        have h4 : ∀ {q}, SubstR Fresh (.exp s fs[i].e q) → PSu Fresh Bi S s fs[i].e q := ih _ (List.getElem_mem h₁) (hp _ (List.getElem_mem h₁)) (w3 _ (List.getElem_mem h₁)).2
        have h5 := (w3 _ (List.getElem_mem h₁)).1
        generalize fs[i] = f at h3 h4 h5 ⊢; generalize fs'[i] = f' at h3 ⊢
        cases h3 with
        | expfield h ho h' => exact ⟨h4 h, rfl, qnf_opt ho h' h5, fun hn => by simp only [ExpField.qp] at hn ⊢; subst hn; simpa using ho⟩
      refine ⟨?_, ⟨⟨w1.subst h₁, fun ⟨f, hf, hn⟩ => (w2 (by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        exact ⟨_, List.getElem_mem (by omega), (key i (by omega) hi).2.2.2 hn⟩)).subst hst h₁⟩, ?_⟩, by simp only [pvs, pvsF_eq]; exact .flat hl fun i h₁ h₂ => (key i h₁ h₂).1.2.2.1, fun η' η he => ?_⟩
      · simp only [pt, ptF_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i (by omega) hi).1.1
      · rw [wnF_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact ⟨(key i (by omega) hi).2.2.1, (key i (by omega) hi).1.2.1⟩
      · simp only [ish, ishF_eq]
        refine congrArg _ (List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_)
        simp only [List.length_map] at h₁ h₂
        simp only [List.getElem_map, ishFd]; rw [(key i h₂ h₁).1.2.2.2 η' η he, (key i h₂ h₁).2.1]
  · intro ps q ihp ihq hp hw p' h
    simp only [pt, Bool.and_eq_true, ptL_iff] at hp
    simp only [wn, wnL_iff] at hw
    cases h with
    | exp_CAT h h' =>
      obtain ⟨a, b, c, d⟩ := ihq hp.2 hw.2 h'
      cases h with
      | exp_LIST hl h =>
        rename_i es'
        have key : ∀ i (h₁ : i < ps.length) (h₂ : i < es'.length), PSu Fresh Bi S s ps[i] es'[i] := fun i h₁ h₂ =>
          ihp _ (List.getElem_mem h₁) (hp.1 _ (List.getElem_mem h₁)) (hw.1 _ (List.getElem_mem h₁)) (h i h₁ h₂)
        refine ⟨?_, ⟨?_, b⟩, by simp only [pvs, pvsL_eq]; exact (VSub.flat hl fun i h₁ h₂ => (key i h₁ h₂).2.2.1).app c, fun η' η he => ?_⟩
        · simp only [pt, Bool.and_eq_true, ptL_iff]; refine ⟨?_, a⟩; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i (by omega) hi).1
        · simp only [wn, wnL_iff]; intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (key i (by omega) hi).2.1
        · simp only [ish, ishL_eq]; rw [d η' η he]
          exact congrArg (catS · _) (congrArg _ (List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simp at h₁ h₂; simpa using (key i h₂ h₁).2.2.2 η' η he))
  · intro b it z t q ihq hp hw p' h
    simp only [pt, ptE, Bool.and_eq_true] at hp
    obtain ⟨hit, ⟨hb, hne⟩, hq⟩ := hp
    obtain ⟨wb, ⟨wt, wq⟩, -⟩ := hw
    cases h with
    | exp_ITER h₁ h₂ hd hc h₃ h₄ hl h₅ =>
      obtain ⟨w', rfl, rfl⟩ := refreshPulls_one h₂
      obtain ⟨ep, rfl, h₆⟩ := one_all2 hl h₅
      obtain ⟨-, h₁⟩ := refreshIter_inv h₁
      cases h₆ with
      | exppull h₇ h₈ =>
        obtain ⟨a, b', c, d⟩ := ihq hq wq h₈
        have key := idB_inst (a := .var w') _ le_rfl hb wb h₃ (fun e he => by
          rcases Last.append he with h | ⟨h, -⟩
          · simpa using h.mem
          · exact absurd (List.mem_singleton.mpr rfl) (h _)) ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
        have hbod : ∀ x, ((b = .var z ∧ x = .var w') ∨ ∃ b₂ it w₁ t b₂' it' w₂ t', b = .iter b₂ it [.mk w₁ t (.var z)] ∧ x = .iter b₂' it' [.mk w₂ t' (.var w')] ∧
            itP it' = true ∧ idB w₂ b₂' = true ∧ wnb Fresh Bi S b₂' ∧ TNF Fresh Bi S t' ∧ okS b₂' = okS b₂ ∧ (∀ P c, okI P it' c = okI P it c) ∧ neI it' w₂ = true) →
            idB w' x = true ∧ wnb Fresh Bi S x ∧ okS x = okS b := by
          rintro x (⟨rfl, rfl⟩ | ⟨b₂, it₂, w₂, t₂, b₂', it₂', w₂', t₂', rfl, rfl, k1, k2, k3, k4, k5, k6, -⟩)
          · exact ⟨by simp [idB], trivial, rfl⟩
          · exact ⟨by simp [idB, k1, k2], ⟨k4, k3⟩, by funext c; simp only [okS, k5, k6]⟩
        obtain ⟨hb1, hb2, hb3⟩ := hbod _ key
        obtain ⟨i1, i2, i3⟩ := iter_sub hit h₁ hd h₄
        refine ⟨by simp [pt, ptE, i1, i2, hb1, a], ⟨hb2, ⟨wt.subst h₇, b'⟩, trivial⟩, by simpa [pvs, pvsE] using c, fun η' η he => ?_⟩
        show itS _ _ (ish η' _) = itS _ _ (ish η q)
        rw [d η' η he]; exact itS_congr hb3 i3

end

end RuleTr
