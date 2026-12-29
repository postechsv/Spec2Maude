import Spec2MaudeLean.FunMa

/-!
# Every result of a call comes from its clause (step H7 of `PLAN.md`)

For a definition with one clause without premises, whose body is `flat`: if a call on value
arguments reduces to `v`, then the patterns of the clause match the arguments for some values `η` of
the variables, and `v` is a denotation of the body under `η` (`call_sound`). `Gd Q` is the invariant
of the reduction of the `MATCH`; `Dead`: a `MATCH` that has used up its clauses never gives a value.
-/

namespace RuleTr

set_option linter.unusedSectionVars false

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

mutual
/-- A `MATCH` whose clauses only lead to further such `MATCH`es. -/
inductive Dead : Exp → Prop
  | mk {as : List Arg} {cls : List Clause} (h : ∀ c ∈ cls, DeadC c) : Dead (.match_ as cls)
inductive DeadC : Clause → Prop
  | mk {qs : List Param} {ps : List Arg} {e : Exp} {prs : List Prem} (h : Dead e) : DeadC (.mk qs ps (.mk e prs))
end

theorem dead_iff {as : List Arg} {cls : List Clause} : Dead (.match_ as cls) ↔ ∀ c ∈ cls, DeadC c :=
  ⟨fun h => by cases h with | mk h => exact h, .mk⟩

theorem Dead.inv (h : Dead e) : ∃ as cls, e = .match_ as cls ∧ ∀ c ∈ cls, DeadC c := by
  cases h with | mk h => exact ⟨_, _, rfl, h⟩

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

def DeadS : SJ → Prop
  | .exp _ e e' => Dead e → Dead e'
  | .clause _ c c' => DeadC c → DeadC c'
  | .expprems _ (.mk e _) (.mk e' _) => Dead e → Dead e'
  | _ => True

theorem dead_substS {j : SJ} (h : SubstR Fresh j) : DeadS j := by
  induction h
  case exp_MATCH hl _ _ ih =>
    intro hd; rw [dead_iff] at hd ⊢
    intro c hc; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ih i (hl ▸ hi) hi (hd _ (List.getElem_mem _))
  case clause epr epr' _ _ _ _ _ _ _ _ _ _ ih =>
    rintro ⟨hd⟩
    obtain ⟨e', prs'⟩ := epr'
    exact ⟨ih hd⟩
  case expprems ih _ => exact ih
  all_goals first
    | trivial
    | (simp only [DeadS]; done)
    | (intro hd; obtain ⟨_, _, h, _⟩ := hd.inv; simp at h; done)

def DeadJ : J → Prop
  | .stepExp _ e (some e') => Dead e → Dead e'
  | .stepClause _ c (some c') => DeadC c → DeadC c'
  | _ => True

theorem expprems_dead {s : Subst} (h : SubstR Fresh (.expprems s (.mk e prs) epr')) (hd : Dead e) (qs ps) : DeadC (.mk qs ps epr') := by
  obtain ⟨e', prs'⟩ := epr'; exact ⟨dead_substS h hd⟩

theorem dead_stepJ {j : J} (h : Holds Fresh Bi j) : DeadJ j := by
  induction h
  case stepExp_MATCH_match h₂ _ =>
    intro hd; rw [dead_iff] at hd ⊢
    obtain ⟨hd'⟩ := hd _ (.head _)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact expprems_dead h₂ hd' _ _
    · exact ⟨dead_iff.mpr fun c hc => hd c (.tail _ hc)⟩
  case stepExp_MATCH_match_fail => intro hd; rw [dead_iff] at hd ⊢; exact fun c hc => hd c (.tail _ hc)
  case stepExp_MATCH_guess h₃ _ _ _ _ _ _ _ _ _ _ =>
    intro hd; rw [dead_iff] at hd ⊢
    obtain ⟨hd'⟩ := hd _ (.head _)
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact expprems_dead h₃ hd' _ _
    · simp at hc
  case stepExp_MATCH_true =>
    intro hd; rw [dead_iff] at hd
    obtain ⟨hd'⟩ := hd _ (.head _)
    exact hd'
  case stepExp_MATCH_false => intro hd; rw [dead_iff] at hd ⊢; exact fun c hc => hd c (.tail _ hc)
  case stepExp_MATCH_ctx1 => intro hd; rw [dead_iff] at hd ⊢; exact hd
  case stepExp_MATCH_ctx2 hn _ ih =>
    intro hd; rw [dead_iff] at hd ⊢
    intro c hc
    rcases List.mem_or_eq_of_mem_set hc with hc | rfl
    exacts [hd c hc, ih (hd _ (List.mem_of_getElem? hn))]
  case stepClause_CLAUSE_ctx1 | stepClause_CLAUSE_ctx2 =>
    rintro ⟨hd'⟩; exact ⟨hd'⟩
  case stepClause_CLAUSE_ctx4 h₂ _ => rintro ⟨hd'⟩; exact ⟨dead_substS h₂ hd'⟩
  all_goals first
    | trivial
    | (simp only [DeadJ]; done)
    | (intro hd; obtain ⟨_, _, h, _⟩ := hd.inv; simp at h; done)

/-! ## Matching arguments -/

def toA (m : ExpMatch) : ArgMatch := (.exp m.1, .exp m.2)

def MatA (Fresh : Id → Prop) (Bi : Builtins) : J → Prop
  | .stepArgmatchPlain _ ams (some ams') => ∀ V ems, ams = ems.map toA → PP V ems → ∃ ems', ams' = ems'.map toA ∧
      PP V ems' ∧ (ems'.flatMap fun p => evars p.2) = (ems.flatMap fun p => evars p.2) ∧ ∀ η, Mat η ems' → Mat η ems
  | .stepArgmatch S qs ams s qs' (some ams') => ∀ V ems, ams = ems.map toA → ExpPs qs → PP V ems →
      ∃ ems', ams' = ems'.map toA ∧ Dec Fresh Bi S V qs ems s qs' ems'
  | _ => True

theorem toA_single {ems : List ExpMatch} (h : [(a, b)] = ems.map toA) : ∃ e e', ems = [(e, e')] ∧ a = .exp e ∧ b = .exp e' := by
  match ems, h with
  | [(e, e')], h => simp [toA] at h; exact ⟨e, e', rfl, h.1, h.2⟩

theorem mat_argJ {j : J} (h : Holds Fresh Bi j) : MatA Fresh Bi j := by
  induction h
  case stepArgmatchPlain_ctx1 h _ =>
    intro V ems he ⟨h1, h2⟩
    obtain ⟨e, e', rfl, rfl, rfl⟩ := toA_single he
    cases h with
    | stepArg_EXP_ctx h =>
      obtain ⟨a, b, c⟩ := h1 _ (.head _)
      obtain ⟨d, f⟩ := data_step h a
      refine ⟨[(_, e')], rfl, ⟨by simpa using ⟨d, b, f ▸ c⟩, by simpa using h2⟩, by simp, fun η hm => ?_⟩
      simp only [Mat, List.forall_mem_singleton] at hm ⊢; rw [hm, f]
  case stepArgmatchPlain_ctx2 h _ =>
    intro V ems he ⟨h1, h2⟩
    obtain ⟨e, e', rfl, rfl, rfl⟩ := toA_single he
    cases h with
    | stepArg_EXP_ctx h =>
      obtain ⟨a, b, c⟩ := h1 _ (.head _)
      obtain ⟨d, f, g, k⟩ := pat_step b h
      refine ⟨[(e, _)], rfl, ⟨by simpa using ⟨a, d, k _ _ c⟩, by simpa [f] using h2⟩, by simp [f], fun η hm => ?_⟩
      simp only [Mat, List.forall_mem_singleton] at hm ⊢; rw [← hm, g]
  case stepArgmatch_plain ih =>
    intro V ems he hq hp
    obtain ⟨ems', h1, h2, h3, h4⟩ := ih V ems he hp
    refine ⟨ems', h1, hq, fun _ _ h => h, .nil, h2, fun x hx => h3 ▸ hx, fun η' η he hm => h4 η ?_⟩
    have : η = η' := funext fun x => he.2 x (by simp)
    exact this ▸ hm
  case stepArgmatch_EXP =>
    intro V ems he hq ⟨h1, h2⟩
    obtain ⟨e, e', rfl, h, h'⟩ := toA_single he
    cases h; cases h'
    obtain ⟨a, b, c⟩ := h1 _ (.head _)
    refine ⟨[], rfl, by simp [ExpPs], ?_, ⟨rfl, rfl, by simpa using a, by simp, by simp [evars]⟩, ⟨by simp, by simp⟩, by simp, fun η' η he _ => ?_⟩
    · rintro x w ⟨_, _, _, h, _⟩; simp at h
    · simp only [Mat, List.forall_mem_singleton, ist]; exact he.1 _ _ (by simp)
  case stepArgmatch_EXP_exp h _ =>
    intro V ems he hq hp
    obtain ⟨e, e', rfl, h1, h2⟩ := toA_single he
    cases h1; cases h2
    exact ⟨_, rfl, dec_matJ h V hq hp⟩
  case stepArgmatch_ctx _ hl h₁ hl' h₂ h₃ ih =>
    intro V ems he hq hp
    obtain ⟨e₁, e₂', rfl, rfl, he2⟩ := List.append_eq_map_iff.mp he
    obtain ⟨e, e₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp he2
    rename_i ams₂' _ _
    have : ∃ e₂' : List ExpMatch, ams₂' = e₂'.map toA := by
      refine ⟨ams₂'.map fun p => match p with | (.exp a, .exp b) => (a, b) | _ => (.bool true, .bool true), ?_⟩
      rw [List.map_map]
      refine (List.map_id _).symm.trans (List.map_congr_left fun p hp => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have a1 := h₂ i (hl' ▸ hi) hi
      have a2 := h₃ i (hl' ▸ hi) hi
      generalize ams₂'[i] = q at *
      obtain ⟨u, v⟩ := q
      simp only [List.getElem_map, toA] at a1 a2
      cases a1; cases a2; rfl
    obtain ⟨e₂', rfl⟩ := this
    have key : ∀ (e₂ e₂' : List ExpMatch) (f : ExpMatch → Exp) (g : ArgMatch → Arg), (∀ m, g (toA m) = .exp (f m)) → ∀ {s},
        All2 (fun a b => SubstR Fresh (.arg s (g a) (g b))) (e₂.map toA) (e₂'.map toA) → All2 (fun a b => SubstR Fresh (.exp s (f a) (f b))) e₂ e₂' := by
      intro e₂ e₂' f g hg s h i h₁ h₂
      have := h i (by simpa using h₁) (by simpa using h₂)
      rw [List.getElem_map, List.getElem_map, hg, hg] at this
      cases this with | arg_EXP h => exact h
    have hq0 : ExpPs _ := fun q h => hq q (by simp only [List.mem_append]; exact .inl (.inr h))
    have hp0 : PP V [e] := ⟨by simpa using hp.1 e (by simp), by
      have := hp.2; simp only [List.flatMap_append, List.flatMap_cons] at this
      simpa using (List.nodup_append.mp (List.nodup_append.mp this).2.1).1⟩
    obtain ⟨ems', rfl, hd⟩ := ih V [e] rfl hq0 hp0
    exact ⟨e₁ ++ ems' ++ e₂', by simp, dec_ctx hq hp hl h₁ (by simpa using hl') (key _ _ Prod.fst Prod.fst (fun _ => rfl) h₂)
      (key _ _ Prod.snd Prod.snd (fun _ => rfl) h₃) fun _ _ => hd⟩
  all_goals first
    | trivial
    | (simp only [MatA]; done)
    | (intro V ems he hq _; have := hq _ (.head _); simp [isExpParam] at this; done)

/-! ## The invariant -/

/-- The variables have the values `η`. -/
def ρv (η : Id → Exp) : Id → Exp → Prop := fun x w => w = η x

/-- All values of the expression have a shape in `Q`. -/
inductive Gd (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (Q : Exp → Prop) : Exp → Prop
  | body (h : ∀ w, Den Fresh Bi S [] (fun _ _ => False) e w → Q w) : Gd Fresh Bi S Q e
  | mt {ems : List ExpMatch} (hq : ExpPs qs) (hp : PP (QV Fresh Bi S qs) ems) (hf : flat b = true) (hr : ∀ c ∈ rest, DeadC c)
      (h : ∀ η, Mat η ems → ∀ w, Den Fresh Bi S [] (ρv η) b w → Q w) :
      Gd Fresh Bi S Q (.match_ (ems.map fun m => .exp m.1) (.mk qs (ems.map fun m => .exp m.2) (.mk b []) :: rest))
  | dead (h : Dead e) : Gd Fresh Bi S Q e

theorem subst_app_nil' (s : Subst) : s ++ ({} : Subst) = s := by
  show Subst.mk _ _ _ _ = _; simp

theorem expprems_flat {s : Subst} (h : SubstR Fresh (.expprems s (.mk b []) epr')) : ∃ b', epr' = .mk b' [] ∧ SubstR Fresh (.exp s b b') := by
  cases h with
  | expprems h₁ h₂ hl _ =>
    cases h₁
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    exact ⟨_, rfl, by simpa [subst_app_nil'] using h₂⟩

theorem flat_nomP {n : ℕ} (ih : ∀ {e : Exp}, sizeOf e ≤ n → flat e = true → nom e = true) : ∀ {p : Path}, sizeOf p ≤ n → flatP p = true → nomP p = true
  | .root, _, _ => rfl
  | .the p, hn, h | .dot p _, hn, h | .proj p _, hn, h => flat_nomP ih (p := p) (by simp at hn; omega) (by simpa [flatP] using h)
  | .idx p i, hn, h => by
    simp only [flatP, nomP, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨flat_nomP ih (by omega) h.1, ih (by omega) h.2⟩
  | .slice p a b, hn, h => by
    simp only [flatP, nomP, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨⟨flat_nomP ih (by omega) h.1.1, ih (by omega) h.1.2⟩, ih (by omega) h.2⟩

theorem flat_nomN : ∀ (n : ℕ) {e : Exp}, sizeOf e ≤ n → flat e = true → nom e = true := by
  intro n
  induction n with
  | zero => intro e h; cases e <;> simp at h
  | succ n ih =>
    intro e hn h
    cases e with
    | tup es | list es =>
      simp only [flat, flatL_iff] at h; simp only [nom, nomL_iff]; simp at hn
      intro e he; have := List.sizeOf_lt_of_mem he; exact ih (by omega) (h e he)
    | call x as =>
      simp only [flat] at h; obtain ⟨es, rfl, h2⟩ := flatA_iff.mp h
      simp only [nom, nomA_iff]; simp at hn
      intro e he; have h1 := List.sizeOf_lt_of_mem he; simp at h1
      exact ih (by omega) (h2 e (by simpa using he))
    | un | inj | len | sel | cvt | lift => simp only [flat] at h; simp only [nom] <;> (simp at hn; exact ih (by omega) h)
    | opt o => cases o with
      | none => rfl
      | some e => simp only [flat] at h; simp only [nom]; simp at hn; exact ih (by omega) h
    | bin | cmp | cat | mem => simp only [flat, nom, Bool.and_eq_true] at h ⊢ <;> (simp at hn; exact ⟨ih (by omega) h.1, ih (by omega) h.2⟩)
    | str t fs =>
      simp only [flat, flatF_iff] at h; simp only [nom, nomF_iff]
      intro f hf; have := List.sizeOf_lt_of_mem hf
      have h3 : sizeOf f.e < sizeOf f := by cases f; simp [ExpField.e]; omega
      simp at hn; exact ih (by omega) (h f hf)
    | acc e p => simp only [flat, nom, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨ih (by omega) h.1, flat_nomP ih (by omega) h.2⟩
    | upd a p b | ext a p b => simp only [flat, nom, Bool.and_eq_true] at h ⊢; simp at hn; exact ⟨⟨ih (by omega) h.1.1, flat_nomP ih (by omega) h.1.2⟩, ih (by omega) h.2⟩
    | iter | match_ | sub => simp [flat] at h
    | _ => rfl

theorem flat_nom (h : flat e = true) : nom e = true := flat_nomN _ le_rfl h

/-- Putting the values of `s` back into a body. -/
theorem den_back {s : Subst} (hs : s.typ = []) (hfn : s.fun_ = []) (hd : ∀ x a, (x, a) ∈ s.exp → isData a = true) (hf : flat b = true)
    (h : SubstR Fresh (.exp s b b')) (he : Ext s η' η) (hD : Den Fresh Bi S [] (ρv η') b' w) : Den Fresh Bi S [] (ρv η) b w := by
  have := den_subst (L := s.exp.map Prod.fst) h
    ⟨hs, hfn, fun x e h => core_of_data (hd x e h), fun x e h => List.mem_map_of_mem (f := Prod.fst) h, by simp⟩ (flat_nom hf) hD
  refine den_flat (this.mono fun x w hx => ?_) hf
  rcases hx with ⟨e, h1, h2⟩ | ⟨h1, h2⟩
  · rw [ρv, he.1 x e h1]; exact h2.data_eq (hd x e h1)
  · rw [ρv, he.2 x h1]; exact h2

theorem all2_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {l : List α} {l' : List γ} (hl : l.length = l'.length) (h : All2 R (l.map f) l') :
    ∀ i (h₁ : i < l.length) (h₂ : i < l'.length), R (f l[i]) l'[i] := by
  intro i h₁ h₂; have := h i (by simpa using h₁) h₂; rwa [List.getElem_map] at this

theorem mat_empty {ems : List ExpMatch} (h : ems = []) : Mat η ems := by subst h; simp [Mat]

theorem gd_step (hg : Gd Fresh Bi S Q e) (h : Holds Fresh Bi (.stepExp S e (some e'))) : Gd Fresh Bi S Q e' := by
  cases hg with
  | body hQ => exact .body fun w hD => hQ w (den_step h hD)
  | dead hd => exact .dead (dead_stepJ h hd)
  | @mt qs b rest ems hq hp hf hr hQ =>
    have hzip : ∀ ems : List ExpMatch, (ems.map fun m => Arg.exp m.1).zip (ems.map fun m => .exp m.2) = ems.map toA := by
      intro ems; rw [List.zip_map']; rfl
    have hdead : ∀ as, Dead (.match_ as rest) := fun as => dead_iff.mpr hr
    have h1 : ∀ l : List ExpMatch, (l.map toA).map (·.1) = l.map fun m => .exp m.1 := fun l => by rw [List.map_map]; rfl
    have h2 : ∀ l : List ExpMatch, (l.map toA).map (·.2) = l.map fun m => .exp m.2 := fun l => by rw [List.map_map]; rfl
    generalize hA : (ems.map fun m => Arg.exp m.1) = as at h
    generalize hB : (ems.map fun m => Arg.exp m.2) = ps at h
    cases h with
    | stepExp_MATCH_match hl h₁ h₂ =>
      subst hA hB
      rw [hzip] at h₁
      obtain ⟨ems', rfl, hd⟩ := mat_argJ h₁ _ ems rfl hq hp
      obtain ⟨b', rfl, hb⟩ := expprems_flat h₂
      rw [h1, h2]
      refine .mt hd.ps ⟨fun p h => ?_, hd.pp.2⟩ (flat_subst hb hd.ms.data hf) (fun c hc => ?_) fun η' hm w hD =>
        hQ _ (hd.mat η' _ (back_ext hd.ms.nd η') hm) w (den_back hd.ms.typ hd.ms.fn hd.ms.data hf hb (back_ext hd.ms.nd η') hD)
      · obtain ⟨a, b, c⟩ := hd.pp.1 p h; exact ⟨a, b, c.mono hd.qv⟩
      · obtain rfl := List.mem_singleton.mp hc; exact ⟨hdead _⟩
    | stepExp_MATCH_match_fail => exact .dead (hdead _)
    | @stepExp_MATCH_guess _ s _ as' as'' _ _ _ _ _ _ _ _ h₁ hv hn ht hd hl h₂ h₃ _ _ _ _ _ _ =>
      subst hA hB
      obtain ⟨b', he, hb⟩ := expprems_flat h₃
      cases he
      have hst : s.typ = [] := by
        rw [List.eq_nil_iff_forall_not_mem]; rintro ⟨x, t⟩ h
        have := hq _ (hd.1 x t h); simp [isExpParam] at this
      have hsf : s.fun_ = [] := by
        rw [List.eq_nil_iff_forall_not_mem]; rintro ⟨x, y⟩ h
        obtain ⟨_, _, h⟩ := hd.2.1 x y h
        have := hq _ h; simp [isExpParam] at this
      have hsd : ∀ x a, (x, a) ∈ s.exp → isData a = true := fun x a h => isVal_data (hv x a h).1
      have hl' : ems.length = as''.length := by simpa using hl
      have hs := all2_map hl' h₂
      obtain ⟨ems', hlen, hE, hF⟩ : ∃ ems' : List ExpMatch, ems.length = ems'.length ∧ as'' = ems'.map (fun m => .exp m.2) ∧
          ∀ i (h₁ : i < ems.length) (h₂ : i < ems'.length), ems'[i].1 = ems[i].1 ∧ SubstR Fresh (.exp s ems[i].2 ems'[i].2) := by
        have hx : ∀ i (h₂ : i < as''.length), ∃ e, as''[i] = .exp e ∧ SubstR Fresh (.exp s (ems[i]'(by omega)).2 e) := by
          intro i h₂
          have := hs i (by omega) h₂
          generalize as''[i] = a at *
          cases this with | arg_EXP h => exact ⟨_, rfl, h⟩
        choose f hf1 hf2 using hx
        refine ⟨List.ofFn fun i : Fin as''.length => ((ems[i.1]'(by omega)).1, f i.1 i.2), by simp [hl'], ?_, ?_⟩
        · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
          simp [hf1 i h₁]
        · intro i h₁ h₂; simp; exact hf2 i (by omega)
      subst hE
      have hA' : (ems.map fun m => Arg.exp m.1) = ems'.map fun m => .exp m.1 :=
        List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by simp [(hF i (by simpa using h₁) (by simpa using h₂)).1]
      rw [hA']
      have key : ∀ i (h₁ : i < ems.length) (h₂ : i < ems'.length), _ := fun i h₁ h₂ =>
        pat_subst hsd (hp.1 _ (List.getElem_mem h₁)).2.1 (hF i h₁ h₂).2
      refine .mt (by simp [ExpPs]) ⟨fun p h => ?_, hp.2.sublist (flatMap_sublist hlen fun i h₁ h₂ => (key i h₁ h₂).2.1)⟩
        (flat_subst hb hsd hf) (fun c hc => by simp at hc) fun η' hm w hD =>
        hQ _ (fun p h => ?_) w (den_back hst hsf hsd hf hb (back_ext hn η') hD)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
        obtain ⟨a, b, c⟩ := hp.1 _ (List.getElem_mem (hlen ▸ hi))
        rw [(hF i (hlen ▸ hi) hi).1]
        refine ⟨a, (key i (hlen ▸ hi) hi).1, (key i (hlen ▸ hi) hi).2.2.2.2 _ _ _ (fun x _ a ha => ?_) ?_ c⟩
        · obtain ⟨h3, t, h4⟩ := hv x a ha
          obtain ⟨t', h5, h6⟩ := ht x a t ha h4
          exact ⟨t, t', a, h4, .single (.inr ⟨s, hst, h5⟩), h6, rfl⟩
        · rintro x w ⟨_, _, _, h, _⟩; simp at h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
        rw [← (key i hi (hlen ▸ hi)).2.2.1 η' _ (back_ext hn η'), ← (hF i hi (hlen ▸ hi)).1]
        exact hm _ (List.getElem_mem _)
    | stepExp_MATCH_true =>
      have : ems = [] := by simpa using hA
      exact .body fun w hD => hQ (fun _ => .bool true) (mat_empty this) w (hD.mono fun _ _ h => h.elim)
    | @stepExp_MATCH_ctx1 _ _ _ _ _ n hn h =>
      subst hA hB
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn
      simp only [List.length_map] at hi
      simp only [List.getElem_map] at he; subst he
      cases h with
      | @stepArg_EXP_ctx _ _ f h =>
        obtain ⟨a, b, c⟩ := hp.1 _ (List.getElem_mem hi)
        obtain ⟨a', a''⟩ := data_step h a
        have e1 : (ems.map fun m => Arg.exp m.1).set n (.exp f) = (ems.set n (f, ems[n].2)).map fun m => .exp m.1 := by simp [List.map_set]
        have e2 : (ems.map fun m => Arg.exp m.2) = (ems.set n (f, ems[n].2)).map fun m => .exp m.2 := by
          rw [List.map_set]; refine (List.set_getElem_self (by simpa using hi)).symm.trans ?_; simp
        have e3 : (ems.set n (f, ems[n].2)).flatMap (fun p => evars p.2) = ems.flatMap fun p => evars p.2 := by
          rw [List.flatMap_def, List.flatMap_def, List.map_set]; congr 1
          refine Eq.trans ?_ (List.set_getElem_self (by simpa using hi) (i := n)); simp
        rw [e1, e2]
        refine .mt hq ⟨fun p h => ?_, by rw [e3]; exact hp.2⟩ hf hr fun η hm => hQ η fun p h => ?_
        · rcases List.mem_or_eq_of_mem_set h with h | rfl
          exacts [hp.1 p h, ⟨a', b, a'' ▸ c⟩]
        · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem h
          have := hm _ (List.getElem_mem (l := ems.set n (f, ems[n].2)) (n := i) (by simpa using hi'))
          rw [List.getElem_set] at this
          split at this
          · rename_i h; subst h; rw [← a'']; exact this
          · exact this
    | @stepExp_MATCH_ctx2 _ _ _ _ _ n hn h =>
      cases n with
      | succ n =>
        subst hA hB
        simp only [List.set_cons_succ]
        refine .mt hq hp hf (fun c hc => ?_) hQ
        rcases List.mem_or_eq_of_mem_set hc with hc | rfl
        exacts [hr c hc, dead_stepJ h (hr _ (List.mem_of_getElem? (by simpa using hn)))]
      | zero =>
        simp at hn; subst hn
        simp only [List.set_cons_zero]
        cases h with
        | @stepClause_CLAUSE_ctx1 _ _ q' _ _ _ n hn h =>
          subst hA hB
          have hq0 := hq _ (List.mem_of_getElem? hn)
          cases h with
          | @stepParam_EXP_ctx _ t t' x h =>
            refine .mt (fun q hq' => ?_) ⟨fun p h' => ?_, hp.2⟩ hf hr hQ
            · rcases List.mem_or_eq_of_mem_set hq' with hq' | rfl
              exacts [hq q hq', rfl]
            · obtain ⟨a, b, c⟩ := hp.1 p h'
              refine ⟨a, b, c.mono ?_⟩
              rintro y w ⟨t₁, t₂, v, h1, h2, h3⟩
              rcases List.mem_or_eq_of_mem_set h1 with h1 | h1
              · exact ⟨t₁, t₂, v, h1, h2, h3⟩
              · cases h1; exact ⟨t, t₂, v, List.mem_of_getElem? hn, .head (.inl h) h2, h3⟩
          | _ => simp [isExpParam] at hq0
        | stepClause_CLAUSE_ctx2 hn h =>
          rename_i n
          subst hA hB
          obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn
          simp only [List.length_map] at hi
          simp only [List.getElem_map] at he; subst he
          cases h with
          | @stepArg_EXP_ctx _ _ f h =>
            obtain ⟨a, b, c⟩ := hp.1 _ (List.getElem_mem hi)
            obtain ⟨a', a2, a3, a4⟩ := pat_step b h
            have e1 : (ems.map fun m => Arg.exp m.2).set n (.exp f) = (ems.set n (ems[n].1, f)).map fun m => .exp m.2 := by simp [List.map_set]
            have e2 : (ems.map fun m => Arg.exp m.1) = (ems.set n (ems[n].1, f)).map fun m => .exp m.1 := by
              rw [List.map_set]; refine (List.set_getElem_self (by simpa using hi)).symm.trans ?_; simp
            have e3 : (ems.set n (ems[n].1, f)).flatMap (fun p => evars p.2) = ems.flatMap fun p => evars p.2 := by
              rw [List.flatMap_def, List.flatMap_def, List.map_set]; congr 1
              refine Eq.trans ?_ (List.set_getElem_self (by simpa using hi) (i := n)); simp [a2]
            rw [e1, e2]
            refine .mt hq ⟨fun p h => ?_, by rw [e3]; exact hp.2⟩ hf hr fun η hm => hQ η fun p h => ?_
            · rcases List.mem_or_eq_of_mem_set h with h | rfl
              exacts [hp.1 p h, ⟨a, a', a4 _ _ c⟩]
            · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem h
              have := hm _ (List.getElem_mem (l := ems.set n (ems[n].1, f)) (n := i) (by simpa using hi'))
              rw [List.getElem_set] at this
              split at this
              · rename_i h; subst h; rw [← a3]; exact this
              · exact this

theorem gd_reduce {j : J} (h : Holds Fresh Bi j) : ∀ e v, j = .reduceExp S e (some v) → Gd Fresh Bi S Q e → Gd Fresh Bi S Q v := by
  induction h with
  | reduceExp_refl => rintro _ _ ⟨⟩ h; exact h
  | reduceExp_step h₁ _ _ ih => rintro _ _ ⟨⟩ h; exact ih _ _ rfl (gd_step h h₁)
  | _ => intro _ _ he; cases he

theorem gd_val (hg : Gd Fresh Bi S Q v) (hv : IsVal v) : Q (strip v) := by
  cases hg with
  | body h => exact h _ (.data (isVal_data hv))
  | mt => cases hv
  | dead h => obtain ⟨_, _, rfl, _⟩ := h.inv; cases hv

theorem call_reduce {ps₀ : List Param} {t₀ : Typ} {cls : List Clause} (hx : lookupFun S x = some ⟨ps₀, t₀, cls⟩) (hc : cls ≠ [])
    {P : List Exp → Prop} (hP : ∀ as as', as'.map strip = as.map strip → P as → P as')
    (hg : ∀ as : List Exp, (∀ a ∈ as, isData a = true) → P as → Gd Fresh Bi S Q (.match_ (as.map .exp) cls)) {j : J} (h : Holds Fresh Bi j) :
    ∀ as v, j = .reduceExp S (.call x (as.map .exp)) (some v) → (∀ a ∈ as, isData a = true) → P as → IsVal v → Q (strip v) := by
  induction h with
  | reduceExp_refl => rintro as _ ⟨⟩ _ _ h; cases h
  | reduceExp_step h₁ h₂ _ ih =>
    rintro as v ⟨⟩ hd hp hv
    generalize hA : as.map Arg.exp = as₀ at h₁
    cases h₁ with
    | stepExp_CALL_apply h _ =>
      rw [hx] at h; cases h; subst hA
      exact gd_val (gd_reduce h₂ _ _ rfl (hg as hd hp)) hv
    | stepExp_CALL_builtin h => rw [hx] at h; cases h; exact absurd rfl hc
    | stepExp_CALL_ctx hn h =>
      rename_i n _
      subst hA
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hn
      simp only [List.length_map] at hi
      simp only [List.getElem_map] at he; subst he
      cases h with
      | @stepArg_EXP_ctx _ _ f h =>
        obtain ⟨a, b⟩ := data_step h (hd _ (List.getElem_mem hi))
        have : (as.map Arg.exp).set n (.exp f) = (as.set n f).map .exp := by simp [List.map_set]
        rw [this] at ih
        exact ih _ _ rfl (all_set hd a) (hP as _ (map_set_eq strip (List.getElem?_eq_getElem hi) b) hp) hv
  | _ => intro _ _ he; cases he

/-- **Every result of a call comes from its clause.** -/
theorem call_sound {ps₀ : List Param} {t₀ : Typ} {ps vs : List Exp} (hx : lookupFun S x = some ⟨ps₀, t₀, [.mk qs (ps.map .exp) (.mk b [])]⟩)
    (hq : ExpPs qs) (hl : vs.length = ps.length) (hv : ∀ v ∈ vs, isData v = true) (hp : ∀ p ∈ ps, pat p = true) (hn : (ps.flatMap evars).Nodup)
    (hr : ∀ i (h₁ : i < vs.length) (h₂ : i < ps.length), ROp (QV Fresh Bi S qs) (strip vs[i]) ps[i]) (hf : flat b = true)
    (h : Holds Fresh Bi (.reduceExp S (.call x (vs.map .exp)) (some v))) (hv' : IsVal v) :
    ∃ η, ps.map (ist η) = vs.map strip ∧ Den Fresh Bi S [] (ρv η) b (strip v) := by
  refine call_reduce (Q := fun w => ∃ η, ps.map (ist η) = vs.map strip ∧ Den Fresh Bi S [] (ρv η) b w) hx (by simp)
    (P := fun as => as.map strip = vs.map strip) (fun as as' h h' => h.trans h') (fun as hd hs => ?_) h vs v rfl hv rfl hv'
  have hl' : as.length = ps.length := by have := congrArg List.length hs; simpa [hl] using this
  have e1 : as.map Arg.exp = (as.zip ps).map fun m => .exp m.1 := by
    refine List.ext_getElem (by simp [hl']) fun i h₁ h₂ => by simp
  have e2 : ps.map Arg.exp = (as.zip ps).map fun m => .exp m.2 := by
    refine List.ext_getElem (by simp [hl']) fun i h₁ h₂ => by simp
  rw [e1, e2]
  refine .mt hq (pp_zip hl' hd hp (fun i h₁ h₂ => ?_) hn) hf (by simp) fun η hm w hD => ⟨η, by rw [mat_zip hl' hm, hs], hD⟩
  have h3 : strip as[i] = strip (vs[i]'(by omega)) := by
    have := congrArg (·[i]?) hs
    simpa [h₁, show i < vs.length by omega] using this
  rw [h3]; exact hr i _ _

end

end RuleTr
