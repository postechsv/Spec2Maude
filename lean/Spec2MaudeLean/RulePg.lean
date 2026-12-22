import Spec2MaudeLean.RuleGu

/-!
# Instances reduce to values (step 13 of `PLAN.md`)

* `sub_prog`: a coercion of a well-typed value reduces to a value.
* `iter_prog`: so does an iteration over a list of values.
* `tr_prog`: so does every instance of a translated expression (`Tr`), if the facts `OccP` hold
  for what occurs in it.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {R : Rep} {M : Module} {L : List Id}
  {η : Id → Exp} {σ : Maude.Subst} {Q : TrP}

/-- `e` reduces to a value. -/
def Red (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (e r : Exp) : Prop :=
  IsVal r ∧ Holds Fresh Bi (.reduceExp S e (some r))

theorem Red.of (h : Holds Fresh Bi (.reduceExp S e (some e'))) (h' : Red Fresh Bi S e' r) : Red Fresh Bi S e r :=
  ⟨h'.1, reduce_trans h h'.2⟩

theorem Red.val (h : IsVal v) : Red Fresh Bi S v v := ⟨h, .reduceExp_refl⟩

/-- The value of an instance has the shape that the expression denotes. -/
theorem red_den {V ρ : Id → Exp → Prop} (hi : Ins L [] V e e') (hr : Red Fresh Bi S e' r)
    (hc : ∀ y a, V y a → IsVal a) (hV : ∀ y a, V y a → ρ y (strip a)) : Den Fresh Bi S L ρ e (strip r) := by
  refine ins_den (ρ' := fun _ _ => False) hi (fun y a h => core_of_data (isVal_data (hc y a h))) (fun y a w h hD => ?_) _
    (den_reduce hr.2 _ _ rfl (.data (isVal_data hr.1)))
  rw [hD.data_eq (isVal_data (hc y a h))]; exact hV y a h

theorem qred_lift (h : QRed Fresh Bi S a b) (t : Typ) (m : Mixop) (v : Exp) :
    Holds Fresh Bi (.reduceExp S (.inj t m v (some a)) (some (.inj t m v (some b)))) := by
  induction h with
  | refl => exact .reduceExp_refl
  | tail _ h ih => exact reduce_trans ih (reduce_one (.stepExp_INJ_ctx3 h))

theorem expand_match {tcs : List TypCase} : Holds Fresh Bi (.expandTyp S (.match_ x [] [.mk [] [] (.variant tcs)]) (.variant tcs)) :=
  .expandTyp_def (insts := []) .reduceTyp_refl

theorem sub_prog (hs : SubTy S R x₁ x₂) (h : WT Fresh Bi S (.var x₁ []) a) :
    ∃ r, Red Fresh Bi S (.sub a (.var x₁ []) (.var x₂ [])) r := by
  obtain ⟨tcs₁, tcs₂, h1, h2, h3⟩ := hs.decl
  obtain ⟨t₀, m, e, t', qp, qp', rfl, hm, hwt, ht₀, hsub, hq⟩ := wt_case' h1 h
  refine ⟨.inj (.match_ x₂ [] [.mk [] [] (.variant tcs₂)]) m e (some trueqpr), .inj _ _ _ (wt_val hwt), ?_⟩
  have h4 : Holds Fresh Bi (.stepTyp S (.var x₁ []) (some (.match_ x₁ [] [.mk [] [] (.variant tcs₁)]))) := .stepTyp_VAR_apply h1
  refine .reduceExp_step (.stepExp_SUB_ctx2 h4) (.reduceExp_step (.stepExp_SUB_ctx3 (.stepTyp_VAR_apply h2)) ?_)
  have h5 : Holds Fresh Bi (.reduceExp S (.sub (.inj t₀ m e (some trueqpr)) (.match_ x₁ [] [.mk [] [] (.variant tcs₁)])
      (.match_ x₂ [] [.mk [] [] (.variant tcs₂)])) (some (.sub (.inj (.match_ x₁ [] [.mk [] [] (.variant tcs₁)]) m e (some trueqpr))
        (.match_ x₁ [] [.mk [] [] (.variant tcs₁)]) (.match_ x₂ [] [.mk [] [] (.variant tcs₂)])))) := by
    rcases ht₀ with rfl | rfl
    · exact reduce_one (.stepExp_SUB_ctx1 (.stepExp_INJ_ctx1 h4))
    · exact .reduceExp_refl
  refine reduce_trans h5 (.reduceExp_step (.stepExp_SUB_INJ rfl rfl hm (h3 _ hm)) ?_)
  refine .reduceExp_step (.stepExp_INJ_ctx2 .stepExp_SUB_refl) ?_
  exact .reduceExp_step (.stepExp_INJ expand_match (h3 _ hm) hsub) (qred_lift hq _ _ _)

/-! ## Lists -/

theorem list_cons_red {a : Exp} {as : List Exp} (h : Holds Fresh Bi (.reduceExp S (.list as) (some (.list vs)))) :
    Holds Fresh Bi (.reduceExp S (.list (a :: as)) (some (.list (a :: vs)))) := by
  generalize hj : J.reduceExp S (.list as) (some (.list vs)) = j at h
  induction h generalizing as with
  | reduceExp_refl => cases hj; exact .reduceExp_refl
  | reduceExp_step h _ _ ih =>
    cases hj
    cases h with
    | @stepExp_LIST_ctx _ _ _ e' n hn h => exact .reduceExp_step (.stepExp_LIST_ctx (n := n + 1) (by simpa using hn) h) (ih rfl)
  | _ => cases hj

theorem list_red {es : List Exp} (h : ∀ e ∈ es, ∃ r, Red Fresh Bi S e r) :
    ∃ vs : List Exp, (∀ v ∈ vs, IsVal v) ∧ Holds Fresh Bi (.reduceExp S (.list es) (some (.list vs))) ∧ vs.length = es.length := by
  classical
  let g : Exp → Exp := fun e => if h : ∃ r, Red Fresh Bi S e r then h.choose else e
  have hg : ∀ e ∈ es, Red Fresh Bi S e (g e) := fun e he => by
    simp only [g, dif_pos (h e he)]; exact (h e he).choose_spec
  exact ⟨es.map g, by simpa using fun e he => (hg e he).1, reduce_list g es .list (fun hn h => .stepExp_LIST_ctx hn h)
    fun e he => (hg e he).2, by simp⟩

theorem tup_red {es : List Exp} (h : ∀ e ∈ es, ∃ r, Red Fresh Bi S e r) : ∃ r, Red Fresh Bi S (.tup es) r := by
  classical
  let g : Exp → Exp := fun e => if h : ∃ r, Red Fresh Bi S e r then h.choose else e
  have hg : ∀ e ∈ es, Red Fresh Bi S e (g e) := fun e he => by
    simp only [g, dif_pos (h e he)]; exact (h e he).choose_spec
  exact ⟨.tup (es.map g), .tup _ (by simpa using fun e he => (hg e he).1),
    reduce_list g es .tup (fun hn h => .stepExp_TUP_ctx hn h) fun e he => (hg e he).2⟩

/-- The body for the element `u`. -/
def bdOf (u : Exp) : Exp → Exp
  | .sub _ t₁ t₂ => .sub u t₁ t₂
  | _ => u

theorem bd_subst (hb : Bd z z' b b') {s : Formal.Subst} (hs : s.typ = []) (hu : Last s.exp z' u) : SubstR Fresh (.exp s b' (bdOf u b')) := by
  cases hb with
  | var => exact .exp_VAR_subst hu.mem hu
  | sub => exact .exp_SUB (.exp_VAR_subst hu.mem hu) (subst_var_nil' _ hs _) (subst_var_nil' _ hs _)

theorem transpose_cols (us : List Exp) : transposeN us.length [us] = some (us.map fun u => [u]) := by
  unfold transposeN
  simp only [List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, if_true, Option.some.injEq]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp at h₁ h₂
  simp [h₁]

theorem iter_prog (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (hb : Bd z z' b b') (us : List Exp) {it' : Iter}
    (hi : it' = .star ∨ ∃ i, i ≠ z' ∧ it' = .sup i (.num (.nat us.length))) (h : ∀ u ∈ us, ∃ r, Red Fresh Bi S (bdOf u b') r) :
    ∃ vs : List Exp, (∀ v ∈ vs, IsVal v) ∧ Holds Fresh Bi (.reduceExp S (.iter b' it' [.mk z' t (.list us)]) (some (.list vs))) := by
  have key : ∀ i, i ≠ z' → ∃ vs : List Exp, (∀ v ∈ vs, IsVal v) ∧
      Holds Fresh Bi (.reduceExp S (.iter b' (.sup i (.num (.nat us.length))) [.mk z' t (.list us)]) (some (.list vs))) := by
    intro i hi
    obtain ⟨vs, h1, h2, -⟩ := list_red (es := us.map fun u => bdOf u b') (by simpa using h)
    refine ⟨vs, h1, .reduceExp_step (.stepExp_ITER_SUP_good (ls := [us]) (res := us.map fun u => bdOf u b') rfl ?_ (transpose_cols us) (by simp) ?_) h2⟩
    · intro i a b; simp at a; subst a; rfl
    · intro j a b
      simp only [List.getElem_map]
      exact bd_subst hb rfl (Last.append_left (l := [(z', us[j]'(by simpa using b))]) .single (by simpa [ExpPull.x] using Ne.symm hi))
  rcases hi with rfl | ⟨i, hi, rfl⟩
  · obtain ⟨i, hf, hi⟩ := hF [z']
    obtain ⟨vs, h1, h2⟩ := key i (by simpa using hi)
    refine ⟨vs, h1, .reduceExp_step (.stepExp_ITER_STAR (ls := [us]) (l₀ := us) rfl ?_ rfl rfl hf (by simpa [ExpPull.x] using hi)) h2⟩
    intro i a b; simp at a; subst a; rfl
  · exact key i hi

theorem opt_prog {o : Option Exp} (h : ∀ u, o = some u → IsVal u) :
    Red Fresh Bi S (.iter (.var z') .quest [.mk z' t (.opt o)]) (.opt o) := by
  cases o with
  | none =>
    refine ⟨.opt _ (by simp), reduce_one (.stepExp_ITER_QUEST_none (eos := [none]) rfl ?_ rfl)⟩
    intro i a b; simp at a; subst a; rfl
  | some u =>
    refine ⟨.opt _ (by simpa using h u rfl), reduce_one (.stepExp_ITER_QUEST_some (eos := [some u]) (es'' := [u]) rfl ?_ rfl ?_)⟩
    · intro i a b; simp at a; subst a; rfl
    · exact .exp_VAR_subst (by simp [ExpPull.x]) .single

/-! ## Translated expressions -/

/-- The variables `L` have the values `η`. -/
def VOf (L : List Id) (η : Id → Exp) (y : Id) (a : Exp) : Prop := y ∈ L ∧ a = η y

/-- What `tr_prog` needs of an occurrence. -/
def OccP (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (M : Module) (L : List Id) (η : Id → Exp) (σ : Maude.Subst) :
    Occ → Prop
  | .var _ => True
  | .aux a => ∀ e', Ins L [] (VOf L η) a.e e' → ∃ r, Red Fresh Bi S e' r
  | .comp _ e _ _ => ∀ e', Ins L [] (VOf L η) e e' → ∃ r, Red Fresh Bi S e' r
  | .wrap y m P => ∃ n t₀, AxEq M (P.subst σ) (natLit n) ∧
      Holds Fresh Bi (.reduceExp S (.inj (.var y []) m (.tup [.num (.nat n)]) none)
        (some (.inj t₀ m (.tup [.num (.nat n)]) (some trueqpr))))
  | .len y n => ∃ vs, η y = .list vs ∧ η n = .num (.nat vs.length)
  | .sub v _ _ => WT Fresh Bi S v.τ (η v.y)

def RedB (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Bool → Exp → Prop
  | false, e => ∃ r, Red Fresh Bi S e r
  | true, e => ∃ vs : List Exp, (∀ v ∈ vs, IsVal v) ∧ Holds Fresh Bi (.reduceExp S e (some (.list vs)))

theorem tr_prog {F : Name → Prop} {Rt : Name} (hg : SeqMod M Rt "__" R.nilT F)
    (hsort : ∀ τ v t, Enc R .elem τ v t → HasSort M t Rt)
    (hinj : ∀ {v v' t t'}, Enc R .own natT v t → Enc R .own natT v' t' → AxEq M t t' → SameVal v v')
    (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) (hη : ∀ y ∈ L, IsVal (η y))
    (h : Tr S R L Q b τ e Ps O) (hA : ∀ o ∈ O, OccA Fresh Bi S M R L (fun y w => y ∈ L ∧ w = strip (η y)) η σ o)
    (hP : ∀ o ∈ O, OccP Fresh Bi S M L η σ o) : ∀ e', Ins L [] (VOf L η) e e' → RedB Fresh Bi S b e' := by
  have iterI : ∀ {y z it O b b' it' z' t'' a us}, η y = .list us → ItOk y z it O → (∀ o ∈ O, OccP Fresh Bi S M L η σ o) →
      Bd z z' b b' → ItI (VOf L η) z z' it it' → VOf L η y a → (∀ u ∈ us, ∃ r, Red Fresh Bi S (bdOf u b') r) →
      ∃ vs : List Exp, (∀ v ∈ vs, IsVal v) ∧ Holds Fresh Bi (.reduceExp S (.iter b' it' [.mk z' t'' a]) (some (.list vs))) := by
    intro y z it O b b' it' z' t'' a us hy hok hO hb hi hv hu
    obtain ⟨-, rfl⟩ := hv
    rw [hy]
    refine iter_prog hF hb us ?_ hu
    cases hi with
    | star => exact .inl rfl
    | quest => exact hok.elim
    | sup hn _ hz' =>
      obtain ⟨-, rfl⟩ := hok
      obtain ⟨vs, h1, h2⟩ := hO _ List.mem_cons_self
      obtain ⟨-, rfl⟩ := hn
      rw [hy] at h1; cases h1
      exact .inr ⟨_, hz', by rw [h2]⟩
  induction h with
  | var | raw => intro e' hi; cases hi with | var h => obtain ⟨h, rfl⟩ := h; exact ⟨_, .val (hη _ h)⟩
  | nat => intro e' hi; cases hi; exact ⟨_, .val (.num _)⟩
  | aux | comp => exact hP _ List.mem_cons_self
  | syn _ _ _ _ ih => exact ih hA hP
  | @ctor x cs tcs t' e tupled m op srt es args ts Ps Os hA hx hc hy hm he hl hl₁ hl₂ hl₃ hte h ih =>
    intro e' hi
    cases hi with
    | @inj _ p' _ _ hi =>
      have hfin : (∃ r, Red Fresh Bi S p' r) → ∃ r, Red Fresh Bi S (.inj (.var x []) m p' none) r := by
        rintro ⟨r, h1, h2⟩
        refine ⟨.inj (.var x []) m r (some trueqpr), .inj _ _ _ h1, ?_⟩
        exact reduce_trans (reduce_lift (fun e => .inj (.var x []) m e none) (fun h => .stepExp_INJ_ctx2 h) h2)
          (reduce_one (.stepExp_INJ (expand_var hy) hm (subst_trueqpr _)))
      have hi' : ∀ i (h₁ : i < es.length) e', Ins L [] (VOf L η) es[i] e' → ∃ r, Red Fresh Bi S e' r := fun i h₁ =>
        ih i h₁ (by omega) (by omega) (by omega) (fun o ho => hA o (List.mem_flatten.mpr ⟨_, List.getElem_mem _, ho⟩))
          (fun o ho => hP o (List.mem_flatten.mpr ⟨_, List.getElem_mem _, ho⟩))
      apply hfin
      rcases he with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · cases hi with
        | tup hl' hi =>
          refine tup_red fun a ha => ?_
          obtain ⟨i, hi₁, rfl⟩ := List.getElem_of_mem ha
          exact hi' i (by omega) _ (hi i (by omega) hi₁)
      · exact hi' 0 (by simp) _ hi
  | @wrap x cs y as e P O m hx hc hy h ih =>
    intro e' hi
    cases hi with
    | inj hi => cases hi with
      | @tup _ ps hl hi =>
        match ps, hl with
        | [p'], _ =>
          have hi := hi 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at hi
          have hA' := fun o ho => hA o (List.mem_cons_of_mem _ ho)
          obtain ⟨r, hr⟩ := ih hA' (fun o ho => hP o (List.mem_cons_of_mem _ ho)) _ hi
          obtain ⟨n, t₀, h1, h2⟩ := hP _ List.mem_cons_self
          have hD := red_den (ρ := fun y w => y ∈ L ∧ w = strip (η y)) hi hr
            (by rintro y a ⟨h, rfl⟩; exact hη y h) (by rintro y a ⟨h, rfl⟩; exact ⟨h, rfl⟩)
          obtain ⟨_, v, t, h3, h4, h5, h6⟩ := tr_val hg hsort h hA'
          cases h3
          have h7 := sameVal_strip (hinj h4 (.nat n) (h5.symm.trans h1))
          have h8 := (h6 _ hD).trans h7
          obtain rfl : r = .num (.nat n) := by
            have := hr.1
            cases r with
            | num => simpa [strip] using h8
            | opt o => cases o <;> simp [strip] at h8
            | _ => simp [strip] at h8
          refine ⟨.inj t₀ m (.tup [.num (.nat n)]) (some trueqpr), .inj _ _ _ (.tup _ (by simpa using .num _)), ?_⟩
          refine reduce_trans (reduce_lift (fun e => .inj (.var y []) m (.tup [e]) none) (fun h => .stepExp_INJ_ctx2 (.stepExp_TUP_ctx (n := 0) rfl h)) hr.2) h2
  | seq _ _ ih =>
    intro e' hi
    obtain ⟨vs, h1, h2⟩ := ih hA hP e' hi
    exact ⟨_, .list _ h1, h2⟩
  | @opt t z t' v hk ht hz =>
    intro e' hi
    cases hi with
    | iter hb _ _ hi hv =>
      cases hb; cases hi
      obtain ⟨hv, rfl⟩ := hv
      obtain ⟨h1, -⟩ := hA _ List.mem_cons_self
      obtain ⟨u, h3, -⟩ := held_own hk h1
      rw [ht] at h3
      have hvl := hη _ hv
      generalize η v.y = a at h3 hvl
      cases h3 with
      | none => exact ⟨_, opt_prog (by simp)⟩
      | some => cases hvl with | opt _ h => exact ⟨_, opt_prog (by simpa using h)⟩
  | nil =>
    intro e' hi
    cases hi with
    | list hl => obtain rfl := List.eq_nil_of_length_eq_zero hl.symm; exact ⟨[], by simp, .reduceExp_refl⟩
  | cons hc _ _ _ ih ih' =>
    intro e' hi
    cases hi with
    | @list _ es' hl hi =>
      match es', hl with
      | a :: es', hl =>
        obtain ⟨r, h1, h2⟩ := ih (fun o ho => hA o (by simp [ho])) (fun o ho => hP o (by simp [ho])) _ (hi 0 (by simp) (by simp))
        obtain ⟨vs, h3, h4⟩ := ih' (fun o ho => hA o (by simp [ho])) (fun o ho => hP o (by simp [ho])) (.list es')
          (.list (by simpa using hl) fun i a b => hi (i + 1) (by simpa using a) (by simpa using b))
        exact ⟨r :: vs, by simpa using ⟨h1, h3⟩, reduce_trans (reduce_lift (fun e => .list (e :: es'))
          (fun h => .stepExp_LIST_ctx (n := 0) rfl h) h2) (list_cons_red h4)⟩
  | nest _ ih => exact ih hA hP
  | consSub hk ht hs hc _ ih' =>
    intro e' hi
    cases hi with
    | @list _ es' hl hi =>
      match es', hl with
      | a :: es', hl =>
        obtain ⟨vs, h3, h4⟩ := ih' (fun o ho => hA o (by simp [ho])) (fun o ho => hP o (by simp [ho])) (.list es')
          (.list (by simpa using hl) fun i a b => hi (i + 1) (by simpa using a) (by simpa using b))
        have h0 := hi 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        cases h0 with
        | sub hv =>
          obtain ⟨-, rfl⟩ := hv
          have h5 := hP _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [OccP, ht] at h5
          obtain ⟨r, h1, h2⟩ := sub_prog hs h5
          exact ⟨r :: vs, by simpa using ⟨h1, h3⟩, reduce_trans (reduce_lift (fun e => .list (e :: es'))
            (fun h => .stepExp_LIST_ctx (n := 0) rfl h) h2) (list_cons_red h4)⟩
  | it hk ht hz hok =>
    intro e' hi
    cases hi with
    | iter hb _ _ hi hv =>
      obtain ⟨h1, -⟩ := hA _ List.mem_cons_self
      obtain ⟨u, h3, -⟩ := held_own hk h1
      rw [ht] at h3
      obtain ⟨us, _, h5, -⟩ := enc_list_inv h3
      have hvl := hη _ hv.1
      rw [h5] at hvl
      refine iterI h5 hok (fun o ho => hP o (by simp [ho])) hb hi hv fun u hu => ?_
      cases hb
      cases hvl with | list _ h => exact ⟨u, .val (h u hu)⟩
  | itSub hk ht hs hc₁ hc hz hok =>
    intro e' hi
    cases hi with
    | iter hb _ _ hi hv =>
      have h5 := hP _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [OccP, ht] at h5
      obtain ⟨us, h6, h7⟩ := wt_list h5
      refine iterI h6 hok (fun o ho => hP o (by simp [ho])) hb hi hv fun u hu => ?_
      cases hb
      exact sub_prog hs (h7 u hu)
  | cat _ _ ih₁ ih₂ =>
    intro e' hi
    cases hi with
    | cat hi₁ hi₂ =>
      obtain ⟨vs, h1, h2⟩ := ih₁ (fun o ho => hA o (by simp [ho])) (fun o ho => hP o (by simp [ho])) _ hi₁
      obtain ⟨us, h3, h4⟩ := ih₂ (fun o ho => hA o (by simp [ho])) (fun o ho => hP o (by simp [ho])) _ hi₂
      refine ⟨vs ++ us, fun v hv => (List.mem_append.mp hv).elim (h1 v) (h3 v), ?_⟩
      refine reduce_trans (reduce_lift (fun e => .cat e _) (fun h => .stepExp_CAT_ctx1 h) h2) ?_
      exact reduce_trans (reduce_lift (fun e => .cat _ e) (fun h => .stepExp_CAT_ctx2 h) h4) (reduce_one .stepExp_CAT_list)

end

end RuleTr
