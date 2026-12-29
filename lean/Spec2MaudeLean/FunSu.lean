import Spec2MaudeLean.FunLn

/-!
# The sum of a list (step H7 of `PLAN.md`)

    f([])          = 0            eq g(nil) = 0 .
    f([n] ++ ns*)  = n + f(ns*)   eq g(#_(N) NS) = N + g(NS) .

`su_correct`: the definition has the same results in Maude. `suC`: the test; `checked_su`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

abbrev nE (k : ℕ) : Exp := .num (.nat k)

def suA : Clause := .mk [] ([Exp.list []].map .exp) (.mk (nE 0) [])
def suB (f n ns z z' : Id) (τ : Typ) : Clause :=
  .mk [.exp n τ, .exp ns (.iter τ .star)] ([Exp.cat (.list [.var n]) (xsP z ns natT)].map .exp) (.mk (.bin (.num .add) (.var n) (.call f [.exp (xsP z' ns natT)])) [])

/-- `nat`, or a name for it. -/
def NatN (S : Store) (τ : Typ) : Prop := τ = natT ∨ ∃ x, τ = .var x [] ∧ lookupTyp S x = some ⟨[], [.mk [] [] (.alias_ natT)]⟩

theorem strip_nE (ks : List ℕ) : (ks.map nE).map strip = ks.map nE := by simp [nE, strip, Function.comp_def]
theorem nE_inv {vs : List Exp} {ks : List ℕ} (h : vs.map strip = ks.map nE) : vs = ks.map nE := by
  obtain ⟨h1, h2⟩ : vs.length = ks.length ∧ ∀ i (a : i < vs.length) (b : i < ks.length), strip vs[i] = nE ks[i] := by
    have hl : vs.length = ks.length := by simpa using congrArg List.length h
    exact ⟨hl, fun i a b => by have := congrArg (·[i]?) h; simpa [a, b] using this⟩
  exact List.ext_getElem (by simpa using h1) fun i a b => by rw [List.getElem_map]; exact strip_num_inv (h2 i a (by omega))

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

theorem natN_ty (h : NatN S τ) : TyOk S τ := by
  rcases h with rfl | ⟨x, rfl, h⟩
  exacts [.op _, .nul h]

theorem natN_ok (h : NatN S τ) (k : ℕ) : Holds Fresh Bi (.okExp (storeenv S) (nE k) τ) ∧ ValOf S τ (nE k) := by
  rcases h with rfl | ⟨x, rfl, h⟩
  · exact ⟨.okExp_NAT, .nat k⟩
  · refine ⟨.okExp_conv .okExp_NAT (.eqTyp ?_ .reduceTyp_refl), .syn h (by simp) (List.mem_singleton.mpr rfl) (.nat k)⟩
    exact .reduceTyp_step (.stepTyp_VAR_apply h) (.reduceTyp_step .stepTyp_MATCH_alias .reduceTyp_refl)

theorem cl_nE (k : ℕ) : Cl Fresh (nE k) := .exp_num
theorem isVal_nE (ks : List ℕ) : IsVal (.list (ks.map nE)) := .list _ (by simp only [List.mem_map]; rintro _ ⟨k, -, rfl⟩; exact .num _)
theorem natN_var (h : NatN S τ) (k : ℕ) : VarOk Fresh Bi S τ (nE k) := ⟨.num _, (natN_ok h k).1, (natN_ok (Fresh := Fresh) (Bi := Bi) h k).2, cl_nE k⟩
theorem natN_list (h : NatN S τ) (ks : List ℕ) : VarOk Fresh Bi S (.iter τ .star) (.list (ks.map nE)) := by
  have hm : ∀ {P : Exp → Prop}, (∀ k, P (nE k)) → ∀ e ∈ ks.map nE, P e := fun h e he => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp he; exact h k
  exact ⟨isVal_nE ks, .okExp_LIST (hm fun k => (natN_ok h k).1) (tyOk_okTyp (natN_ty h)), .list (hm fun k => (natN_ok (Fresh := Fresh) (Bi := Bi) h k).2), cl_mk (hm cl_nE)⟩

/-- **The only result is the sum.** -/
theorem su_sound {f n ns z z' : Id} {ps : List Param} {τ t : Typ} (hx : lookupFun S f = some ⟨ps, t, [suA, suB f n ns z z' τ]⟩) (h1 : n ≠ ns) :
    ∀ (ks : List ℕ) {L ρ w}, Den Fresh Bi S L ρ (.match_ [.exp (.list (ks.map nE))] [suA, suB f n ns z z' τ]) w → w = nE ks.sum := by
  letI F : Flag := ⟨True⟩
  have key : ∀ (N : ℕ) (ks : List ℕ), ks.length = N → ∀ {L ρ w}, Den Fresh Bi S L ρ (.match_ [.exp (.list (ks.map nE))] [suA, suB f n ns z z' τ]) w → w = nE ks.sum := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro ks hN L ρ w hD
      have hd := isVal_data (isVal_nE ks)
      have hst : strip (.list (ks.map nE)) = .list (ks.map nE) := by simp only [strip, stripL_eq]; rw [strip_nE]
      refine cs_sound (F := F) (ws := [.list (ks.map nE)]) (Q := fun w => w = nE ks.sum) trivial (by simpa using hd) (as := [.list (ks.map nE)])
        ⟨by simpa using ⟨core_of_data hd, wn_val _ _ le_rfl (isVal_nE ks), (data_ish shT hd).2⟩, by simpa [hst] using (data_ish shT hd).1⟩ ?_ hD
      refine .cons (qs := []) ⟨by simp, by simp [nm], rfl, by simp [pt, ptL, wn, wnL], by simp [pvs, pvsL], by simp [pvs, pvsL], by simp [nE, nom], by simp [IfE], .inr rfl⟩ (fun η _ hM L ρ _ _ w hD₁ => ?_) fun _ => ?_
      · have : ks = [] := by simpa [MtW, ish, ishL] using hM
        subst this; rw [hD₁.data_eq rfl]; rfl
      refine .cons ⟨by simp [isExpParam], by simpa [nm, Param.name] using h1, rfl, ?_, by simpa [xsP, pvs, pvsL, pvsE] using h1, by simp [xsP, pvs, pvsL, pvsE, nm, Param.name], by simp [xsP, nom, nomA, nomI, nomE], by simp [IfE], .inr rfl⟩ (fun η hη hM L ρ hr _ w hB => ?_) fun _ => .nil
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨by simp [xsP, pt, ptL, ptE, itP, idB, neI], ⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩, trivial⟩⟩
      · have hM : ish η (.cat (.list [.var n]) (xsP z ns natT)) = .list (ks.map nE) := by simpa [MtW] using hM
        obtain ⟨us, k1, k2⟩ := cat_match hM
        cases ks with
        | nil => simp at k2
        | cons k ks =>
          simp only [List.map_cons, List.cons.injEq] at k2
          obtain ⟨e1, rfl⟩ := k2
          cases hB with
          | other h => simp [known] at h
          | binNum g1 g2 g3 =>
            have e2 := (hr n (by simp [nm, Param.name]) _ (den_var g1)).trans e1.symm
            obtain ⟨vs', _, q2, _, _, q3⟩ := den_call1 hx (by simp) (us := ks.map nE) (fun w hD => den_xs (fun w hw => by rw [← k1]; exact hr ns (by simp [nm, Param.name]) w hw) hD) g2
            obtain rfl := nE_inv q2
            have e3 := ih ks.length (by simp at hN; omega) ks rfl q3
            cases e2; cases e3
            simp only [numbin, Option.some.injEq] at g3; subst g3; simp
  exact fun ks => key _ ks rfl

/-- **The call evaluates to the sum.** -/
theorem su_complete (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs) {f n ns z z' : Id} {ps : List Param} {τ t : Typ} (hx : lookupFun S f = some ⟨ps, t, [suA, suB f n ns z z' τ]⟩)
    (h1 : n ≠ ns) (hτ : NatN S τ) : ∀ ks : List ℕ, HasR Fresh Bi S (nE ks.sum) (.call f [.exp (.list (ks.map nE))])
  | [] => by
    have h0 : IsVal (.list []) := .list _ (by simp)
    refine .step (.stepExp_CALL_apply hx fun e he => by simp at he; subst he; exact h0) ?_
    have hB : RnB Fresh Bi S (nE 0) (fun e => e = nE 0) := by
      refine ⟨fun e he => ?_, fun e he => ?_⟩ <;> subst he
      exacts [⟨_, .exp_num, rfl⟩, ⟨_, .val (.num _), rfl⟩]
    exact match_elim hB 1 [.list []] [.list []] _ _ rfl rfl (fun i a b => by simp at a; subst a; exact strip_sameVal h0 h0 rfl) (fun v hv => by rw [List.mem_singleton.mp hv]; exact h0) (fun v hv => by rw [List.mem_singleton.mp hv]; exact h0) rfl
  | k :: ks => by
    have ih := su_complete hF hx h1 hτ ks
    have hvs := isVal_nE (k :: ks)
    have h0 : IsVal (.list []) := .list _ (by simp)
    have hus := natN_list (Fresh := Fresh) (Bi := Bi) hτ ks
    refine .step (.stepExp_CALL_apply hx fun e he => by simp at he; subst he; exact hvs) ?_
    refine .step (match_fail_step (vs := [.list ((k :: ks).map nE)]) (qs := [.list []]) (r := nE 0) rfl (by simpa using hvs) (fun v hv => by rw [List.mem_singleton.mp hv]; exact h0) (i := 0) (by simp) (by simp) ?_) ?_
    · intro hs; have := sameVal_strip hs; simp [strip, stripL] at this
    let η : Id → Exp := fun x => if x = n then nE k else .list (ks.map nE)
    have e1 : η n = nE k := by simp [η]
    have e2 : η ns = .list (ks.map nE) := by simp [η, Ne.symm h1]
    obtain ⟨l1, l2⟩ := vals_two (t₁ := τ) (t₂ := .iter τ .star) (η := η) h1
    rw [e1] at l1; rw [e2] at l2
    obtain ⟨z₁, hz₁, -⟩ := hF []
    have hnv : ∀ x, (x, Exp.var z₁) ∉ (vals [(n, τ), (ns, .iter τ .star)] η).exp := by
      intro x h; obtain ⟨-, h⟩ := vals_mem.mp h
      simp only [η] at h; split at h <;> cases h
    have hxs : SubstR Fresh (.exp (vals [(n, τ), (ns, .iter τ .star)] η) (.var ns) (.list (ks.map nE))) := .exp_VAR_subst l2.mem l2
    have hpp : SubstR Fresh (.exp (vals [(n, τ), (ns, .iter τ .star)] η) (.var n) (nE k)) := .exp_VAR_subst l1.mem l1
    have hnt : TyOk S natT := .op _
    have hrc := rn_call (Bi := Bi) hF (τe := natT) hnt hus.2.2.2 ih
    have hB : RnB Fresh Bi S (nE (k :: ks).sum) (fun e => ∃ z, e = .bin (.num .add) (nE k) (.call f [.exp (xsI z natT (.list (ks.map nE)))])) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨z, rfl⟩
        obtain ⟨e', h2, z', rfl⟩ := hrc.ex _ ⟨z, rfl⟩
        exact ⟨_, .exp_BIN .exp_num h2, z', rfl⟩
      · rintro _ ⟨z, rfl⟩
        obtain ⟨r, ⟨-, h3⟩, h4⟩ := hrc.rd _ ⟨z, rfl⟩
        obtain rfl := strip_num_inv h4
        refine ⟨nE (k :: ks).sum, ⟨.num _, reduce_trans (reduce_lift (fun e => .bin (.num .add) (nE k) e) (fun h => .stepExp_BIN_ctx2 h) h3) (reduce_one (.stepExp_BIN_NUM ?_))⟩, rfl⟩
        simp [numbin]
    refine guess_two (η := η) (P' := .cat (.list [nE k]) (xsI z₁ natT (.list (ks.map nE)))) (b' := .bin (.num .add) (nE k) (.call f [.exp (xsI z₁ natT (.list (ks.map nE)))])) (prs' := []) h1 (natN_ty hτ) (.iter (by simp) (natN_ty hτ))
      (by rw [e1]; exact natN_var hτ k) (by rw [e2]; exact hus) (.exp_CAT (list1_sub hpp) (xs_sub hz₁ hnt rfl hnv hxs)) ?_ (red_cat .reduceExp_refl (xs_red hF z₁ natT _)) hvs hvs (strip_sameVal hvs hvs rfl) .reducePrems_refl ?_
    · exact .expprems .refreshPrems_nil (by rw [subst_app_nil']; exact .exp_BIN hpp (call1_sub rfl (xs_sub hz₁ hnt rfl hnv hxs))) rfl (fun _ h => by simp at h)
    · exact match_elim hB 1 [_] [_] [] _ rfl rfl (fun i a b => by simp at a; subst a; exact strip_sameVal hvs hvs rfl) (by simpa using hvs) (by simpa using hvs) ⟨z₁, rfl⟩

end

/-! ## Maude -/

structure SuM (M : Module) (R : Rep) (g : Name) : Prop where
  cl : R.clsOf natT = .native
  e1 : ∃ q ∈ M.eqs, ¬ IsOwise q ∧ q.lhs = .app g [R.nilT] ∧ q.rhs = natLit 0 ∧ q.cond = []
  e2 : ∃ q ∈ M.eqs, ∃ X Y, X ≠ Y ∧ ¬ IsOwise q ∧ q.lhs = .app g [.app "__" [.app "#_" [.var X "Nat"], .var Y STs]] ∧ q.rhs = .app "_+_" [.var X "Nat", .app g [.var Y STs]] ∧ q.cond = []
  ks : isKind STs = false

section
variable {M : Module} {E : Engine} {R : Rep} {K : List Name} {T : SrtT} {A : List Id} {g : Name}

theorem su_star (hM : WrM M E R K T A) (h : SuM M R g) : ∀ (vs : List Exp) (ts : List Term), vs.length = ts.length →
    (∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem natT vs[i] ts[i]) →
    ∃ ks : List ℕ, vs = ks.map nE ∧ EqStar M E (.app g [seqOf "__" R.nilT ts]) (natLit ks.sum)
  | [], ts, hl, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    obtain ⟨q, hq, ho, h1, h2, h3⟩ := h.e1
    obtain ⟨c, s, hc⟩ := hM.bd.sk.hN.constE
    have := EqTop.ordinary (E := E) (t := .app g [R.nilT]) (σ := []) (σ' := []) hq ho ⟨⟨substOk_nil, fun x => by rw [h1, hc]; simp [Term.vars, Term.varsL]⟩, by rw [h1, hc]; exact .refl⟩ (by rw [h3]; exact .nil)
    rw [h2, subst_natLit] at this
    exact ⟨[], rfl, .step (.top this) (.ax .refl)⟩
  | v :: vs, t :: ts, hl, henc => by
    have hN := hM.bd.sk.hN
    obtain ⟨ks, rfl, h3⟩ := su_star hM h vs ts (by simpa using hl) fun i a b => by
      have := henc (i + 1) (by simpa using a) (by simpa using b)
      rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this
    have he := henc 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at he
    have hts : ∀ u ∈ t :: ts, HasSort M u RuleTr.STs := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; exact (enc_sort hM.bd.srt (henc i (by omega) hi)).2.up hN.up
    have hrest : HasSort M (seqOf "__" R.nilT ts) RuleTr.STs := hN.sm.seqSort fun u hu => hts u (.tail _ hu)
    have hcons := hN.consAx (hts t (.head _)) fun u hu => hts u (.tail _ hu)
    obtain ⟨k, rfl, rfl⟩ : ∃ k, v = nE k ∧ t = .app "#_" [natLit k] := by
      cases he with
      | elemNat _ h => cases h; exact ⟨_, rfl, rfl⟩
      | elemSeq hc | elemOther hc => rw [h.cl] at hc; cases hc
    obtain ⟨q, hq, X, Y, hne, ho, e1, e2, e3⟩ := h.e2
    have hX : Term.subst [((X, "Nat"), natLit k), ((Y, STs), seqOf "__" R.nilT ts)] (.var X "Nat") = natLit k := by simp [Term.subst, Subst.lookup]
    have hY : Term.subst [((X, "Nat"), natLit k), ((Y, STs), seqOf "__" R.nilT ts)] (.var Y STs) = seqOf "__" R.nilT ts := by simp [Term.subst, Subst.lookup, Ne.symm hne]
    have := EqTop.ordinary (E := E) (t := .app g [seqOf "__" R.nilT (.app "#_" [natLit k] :: ts)]) (σ := [((X, "Nat"), natLit k), ((Y, STs), seqOf "__" R.nilT ts)]) (σ' := [((X, "Nat"), natLit k), ((Y, STs), seqOf "__" R.nilT ts)]) hq ho
      ⟨⟨substOk_cons (hN.natS k) (hN.nk (by simp)) (by decide) (substOk_cons hrest h.ks (by decide) substOk_nil), fun x => by rw [e1]; simp [Term.vars, Term.varsL]⟩, by
        rw [e1]; simp only [Term.subst, Term.substs] at hX hY ⊢; rw [hX, hY]; exact .cong (xs := []) (ys := []) hcons⟩ (by rw [e3]; exact .nil)
    refine ⟨k :: ks, rfl, .step (.top this) ?_⟩
    rw [e2]; simp only [Term.subst, Term.substs] at hX hY ⊢; rw [hX, hY]
    refine (star2 (.ax .refl) h3).trans' ?_
    simpa using star_bi (hN.hk.nat_add k ks.sum)

end

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}

theorem su_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) {x p₀ n ns z z' : Id} {f : Name × Name} {τ : Typ}
    (hx : lookupFun S x = some ⟨[.exp p₀ (.iter natT .star)], natT, [suA, suB x n ns z z' τ]⟩) (hin : Typ.iter natT .star ∈ c.inputTypes)
    (hL : SuM M R f.1) (h1 : n ≠ ns) (hτ : NatN S τ) : DefSame S M E fr bi c x f := by
  refine ⟨_, hx, by simp [isExpParam], fun y' t ht => by simp at ht; rw [ht.2]; exact hin, fun vs ts hl henc v => ?_⟩
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨-, hlt, hall⟩ := henc
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlt.symm
  have h0 : Enc R .own (.iter natT .star) l t := hv.hc ▸ hall 0 (by simp [paramTypes]) (by simp) (by simp)
  obtain ⟨es, ts, rfl, rfl, hle, he⟩ := enc_list_inv h0
  obtain ⟨ks, rfl, k3⟩ := su_star hv.wm hL es ts hle he
  have hcall : callTerm f [seqT R ts] = .app f.1 [seqOf "__" R.nilT ts] := by rw [seqT_seqOf]; rfl
  have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl k3 (Enc.nat (R := R) ks.sum)
  simp only [List.map_cons, List.map_nil, hcall]
  constructor
  · rintro - ⟨v', ⟨hr, hv'⟩, hs⟩
    have hD : Den fr bi S [] (fun _ _ => False) (.call x [.exp (.list (ks.map nE))]) (strip v') := den_reduce hr _ _ rfl (.data (isVal_data hv'))
    obtain ⟨vs', -, q2, _, _, q3⟩ := den_call1 hx (by simp) (us := ks.map nE) (fun w hw => by rw [hw.data_eq (isVal_data (isVal_nE ks))]; simp only [strip, stripL_eq]; rw [strip_nE]) hD
    obtain rfl := nE_inv q2
    refine hres.mpr (strip_sameVal (.num _) (sameVal_isVal hs hv') ?_)
    rw [sameVal_strip hs, su_sound hx h1 ks q3]; rfl
  · intro _ hmr
    obtain ⟨r, hr, hsr⟩ := su_complete (Bi := bi) hv.hF hx h1 hτ ks
    have hs := hres.mp hmr
    have hvl : IsVal v := by obtain ⟨_, _, _, _, _, he, _⟩ := hmr; rw [hv.hc] at he; exact enc_val he
    exact ⟨r, ⟨hr.2, hr.1⟩, strip_sameVal hvl hr.1 (by rw [← sameVal_strip hs, hsr]; rfl)⟩

end

/-! ## The test -/

structure SuD where
  p₀ : Id
  n : Id
  ns : Id
  z : Id
  z' : Id
  τ : Typ

def suIL (S : Store) (x : Id) : Option SuD :=
  match lookupFun S x with
  | some ⟨[.exp p₀ (.iter (.op (.num .nat)) .star)], .op (.num .nat), [.mk [] [.exp (.list [])] (.mk (.num (.nat 0)) []),
      .mk [.exp n t₁, .exp ns (.iter t₂ .star)] [.exp (.cat (.list [.var n₁]) (.iter (.var z₁) .star [.mk z₂ (.op (.num .nat)) (.var ns₁)]))]
        (.mk (.bin (.num .add) (.var n₂) (.call f [.exp (.iter (.var z₃) .star [.mk z₄ (.op (.num .nat)) (.var ns₂)])])) [])]⟩ =>
    if tyB t₂ t₁ && (n₁ == n && n₂ == n && ns₁ == ns && ns₂ == ns && z₂ == z₁ && z₄ == z₃ && f == x) then some ⟨p₀, n, ns, z₁, z₃, t₁⟩ else none
  | _ => none

theorem suIL_sound {S : Store} {x : Id} {d : SuD} (h : suIL S x = some d) : lookupFun S x = some ⟨[.exp d.p₀ (.iter natT .star)], natT, [suA, suB x d.n d.ns d.z d.z' d.τ]⟩ := by
  unfold suIL at h; split at h
  · rename_i h1
    split_ifs at h with h2
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨a, ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h2
    obtain rfl := tyB_eq a
    exact h1
  · cases h

def natNB (S : Store) : Typ → Bool
  | .op (.num .nat) => true
  | .var x [] => match lookupTyp S x with | some ⟨[], [.mk [] [] (.alias_ (.op (.num .nat)))]⟩ => true | _ => false
  | _ => false
theorem natNB_sound {S : Store} {τ : Typ} (h : natNB S τ = true) : NatN S τ := by
  unfold natNB at h; split at h
  · exact .inl rfl
  · split at h
    · rename_i h1; exact .inr ⟨_, rfl, h1⟩
    · cases h
  · cases h

def suE1 (R : Rep) (g : Name) (q : Stmt) : Bool := tEq q.lhs (.app g [R.nilT]) && tEq q.rhs (natLit 0) && q.cond.isEmpty && !q.attrs.any Check.isOwiseB
def suE2 (g : Name) (q : Stmt) : Bool := match lfL2 g "#_" q.lhs with
  | some (X, s, Y) => X != Y && s == "Nat" && tEq q.rhs (.app "_+_" [.var X "Nat", .app g [.var Y STs]]) && q.cond.isEmpty && !q.attrs.any Check.isOwiseB
  | none => false

def suTests (v : Ev) (inputs : List Typ) (g : Name) (d : SuD) : List (String × Bool) :=
  [("params", inputs.any (tyB · (.iter natT .star))), ("names", d.n != d.ns), ("type", natNB v.S d.τ), ("class", isNative v.R natT),
   ("eqs", v.M.eqs.any (suE1 v.R g) && v.M.eqs.any (suE2 g)), ("sorts", !isKind STs)]
def suC (v : Ev) (inputs : List Typ) (x : Id) (g : Name) : Option SuD := (suIL v.S x).bind fun d => if (suTests v inputs g d).all (·.2) then some d else none

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_su {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : SuD} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : suC (mkEv (FromIL.storeOf F) M R) c.inputTypes x f.1 = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) : DefSame (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, -, -⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  simp only [suTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h3
  obtain ⟨a, b, c1, d1, ⟨e1, e2⟩, k⟩ := h3
  obtain ⟨τ', h4, h5⟩ := List.any_eq_true.mp a
  refine su_correct henv (suIL_sound h1) (by rw [← tyB_eq h5]; exact h4) ⟨isNative_iff.mp d1, ?_, ?_, k⟩ b (natNB_sound c1)
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp e1
    simp only [suE1, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
    exact ⟨q, hq, not_owise h.2, (tEq_iff _ _).mp h.1.1.1, (tEq_iff _ _).mp h.1.1.2, h.1.2⟩
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp e2
    unfold suE2 at h; split at h
    · rename_i X s Y hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, bne_iff_ne, ne_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨a, rfl⟩, b⟩, c⟩, d⟩ := h
      exact ⟨q, hq, X, Y, a, not_owise d, lfL2_eq hl, (tEq_iff _ _).mp b, c⟩
    · cases h

end RuleTr
