import Spec2MaudeLean.FunBd
import Spec2MaudeLean.FunRo

/-!
# Updates are evaluated (step H7 of `PLAN.md`)

`RecOk v`: every record in `v` has the fields of its type, without side conditions; a well-typed
value has this property (`wt_rec`). `Rd r p v`: the part of `r` at the path `p` is `v`. `UpdR r p c w`:
replacing it by `c` gives `w`. `upd_red`: then `r[p = C]` reduces to `w` if `C` reduces to `c`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store}

inductive RecOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) : Exp → Prop
  | num : RecOk Fresh Bi S (.num n)
  | bool : RecOk Fresh Bi S (.bool b)
  | text : RecOk Fresh Bi S (.text s)
  | tup (h : ∀ v ∈ vs, RecOk Fresh Bi S v) : RecOk Fresh Bi S (.tup vs)
  | list (h : ∀ v ∈ vs, RecOk Fresh Bi S v) : RecOk Fresh Bi S (.list vs)
  | opt (h : ∀ v ∈ o, RecOk Fresh Bi S v) : RecOk Fresh Bi S (.opt o)
  | inj (h : RecOk Fresh Bi S v) : RecOk Fresh Bi S (.inj t m v q)
  | str {efs : List ExpField} {tfs : List TypField} (hx : Holds Fresh Bi (.expandTyp S t (.struct tfs))) (hl : efs.length = tfs.length)
      (ha : ∀ i (h₁ : i < efs.length) (h₂ : i < tfs.length), efs[i].a = tfs[i].a) (hq : ∀ f ∈ tfs, f.tp.qp = trueqpr)
      (h : ∀ f ∈ efs, RecOk Fresh Bi S f.e) : RecOk Fresh Bi S (.str t efs)

theorem wt_rec (hG : GtS S) (h : WT Fresh Bi S t v) : gt S t = true → RecOk Fresh Bi S v := by
  induction h with
  | nat | int => exact fun _ => .num
  | bool => exact fun _ => .bool
  | text => exact fun _ => .text
  | list _ _ ih => exact fun h => .list fun v hv => ih v hv (by simpa [gt] using h)
  | none => exact fun _ => .opt (by simp)
  | some _ _ ih => exact fun h => .opt fun v hv => by cases hv; exact ih (by simpa [gt] using h)
  | tupNil => exact fun _ => .tup (by simp)
  | tupCons _ hs _ ih₁ ih₂ =>
    intro h
    simp only [gt, gtBs, Bool.and_eq_true] at h
    obtain ⟨a, b⟩ := subB (S := S) hs rfl (by simpa [gt] using h.2)
    cases ih₂ a with
    | tup h' => exact .tup (List.forall_mem_cons.mpr ⟨ih₁ h.1, h'⟩)
  | inj _ hx hm _ _ _ ih =>
    intro h
    cases hx with
    | expandTyp_def hr =>
      obtain ⟨a, b⟩ := vx_reach hG (red_reach hr) h
      simp only [gt, gtIs, gtD, gtCs_iff, Bool.and_eq_true] at a
      exact .inj (ih (a.2.1.2 _ hm))
  | str _ hx hl ha _ ih =>
    intro h
    have hx' := hx
    cases hx with
    | expandTyp_def hr =>
      obtain ⟨a, b⟩ := vx_reach hG (red_reach hr) h
      simp only [gt, gtIs, gtD, gtFs_iff, Bool.and_eq_true] at a
      refine .str hx' hl (fun i h₁ h₂ => (ha i h₁ h₂).1) (fun f hf => (a.2.1.2 f hf).2) fun f hf => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact ih i hi (hl ▸ hi) (a.2.1.2 _ (List.getElem_mem _)).1
  | conv _ hr _ ih =>
    intro h
    obtain ⟨a, b⟩ := vx_reach hG (red_reach hr) h
    exact ih a

/-! ## Reading -/

inductive Rd (r : Exp) : Path → Exp → Prop
  | root : Rd r .root r
  | dot {fs : List ExpField} {f : ExpField} {n : ℕ} (h : Rd r p (.str t fs)) (hu : (fs.map (·.a)).Nodup) (hn : fs[n]? = some f) (ha : f.a = a) : Rd r (.dot p a) f.e
  | idx {vs : List Exp} {n : ℕ} (h : Rd r p (.list vs)) (hn : vs[n]? = some v) : Rd r (.idx p (.num (.nat n))) v

theorem Rd.val (h : Rd r p v) (hr : IsVal r) : IsVal v := by
  induction h with
  | root => exact hr
  | dot _ _ hn _ ih => cases ih with | str _ _ _ hv => exact hv _ (List.mem_of_getElem? hn)
  | idx _ hn ih => cases ih with | list _ hv => exact hv _ (List.mem_of_getElem? hn)

theorem Rd.recOk (h : Rd r p v) (hr : RecOk Fresh Bi S r) : RecOk Fresh Bi S v := by
  induction h with
  | root => exact hr
  | dot _ _ hn _ ih => cases ih with | str _ _ _ _ hv => exact hv _ (List.mem_of_getElem? hn)
  | idx _ hn ih => cases ih with | list hv => exact hv _ (List.mem_of_getElem? hn)

theorem Rd.step (h : Rd r p v) (hr : IsVal r) : Holds Fresh Bi (.stepExp S (.acc r p) (some v)) := by
  induction h with
  | root => exact .stepExp_ACC_ROOT
  | dot h _ hn ha ih => cases h.val hr with | str _ _ hq hv => exact .stepExp_ACC_DOT ih hq hv hn ha
  | idx h hn ih =>
    cases h.val hr with
    | list _ hv => obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.mp hn; exact .stepExp_ACC_IDX_inb ih hv h1 hn

/-! ## Updating -/

inductive UpdR (r : Exp) : Path → Exp → Exp → Prop
  | root : UpdR r .root c c
  | dot {fs : List ExpField} {n : ℕ} (h : Rd r p (.str t fs)) (hu : (fs.map (·.a)).Nodup) (hn : n < fs.length) (ha : fs[n].a = a)
      (h' : UpdR r p (.str t (fs.set n (.mk a c (some trueqpr)))) w) : UpdR r (.dot p a) c w
  | idx {vs : List Exp} (h : Rd r p (.list vs)) (hn : n < vs.length) (h' : UpdR r p (.list (vs.set n c)) w) : UpdR r (.idx p (.num (.nat n))) c w

theorem list_set_red {vs : List Exp} {n : ℕ} (hv : ∀ v ∈ vs, IsVal v) (hn : n < vs.length) (hC : Red Fresh Bi S C c) :
    Red Fresh Bi S (.list (vs.set n C)) (.list (vs.set n c)) := by
  refine ⟨.list _ fun v h => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set h with h | rfl
    exacts [hv v h, hC.1]
  · refine reduce_lift (fun e => .list (vs.set n e)) (fun {e e'} h => ?_) hC.2
    have := Holds.stepExp_LIST_ctx (Fresh := Fresh) (Bi := Bi) (S := S) (es := vs.set n e) (n := n) (by simp [hn]) h
    simpa using this

theorem str_set_red {fs : List ExpField} {n : ℕ} (hr : RecOk Fresh Bi S (.str t fs)) (hv : IsVal (.str t fs)) (hn : n < fs.length) (ha : fs[n].a = a)
    (hC : Red Fresh Bi S C c) : Red Fresh Bi S (.str t (fs.set n (.mk a C none))) (.str t (fs.set n (.mk a c (some trueqpr)))) := by
  cases hv with
  | str _ _ hq hv =>
  cases hr with
  | @str _ _ tfs hx hl hat hqt _ =>
    refine ⟨.str _ _ (fun f h => ?_) (fun f h => ?_), ?_⟩
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      exacts [hq f h, rfl]
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      exacts [hv f h, hC.1]
    · refine reduce_trans (reduce_lift (fun e => .str t (fs.set n (.mk a e none))) (fun {e e'} h => ?_) hC.2) (reduce_one ?_)
      · have := Holds.stepExp_STR_ctx2 (Fresh := Fresh) (Bi := Bi) (S := S) (t := t) (efs := fs.set n (.mk a e none)) (n := n) (ef := .mk a e none) (by simp [hn])
          (.stepExpfield_ctx1 h)
        simpa using this
      · have hq' : ∀ i (h : i < fs.length), fs[i].qp = some trueqpr := fun i h => hq _ (List.getElem_mem _)
        have := Holds.stepExp_STR (Fresh := Fresh) (Bi := Bi) (S := S) (efs := fs.set n (.mk a c none)) (qps := List.replicate fs.length trueqpr) hx
          (by simpa using hl) (by simp) (fun i h₁ h₂ => ?_) ⟨.mk a c none, List.mem_iff_getElem.mpr ⟨n, by simpa using hn, by simp⟩, rfl⟩ (fun i h₁ h₂ h₃ => ?_)
        · convert this using 4
          refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
          simp only [List.length_set] at h₁
          simp only [List.getElem_zipWith, List.getElem_set, List.getElem_replicate]
          split
          · rfl
          · have := hq' i h₁
            generalize fs[i] = f at this ⊢
            obtain ⟨x, e, q⟩ := f
            simp only [ExpField.qp] at this; subst this; rfl
        · simp only [List.length_set] at h₁
          rw [← hat i h₁ h₂, List.getElem_set]; split
          · rename_i h; subst h; exact ha.symm
          · rfl
        · show SubstR Fresh (.quantprems _ (tfs[i]'h₂).tp.qp _)
          rw [hqt _ (List.getElem_mem _), List.getElem_replicate]
          exact .quantprems .refreshParams_nil (noCap_nil _) rfl (fun _ h => by simp at h) rfl (fun _ h => by simp at h)

/-- **The update is evaluated.** -/
theorem upd_red (hv : IsVal r) (hr : RecOk Fresh Bi S r) (h : UpdR r p c w) : ∀ {C}, Red Fresh Bi S C c → Red Fresh Bi S (.upd r p C) w := by
  induction h with
  | root => intro C hC; exact ⟨hC.1, .reduceExp_step (.stepExp_UPD_ROOT hv) hC.2⟩
  | dot h hu hn ha _ ih =>
    intro C hC
    have h1 := h.val hv
    obtain ⟨h2, h3⟩ := ih (str_set_red (h.recOk hr) h1 hn ha hC)
    cases h1 with
    | str _ _ hq hv' => exact ⟨h2, .reduceExp_step (.stepExp_UPD_DOT (h.step hv) hq hv' (List.getElem?_eq_getElem hn) ha) h3⟩
  | idx h hn _ ih =>
    intro C hC
    cases h.val hv with
    | list _ hv' =>
      obtain ⟨h2, h3⟩ := ih (list_set_red hv' hn hC)
      exact ⟨h2, .reduceExp_step (.stepExp_UPD_IDX_inb (h.step hv) hv' hn) h3⟩

/-! ## The indices -/

theorem path_lift {F : Path → Path} (hF : ∀ {a b}, Holds Fresh Bi (.stepPath S a (some b)) → Holds Fresh Bi (.stepPath S (F a) (some (F b)))) {p q : Path}
    (h : Relation.ReflTransGen (fun a b => Holds Fresh Bi (.stepPath S a (some b))) p q) :
    Relation.ReflTransGen (fun a b => Holds Fresh Bi (.stepPath S a (some b))) (F p) (F q) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hF h)

theorem path_red : ∀ {p : Path} {is : List Exp} {ns : List ℕ}, is.length = (idxs p).length → ns.length = is.length →
    (∀ i (a : i < is.length) (b : i < ns.length), Holds Fresh Bi (.reduceExp S is[i] (some (.num (.nat ns[i]))))) →
    Relation.ReflTransGen (fun a b => Holds Fresh Bi (.stepPath S a (some b))) (reIdx p is) (reIdx p (ns.map fun n => .num (.nat n)))
  | .root, _, _, _, _, _ => .refl
  | .idx p _, i :: is, n :: ns, hl, hl', h => by
    have h1 := path_red (p := p) (is := is) (ns := ns) (by simpa [idxs] using hl) (by simpa using hl') fun j a b => h (j + 1) (by simpa using a) (by simpa using b)
    have h0 := h 0 (by simp) (by simp)
    simp only [reIdx, List.map_cons]
    refine .trans (path_lift (F := fun q => Path.idx q i) (fun h => .stepPath_IDX_ctx1 h) h1) ?_
    exact red_star (f := fun e => Path.idx _ e) (fun h => .stepPath_IDX_ctx2 h) h0
  | .slice p _ _, i :: j :: is, n :: m :: ns, hl, hl', h => by
    have h1 := path_red (p := p) (is := is) (ns := ns) (by simpa [idxs] using hl) (by simpa using hl') fun j a b => h (j + 2) (by simpa using a) (by simpa using b)
    have h0 := h 0 (by simp) (by simp)
    have h0' := h 1 (by simp) (by simp)
    simp only [reIdx, List.map_cons]
    refine .trans (path_lift (F := fun q => Path.slice q i j) (fun h => .stepPath_SLICE_ctx1 h) h1) ?_
    refine .trans (red_star (f := fun e => Path.slice _ e j) (fun h => .stepPath_SLICE_ctx2 h) h0) ?_
    exact red_star (f := fun e => Path.slice _ _ e) (fun h => .stepPath_SLICE_ctx3 h) h0'
  | .dot p a, is, ns, hl, hl', h =>
    path_lift (F := fun q => Path.dot q a) (fun h => .stepPath_DOT_ctx h) (path_red (p := p) hl hl' h)
  | .the p, is, ns, hl, hl', h =>
    path_lift (F := fun q => Path.the q) (fun h => .stepPath_THE_ctx h) (path_red (p := p) hl hl' h)
  | .proj p m, is, ns, hl, hl', h =>
    path_lift (F := fun q => Path.proj q m) (fun h => .stepPath_PROJ_ctx h) (path_red (p := p) hl hl' h)
  | .idx .., [], _, h, _, _ | .slice .., [], _, h, _, _ | .slice .., [_], _, h, _, _ => by simp [idxs] at h
  | .idx .., _ :: _, [], _, h, _ | .slice .., _ :: _ :: _, [], _, h, _ | .slice .., _ :: _ :: _, [_], _, h, _ => by simp at h
where
  red_star {f : Exp → Path} (hf : ∀ {e e'}, Holds Fresh Bi (.stepExp S e (some e')) → Holds Fresh Bi (.stepPath S (f e) (some (f e')))) {e r : Exp}
      (h : Holds Fresh Bi (.reduceExp S e (some r))) : Relation.ReflTransGen (fun a b => Holds Fresh Bi (.stepPath S a (some b))) (f e) (f r) := by
    generalize hj : J.reduceExp S e (some r) = j at h
    induction h generalizing e with
    | reduceExp_refl => cases hj; exact .refl
    | reduceExp_step h _ _ ih => cases hj; exact .head (hf h) (ih rfl)
    | _ => cases hj

theorem upd_path_red (h : Relation.ReflTransGen (fun a b => Holds Fresh Bi (.stepPath S a (some b))) p q) :
    Holds Fresh Bi (.reduceExp S (.upd e₁ p e₂) (some (.upd e₁ q e₂))) := by
  induction h with
  | refl => exact .reduceExp_refl
  | tail _ h ih => exact reduce_trans ih (reduce_one (.stepExp_UPD_ctx2 h))

/-! ## The only value -/

variable {L : List Id} {ρ : Id → Exp → Prop}

/-- Reading denotes the shape of the part. -/
theorem rd_den {is : List Exp} {ns : List ℕ} {y : Id} (hy : ∀ w, ρ y w → w = strip r) (p : Path) {v : Exp} (hl : is.length = is.length)
    (hn : ns.length = (idxs p).length) : (∀ i (a : i < (idxs p).length) (b : i < ns.length), ∀ w, Den Fresh Bi S L ρ (idxs p)[i] w → w = .num (.nat ns[i])) →
    Rd r (reIdx p (ns.map fun n => .num (.nat n))) v → ∀ w, Den Fresh Bi S L ρ (.acc (.var y) p) w → w = strip v := by
  match p with
  | .root =>
    intro _ h w hD
    cases h
    cases hD with
    | other h => simp [known] at h
    | root h => exact hy _ (den_var h)
  | .idx p i =>
    intro hi h w hD
    match ns, hn with
    | n :: ns, hn =>
      simp only [List.map_cons, reIdx] at h
      cases h with
      | idx h hv =>
        cases hD with
        | other h => simp [known] at h
        | idx hD hiD hnD =>
          have h1 := rd_den (is := is) (ns := ns) hy p hl (by simpa [idxs] using hn) (fun j a b => hi (j + 1) (by simpa [idxs] using a) (by simpa using b)) h _ hD
          have h2 := hi 0 (by simp [idxs]) (by simp) _ hiD
          simp only [strip, stripL_eq, Exp.list.injEq] at h1
          cases h2; subst h1
          simp only [List.getElem?_map, hv, Option.map_some, Option.some.injEq, List.getElem_cons_zero] at hnD
          exact hnD.symm
    | [], hn => simp [idxs] at hn
  | .dot p a =>
    intro hi h w hD
    simp only [reIdx] at h
    cases h with
    | dot h hu hf ha =>
      cases hD with
      | other h => simp [known] at h
      | dot hD hfD haD =>
        have h1 := rd_den (is := is) (ns := ns) hy p hl hn hi h _ hD
        simp only [strip, stripF_eq, Exp.str.injEq, true_and] at h1
        subst h1
        have := field_uniq (fs := List.map stripFd _) (by simpa [Function.comp_def, stripFd, ExpField.a] using hu) hfD
          (by rw [List.getElem?_map, hf]; rfl) (haD.trans (by simpa [stripFd, ExpField.a] using ha.symm))
        rw [this]; rfl
  | .the p | .proj p m => intro _ h; simp only [reIdx] at h; cases h
  | .slice p a b =>
    intro _ h
    match ns, hn with
    | [], hn => simp [idxs] at hn
    | [_], hn => simp [idxs] at hn
    | _ :: _ :: _, _ => simp only [List.map_cons, reIdx] at h; cases h

/-- The update denotes the shape of the new value. -/
theorem ud_updR {y : Id} (hy : ∀ w, ρ y w → w = strip r) (p : Path) {ns : List ℕ} {c w : Exp}
    (hn : ns.length = (idxs p).length) : (∀ i (a : i < (idxs p).length) (b : i < ns.length), ∀ w, Den Fresh Bi S L ρ (idxs p)[i] w → w = .num (.nat ns[i])) →
    UpdR r (reIdx p (ns.map fun n => .num (.nat n))) c w → ∀ w', UD Fresh Bi S L ρ (.var y) p (strip c) w' → w' = strip w := by
  match p with
  | .root => intro _ h w' hD; cases h; exact ud_root.mp hD
  | .idx p i =>
    intro hi h w' hD
    match ns, hn with
    | n :: ns, hn =>
      simp only [List.map_cons, reIdx] at h
      have hi' := fun j a b => hi (j + 1) (by simpa [idxs] using a) (by simpa using b)
      cases h with
      | idx hr hv h =>
        obtain ⟨l, m, h1, h2, h3, h4⟩ := ud_idx.mp hD
        have h5 := rd_den (is := []) (ns := ns) hy p rfl (by simpa [idxs] using hn) hi' hr _ h1
        have h6 := hi 0 (by simp [idxs]) (by simp) _ h2
        simp only [strip, stripL_eq, Exp.list.injEq] at h5
        cases h6; subst h5
        refine ud_updR hy p (by simpa [idxs] using hn) hi' h _ ?_
        simpa [strip, stripL_eq, List.map_set] using h4
    | [], hn => simp [idxs] at hn
  | .dot p a =>
    intro hi h w' hD
    simp only [reIdx] at h
    cases h with
    | @dot _ _ _ _ _ fs n hr hu hv ha h =>
      obtain ⟨t', fs', k, f, h1, h2, h3, h4⟩ := ud_dot.mp hD
      have h5 := rd_den (is := []) (ns := ns) hy p rfl hn hi hr _ h1
      simp only [strip, stripF_eq, Exp.str.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine ud_updR hy p hn hi h _ ?_
      have hk : k = n := by
        obtain ⟨h6, h7⟩ := List.getElem?_eq_some_iff.mp h2
        simp only [List.length_map] at h6
        have h8 : fs[k].a = fs[n].a := by
          rw [ha, ← h3, ← h7]; simp [stripFd, ExpField.a]
        exact nodup_get (L := fs.map (·.a)) hu (h₁ := by simpa using h6) (h₂ := by simpa using hv) (by simpa using h8)
      subst hk
      simpa [strip, stripF_eq, List.map_set, stripFd, ExpField.a, ExpField.e] using h4
  | .the p | .proj p m => intro _ h; simp only [reIdx] at h; cases h
  | .slice p a b =>
    intro _ h
    match ns, hn with
    | [], hn => simp [idxs] at hn
    | [_], hn => simp [idxs] at hn
    | _ :: _ :: _, _ => simp only [List.map_cons, reIdx] at h; cases h

end

end RuleTr
