import Spec2MaudeLean.FunRg

/-!
# A constant record of numbers with a range (step H7 of `PLAN.md`)

    f = {a_1 k_1, ..., a_n k_n}      eq g = {field(a_1, #(k_1)) ; ...} .

`rc_correct`: the definition has the same results in Maude. `rcC`: the test; `checked_rc`.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- A field with the number `k` of the type `t`, which stands for `uN(n)`. -/
structure RcF where
  a : Formal.Atom
  t : Typ
  m : Mixop
  k : ℕ
  n : ℕ

def RcF.src (f : RcF) : ExpField := .mk f.a (.inj f.t f.m (.tup [nE f.k]) none) none
def RcF.mid (f : RcF) : ExpField := .mk f.a (.inj f.t f.m (.tup [nE f.k]) (some trueqpr)) none
def RcF.val (f : RcF) : ExpField := .mk f.a (.inj f.t f.m (.tup [nE f.k]) (some trueqpr)) (some trueqpr)

theorem stripF_map (l : List RcF) : stripF (l.map RcF.src) = stripF (l.map RcF.val) := by
  induction l with
  | nil => rfl
  | cons f l ih => simp only [List.map_cons, RcF.src, RcF.val, stripF, ih, strip]
theorem isDataF_map (l : List RcF) : isDataF (l.map RcF.src) = true := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [List.map_cons, RcF.src, isDataF, ih, isData, isDataL]

theorem rc_flat (l : List RcF) : flatF (l.map RcF.src) = true := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [List.map_cons, RcF.src, flatF, ih, flat, flatL]

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store}

theorem rcF_red (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {t : Typ} : ∀ (l pre : List RcF), (∀ f ∈ l, RgT S f.m f.n f.t ∧ f.k + 1 ≤ 2 ^ f.n) →
    Holds fr bi (.reduceExp S (.str t (pre.map RcF.mid ++ l.map RcF.src)) (some (.str t (pre.map RcF.mid ++ l.map RcF.mid))))
  | [], _, _ => .reduceExp_refl
  | f :: l, pre, h => by
    obtain ⟨h1, h2⟩ := h f (.head _)
    have h3 := (rg_red (Bi := bi) hF h1 h2).2
    have h4 := reduce_lift (Fresh := fr) (Bi := bi) (S := S) (fun e => .str t (pre.map RcF.mid ++ .mk f.a e none :: l.map RcF.src)) (fun {e e'} h => by
      have := Holds.stepExp_STR_ctx2 (Fresh := fr) (Bi := bi) (S := S) (t := t) (efs := pre.map RcF.mid ++ .mk f.a e none :: l.map RcF.src) (n := (pre.map RcF.mid).length) (ef := .mk f.a e none) (by simp)
        (.stepExpfield_ctx1 h)
      simpa using this) h3
    refine reduce_trans h4 ?_
    have := rcF_red hF l (pre ++ [f]) (t := t) fun g hg => h g (.tail _ hg)
    simpa [RcF.mid] using this

/-- **The record evaluates to its value.** -/
theorem rc_red (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) {y : Id} {tfs : List TypField} {l : List RcF} (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.struct tfs)]⟩)
    (ha : l.map (·.a) = tfs.map (·.a)) (hq : ∀ f ∈ tfs, f.tp.qp = trueqpr) (hne : l ≠ []) (h : ∀ f ∈ l, RgT S f.m f.n f.t ∧ f.k + 1 ≤ 2 ^ f.n) :
    Red fr bi S (.str (.var y []) (l.map RcF.src)) (.str (.var y []) (l.map RcF.val)) := by
  have hl : l.length = tfs.length := by simpa using congrArg List.length ha
  refine ⟨.str _ _ (fun f hf => ?_) (fun f hf => ?_), reduce_trans (by simpa using rcF_red (bi := bi) hF (t := .var y []) l [] h) (reduce_one ?_)⟩
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hf; rfl
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hf; exact .inj _ _ _ (.tup _ (by simp only [List.mem_singleton, forall_eq]; exact .num _))
  · have := Holds.stepExp_STR (Fresh := fr) (Bi := bi) (S := S) (efs := l.map RcF.mid) (qps := List.replicate l.length trueqpr) (tfs := tfs)
      (.expandTyp_def (insts := []) (.reduceTyp_step (.stepTyp_VAR_apply hy) .reduceTyp_refl)) (by simpa using hl) (by simp) (fun i h₁ h₂ => ?_) ?_ (fun i h₁ h₂ h₃ => ?_)
    · convert this using 4
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_replicate]; rfl
    · have := congrArg (·[i]?) ha
      simp only [List.length_map] at h₁
      simpa [h₁, h₂, RcF.mid, ExpField.a] using this
    · obtain ⟨f, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨f.mid, by simp, rfl⟩
    · show SubstR fr (.quantprems _ (tfs[i]'h₂).tp.qp _)
      rw [hq _ (List.getElem_mem _), List.getElem_replicate]; exact subst_trueqpr _

end

section
variable {fr : Id → Prop} {bi : Builtins} {S : Store} {M : Module} {E : Engine} {c : Cert} {R : Rep} {K : List Name} {T : SrtT} {A Ns F' : List Id} {Q : TrP}

/-- **The definition has the same results.** -/
theorem rc_correct (hv : EnvOk S M E c R K T A Ns F' Q fr) {x y : Id} {f : Name × Name} {τ : Typ} {l : List RcF} {tfs : List TypField} {B : Term} {q : Stmt}
    (hx : lookupFun S x = some ⟨[], τ, [.mk [] [] (.mk (.str (.var y []) (l.map RcF.src)) [])]⟩) (hy : lookupTyp S y = some ⟨[], [.mk [] [] (.struct tfs)]⟩)
    (ha : l.map (·.a) = tfs.map (·.a)) (hqt : ∀ f ∈ tfs, f.tp.qp = trueqpr) (hne : l ≠ []) (h : ∀ f ∈ l, RgT S f.m f.n f.t ∧ f.k + 1 ≤ 2 ^ f.n)
    (hB : Enc R .own τ (.str (.var y []) (l.map RcF.val)) B)
    (hq : q ∈ M.eqs) (ho : ¬ IsOwise q) (hl : q.lhs = .const f.1 f.2) (hr : q.rhs = B) (hc : q.cond = []) : DefSame S M E fr bi c x f := by
  refine ⟨_, hx, by simp, fun y' t ht => by simp at ht, fun vs ts hlv henc v => ?_⟩
  obtain rfl := List.length_eq_zero_iff.mp hlv
  obtain ⟨-, hlt, -⟩ := henc
  obtain rfl := List.length_eq_zero_iff.mp hlt.symm
  have hstep : EqStar M E (callTerm f []) B := by
    have := EqTop.ordinary (E := E) (t := .const f.1 f.2) (σ := []) (σ' := []) hq ho ⟨⟨substOk_nil, fun x => by rw [hl]; simp [Term.vars]⟩, by rw [hl]; exact .refl⟩ (by rw [hc]; exact .nil)
    rw [hr, subst_nil] at this
    exact .step (.top this) (.ax .refl)
  have hd : isData (.str (.var y []) (l.map RcF.src)) = true := by simp only [isData]; exact isDataF_map l
  have hst : strip (.str (.var y []) (l.map RcF.src)) = strip (.str (.var y []) (l.map RcF.val)) := by simp only [strip, stripF_map]
  have hred := rc_red (bi := bi) hv.hF hy ha hqt hne h
  have hres := one_result (v' := v) hv.hE hv.hrp hv.hrr hv.hMo hv.hen hv.hc hv.hrl hstep hB
  suffices h : (∃ v', CallEval fr bi S x ([].map .exp) v' ∧ SameVal v v') ↔ MaudeResults M E c τ (callTerm f []) v from ⟨fun _ => h.1, fun _ => h.2⟩
  constructor
  · rintro ⟨v', ⟨h1, h2⟩, hs⟩
    obtain ⟨η₁, -, h3⟩ := call_sound (ps := []) (vs := []) hx (by simp [ExpPs]) rfl (by simp) (by simp) (by simp) (fun i h₁ _ => by simp at h₁) (by
      simp only [flat]; exact (rc_flat l)) h1 h2
    refine hres.mpr (strip_sameVal (enc_val hB) (sameVal_isVal hs h2) ?_)
    rw [sameVal_strip hs, h3.data_eq hd, hst]
  · intro hmr
    exact ⟨_, ⟨.reduceExp_step (.stepExp_CALL_apply hx (by simp)) (.reduceExp_step .stepExp_MATCH_true hred.2), hred.1⟩, strip_sameVal (by obtain ⟨_, _, _, _, _, he, _⟩ := hmr; rw [hv.hc] at he; exact enc_val he) hred.1 (sameVal_strip (hres.mp hmr)).symm⟩

end

/-! ## The test -/

/-- The definition of `uN`: its case and names. -/
def rgDB (S : Store) (x : Id) : Option Mixop :=
  match lookupTyp S x with
  | some ⟨[.exp N τ], [.mk [.exp N₁ τ₁] [.exp (.var N₂)] (.variant [.mk m (.mk (.tup [.mk i (.op (.num .nat))]) (.mk [] [.if_ e]))])]⟩ =>
    if (N₁ == N && N₂ == N && N != i) && (tyB τ₁ τ && exB e (rgE (.var i) (.var N))) then some m else none
  | _ => none

theorem rgDB_sound {S : Store} {x : Id} {m : Mixop} (h : rgDB S x = some m) : ∃ N i τ, lookupTyp S x = some (rgD N i τ m) ∧ N ≠ i := by
  unfold rgDB at h; split at h
  · rename_i h1
    split_ifs at h with h2
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4, h5⟩ := h2
    obtain rfl := tyB_eq h4
    obtain rfl := exB_eq h5
    exact ⟨_, _, _, h1, h3⟩
  · cases h

/-- The case and the size of a type that stands for `uN(n)`. -/
def rgTB (S : Store) : ℕ → Typ → Option (Mixop × ℕ)
  | _, .var x [.exp (.num (.nat n))] => (rgDB S x).map (·, n)
  | k + 1, .var y [] => match decl S y with | some (.alias_ t) => rgTB S k t | _ => none
  | _, _ => none

theorem rgTB_sound {S : Store} : ∀ {k t m n}, rgTB S k t = some (m, n) → RgT S m n t := by
  intro k t
  fun_induction rgTB S k t with
  | case1 x n =>
    intro m n' h
    obtain ⟨m', h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    obtain ⟨N, i, τ, h3, h4⟩ := rgDB_sound h1
    exact .base h3 h4
  | case2 k y t ht ih => intro m n h; exact .name (decl_eq ht) (ih h)
  | _ => intro m n h; cases h

def rcFld (S : Store) : ExpField → Option RcF
  | .mk a (.inj t m (.tup [.num (.nat k)]) none) none => match rgTB S 8 t with
    | some (m', n) => if decide (m' = m) && decide (k + 1 ≤ 2 ^ n) then some ⟨a, t, m, k, n⟩ else none
    | none => none
  | _ => none

theorem rcFld_sound {S : Store} {f : ExpField} {g : RcF} (h : rcFld S f = some g) : f = g.src ∧ RgT S g.m g.n g.t ∧ g.k + 1 ≤ 2 ^ g.n := by
  unfold rcFld at h; split at h
  · split at h
    · rename_i h1
      split_ifs at h with h2
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact ⟨rfl, rgTB_sound h1, h2⟩
    · cases h
  · cases h

/-- Values `m(k)` of the type are represented by the number `k`. -/
def rgEn (R : Rep) (m : Mixop) : ℕ → Typ → Bool
  | k + 1, .var x _ => match shapeS R x, shapeV R x with
    | some t, _ => rgEn R m k t
    | _, some cs => cs.any fun | .transp m' t => decide (m' = m) && alNatB R 8 t | _ => false
    | _, _ => false
  | _, _ => false

theorem rgEn_sound {R : Rep} {m : Mixop} : ∀ {k τ}, rgEn R m k τ = true → ∀ t n, Enc R .own τ (.inj t m (.tup [nE n]) (some trueqpr)) (natLit n)
  | 0, _, h => by simp [rgEn] at h
  | k + 1, τ, h => by
    intro t n
    unfold rgEn at h; split at h
    · rename_i k' x as he; cases he
      split at h
      · rename_i h1; exact .syn (shapeS_eq h1) (rgEn_sound h t n)
      · rename_i cs h1 _
        obtain ⟨c, hc, h2⟩ := List.any_eq_true.mp h
        split at h2
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          obtain ⟨rfl, h2⟩ := h2
          exact .transp t (shapeV_eq h1) hc (alNat_enc h2 n)
        · cases h2
      · cases h
    · cases h

/-- The term of a field. -/
def rcT (R : Rep) (τ : Typ) (f : RcF) : Option Term := if rgEn R f.m 8 τ then some (if isNative R τ then .app "#_" [natLit f.k] else natLit f.k) else none

theorem rcT_sound {R : Rep} {τ : Typ} {f : RcF} {u : Term} (h : rcT R τ f = some u) : Enc R .field τ f.val.e u := by
  unfold rcT at h
  split_ifs at h with h1 h2 <;> cases h
  · exact .fieldNat (isNative_iff.mp h2) (rgEn_sound h1 _ _)
  · exact .fieldOther (fun h => h2 (isNative_iff.mpr h)) (rgEn_sound h1 _ _)

structure RcD where
  y : Id
  l : List RcF
  tfs : List TypField
  fs : List (Formal.Atom × Typ)
  ts : List Term

def rcIL (S : Store) (R : Rep) (x : Id) : Option RcD :=
  match lookupFun S x with
  | some ⟨[], .var y [], [.mk [] [] (.mk (.str (.var y' []) efs) [])]⟩ => if y' == y then
      match efs.mapM (rcFld S), decl S y, structS R y with
      | some l, some (.struct tfs), some fs => ((fs.zip l).mapM fun p => rcT R p.1.2 p.2).map fun ts => ⟨y, l, tfs, fs, ts⟩
      | _, _, _ => none
    else none
  | _ => none

def rcTm (R : Rep) (d : RcD) : Term := .app "{_}" [fieldsT R (List.zipWith fieldT (d.fs.map (·.1)) d.ts)]

theorem rcIL_sound {S : Store} {R : Rep} {x : Id} {d : RcD} (h : rcIL S R x = some d) :
    lookupFun S x = some ⟨[], .var d.y [], [.mk [] [] (.mk (.str (.var d.y []) (d.l.map RcF.src)) [])]⟩ ∧ lookupTyp S d.y = some ⟨[], [.mk [] [] (.struct d.tfs)]⟩ ∧
    (∀ f ∈ d.l, RgT S f.m f.n f.t ∧ f.k + 1 ≤ 2 ^ f.n) ∧ (d.fs.map (·.1) = d.l.map (·.a) → Enc R .own (.var d.y []) (.str (.var d.y []) (d.l.map RcF.val)) (rcTm R d)) := by
  unfold rcIL at h; split at h
  · rename_i y y' efs h1
    split_ifs at h with h2
    obtain rfl := beq_iff_eq.mp h2
    split at h
    · rename_i l tfs fs h3 h4 h5
      obtain ⟨ts, h6, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a1, a2⟩ := mapM_idx h3
      obtain ⟨b1, b2⟩ := mapM_idx h6
      have he : efs = l.map RcF.src := List.ext_getElem (by simpa using a1) fun i h₁ h₂ => by rw [List.getElem_map]; exact (rcFld_sound (a2 i h₁ (by omega))).1
      subst he
      refine ⟨h1, decl_eq h4, fun f hf => ?_, fun hn => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf; exact (rcFld_sound (a2 i (by simpa using hi) hi)).2
      · have hl : fs.length = l.length := by simpa using congrArg List.length hn
        simp only [List.length_zip, hl, Nat.min_self] at b1
        refine .str _ (structS_eq h5) (by simp [hl]) (by simpa using b1) (fun i h₁ h₂ => ?_) fun i h₁ h₂ h₃ => ?_
        · simp only [List.length_map] at h₁
          have := congrArg (·[i]?) hn
          simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.map_some, Option.some.injEq] at this
          rw [List.getElem_map]; exact ⟨this.symm, rfl⟩
        · simp only [List.length_map] at h₁
          have := b2 i (by simp; omega) h₃
          rw [List.getElem_map]; simp only [List.getElem_zip] at this; exact rcT_sound this
    · cases h
  · cases h

def rcEq (R : Rep) (f : Name × Name) (d : RcD) (q : Stmt) : Bool := tEq q.lhs (.const f.1 f.2) && tEq q.rhs (rcTm R d) && q.cond.isEmpty && !q.attrs.any Check.isOwiseB
def rcTests (v : Ev) (f : Name × Name) (d : RcD) : List (String × Bool) :=
  [("fields", decide (d.l.map (·.a) = d.tfs.map (·.a)) && decide (d.fs.map (·.1) = d.l.map (·.a)) && !d.l.isEmpty), ("no conditions", d.tfs.all fun f => qpT f.tp.qp),
   ("equation", v.M.eqs.any (rcEq v.R f d))]
where qpT : QuantPrems → Bool | .mk [] [] => true | _ => false
def rcC (v : Ev) (x : Id) (f : Name × Name) : Option RcD := (rcIL v.S v.R x).bind fun d => if (rcTests v f d).all (·.2) then some d else none

/-- **A definition that passes the test has the same results in Maude.** -/
theorem checked_rc {S : IL.Script} {M : Module} {c : Cert} {F : Script} {R : Rep} {x : Id} {f : Name × Name} {d : RcD} {Ns : List Id} {E : Engine} {fr : Id → Prop} {bi : Builtins}
    (hck : Check.check S M = .ok c) (hFl : FromIL.script S = .ok F) (hR : Check.table S (FromIL.storeOf F) M = some R)
    (hv : evB (mkEv (FromIL.storeOf F) M R) = true) (hn : envB (mkEv (FromIL.storeOf F) M R) Ns = true)
    (hb : rcC (mkEv (FromIL.storeOf F) M R) x f = some d)
    (hE : E.Sound M) (hk : Hooks M E) (hF : ∀ xs : List Id, ∃ x, fr x ∧ x ∉ xs) : DefSame (FromIL.storeOf F) M E fr bi c x f := by
  obtain ⟨rfl, henv, -, -⟩ := env_ok (bi := bi) (fr := fr) hck hFl hR hv hn hE hk hF
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  split_ifs at h2 with h3
  cases h2
  simp only [rcTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h3
  obtain ⟨⟨⟨a, b⟩, c⟩, e, g⟩ := h3
  obtain ⟨s1, s2, s3, s4⟩ := rcIL_sound h1
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp g
  simp only [rcEq, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  refine rc_correct henv s1 s2 a (fun f hf => ?_) c s3 (s4 b) hq (not_owise h.2) ((tEq_iff _ _).mp h.1.1.1) ((tEq_iff _ _).mp h.1.1.2) h.1.2
  have := List.all_eq_true.mp e f hf
  unfold rcTests.qpT at this; split at this
  · rename_i h; exact h
  · cases this

end RuleTr
