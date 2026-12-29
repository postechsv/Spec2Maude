import Spec2MaudeLean.FunBd
import Spec2MaudeLean.FunUp
import Spec2MaudeLean.FunWr
import Spec2MaudeLean.FunCl

/-!
# Bodies that update a component of the arguments (step H7 of `PLAN.md`)

`RdT p τ P`: the Maude term `P : τ` reads the path `p` of the variable `y`. `UpT p τ C W`: `W` is the value
of `y` after the part at `p : τ` is replaced by `C`. `rd_eval`, `up_eval`: SpecTec and Maude have the
same value, or SpecTec has none and the Maude term is stuck (`StkW`).
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! ## Index values are unique -/

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp}

theorem ev_uniq {e w w' : Exp} (hη : ∀ y ∈ L, IsVal (η y)) (hi : ∃ e', Ins L [] (VOf L η) e e') (h : EV Fresh Bi S L η e w) (h' : EV Fresh Bi S L η e w') : w = w' := by
  obtain ⟨e', hi⟩ := hi
  obtain ⟨r, hr, rfl⟩ := h'.2 _ hi
  exact (h.1 (fun y a => a = strip (η y)) (fun _ _ h => h) _ (red_den hi hr (by rintro y a ⟨h, rfl⟩; exact hη y h) (by rintro y a ⟨-, rfl⟩; rfl))).symm

/-- The indices of `p` have the values `ns`. -/
def IxOk (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L : List Id) (η : Id → Exp) (p : Path) (ns : List ℕ) : Prop :=
  ns.length = (idxs p).length ∧ ∀ i (_ : i < (idxs p).length) (_ : i < ns.length), EV Fresh Bi S L η (idxs p)[i] (.num (.nat ns[i]))

def nums (ns : List ℕ) : List Exp := ns.map fun n => .num (.nat n)

theorem IxOk.cons {i : Exp} {p : Path} : IxOk Fresh Bi S L η (.idx p i) (n :: ns) ↔ EV Fresh Bi S L η i (.num (.nat n)) ∧ IxOk Fresh Bi S L η p ns := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 0 (by simp [idxs]) (by simp), by simpa [idxs] using h1, fun j a b => h2 (j + 1) (by simpa [idxs] using a) (by simpa using b)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa [idxs] using h2, fun j a b => ?_⟩
    cases j with
    | zero => exact h1
    | succ j => exact h3 j (by simpa [idxs] using a) (by simpa using b)

/-- Another new value with the same shape. -/
theorem UpdR.same {r w c c' : Exp} {p : Path} (h : UpdR r p c w) (hc : strip c = strip c') : ∃ w', UpdR r p c' w' ∧ strip w' = strip w := by
  induction h generalizing c' with
  | root => exact ⟨_, .root, hc.symm⟩
  | @dot _ t a c w fs n h hu hn ha _ ih =>
    obtain ⟨w', h1, h2⟩ := ih (c' := .str t (fs.set n (.mk a c' (some trueqpr)))) (by simp [strip, stripF_eq, List.map_set, stripFd, ExpField.a, ExpField.e, hc])
    exact ⟨w', .dot h hu hn ha h1, h2⟩
  | @idx _ n c w vs h hn _ ih =>
    obtain ⟨w', h1, h2⟩ := ih (c' := .list (vs.set n c')) (by simp [strip, stripL_eq, List.map_set, hc])
    exact ⟨w', .idx h hn h1, h2⟩

/-- No value results from an update at `p`. -/
def NoU (Fresh : Id → Prop) (Bi : Builtins) (S : Store) (L : List Id) (η : Id → Exp) (y : Id) (p : Path) : Prop :=
  ∀ ρ : Id → Exp → Prop, (∀ y w, ρ y w → w = strip (η y)) → ∀ c w, ¬ UD Fresh Bi S L ρ (.var y) p c w

theorem EV.upd {y : Id} {p : Path} {ns : List ℕ} {c w e₂ : Exp} (hη : ∀ y ∈ L, IsVal (η y)) (hp : okPath p = true) (hro : RecOk Fresh Bi S (η y))
    (hi : IxOk Fresh Bi S L η p ns) (hu : UpdR (η y) (reIdx p (nums ns)) c w) (h₂ : EV Fresh Bi S L η e₂ (strip c)) :
    EV Fresh Bi S L η (.upd (.var y) p e₂) (strip w) := by
  refine ⟨fun ρ hρ w' hD => ?_, fun e' hi' => ?_⟩
  · obtain ⟨c', h1, h2⟩ := (den_upd_iff hp).mp hD
    obtain rfl := h₂.1 ρ hρ _ h1
    exact ud_updR (hρ y) p hi.1 (fun i a b w h => (hi.2 i a b).1 ρ hρ w h) hu _ h2
  · cases hi' with
    | upd g₁ g₂ hl g =>
      cases g₁ with | var hy =>
      obtain ⟨hy, rfl⟩ := hy
      obtain ⟨c', h1, h2⟩ := h₂.2 _ g₂
      obtain ⟨w', h3, h4⟩ := hu.same h2.symm
      obtain ⟨g5, g6⟩ := upd_red (hη y hy) hro h3 h1
      refine ⟨w', ⟨g5, reduce_trans (upd_path_red (path_red hl (by rw [hi.1, hl]) fun i a b => ?_)) g6⟩, h4⟩
      obtain ⟨r, h5, h6⟩ := (hi.2 i (by omega) b).2 _ (g i (by omega) a)
      have : r = .num (.nat ns[i]) := by
        cases r with
        | num n => simpa [strip] using h6
        | opt o => cases o <;> simp [strip] at h6
        | _ => simp [strip] at h6
      subst this; exact h5.2

theorem NoU.upd {y : Id} {p : Path} (h : NoU Fresh Bi S L η y p) (hp : okPath p = true) : NoV Fresh Bi S L η (.upd (.var y) p e₂) := by
  intro ρ hρ w hD
  obtain ⟨c', -, h2⟩ := (den_upd_iff hp).mp hD
  exact h ρ hρ _ _ h2

end

/-! ## Stuck terms -/

/-- No operator of a rule occurs in `u`, apart from the names in `rdOps`. -/
def Clean (R : Rep) (u : Term) : Prop := ∀ g, R.encName g = false → g ∉ rdOps → g ≠ "#rat" → cnt (ind g) u = 0

theorem Clean.app {R : Rep} {f : Name} {as : List Term} (hf : R.encName f = true ∨ f ∈ rdOps ∨ f = "#rat") (h : ∀ a ∈ as, Clean R a) : Clean R (.app f as) := by
  intro g h1 h2 h3
  have : ∀ as : List Term, (∀ a ∈ as, Clean R a) → cntL (ind g) as = 0 := by
    intro as h
    induction as with
    | nil => rfl
    | cons a as ih => simp [cntL, h a (by simp) g h1 h2 h3, ih fun a ha => h a (by simp [ha])]
  have hfg : f ≠ g := by rintro rfl; rcases hf with h | h | h; exacts [by simp [h] at h1, h2 h, h3 h]
  simp [cnt, ind, hfg, this as h]

theorem qid_enc (R : Rep) (a : Formal.Atom) : R.encName ("'" ++ a) = true := by
  have : isQidName ("'" ++ a) = true := by simp [isQidName, String.toList_append]
  simp [Rep.encName, this]

theorem qid_canon {M : Module} {E : Engine} {R : Rep} (hE : E.Sound M) (hp : ∀ g, EqHead M g → PosOk M g) (hr : ∀ st ∈ M.eqs, topOp st.lhs ≠ none)
    (hh : ∀ g, EqHead M g → g ≠ "-_" → R.encName g = false) (a : Formal.Atom) : Canonical M E (qid a) := by
  intro u h
  obtain ⟨g, hg, hc⟩ := eqStep_head hE hp hr h
  have h3 : "'" ++ a = g := by by_contra h3; simp [qid, cnt, ind, h3] at hc
  subst h3
  have h4 : ("'" ++ a : String) ≠ "-_" := fun h => by
    have := congrArg String.toList h
    simp [String.toList_append] at this
  have := hh _ hg h4
  rw [qid_enc] at this; cases this

theorem Clean.qid {R : Rep} {a : Formal.Atom} : Clean R (qid a) := by
  intro g h1 _ _
  have : ("'" ++ a) ≠ g := by rintro rfl; rw [qid_enc] at h1; cases h1
  simp [Encode.qid, cnt, ind, this]

mutual
theorem seq_cnt {M : Module} {R h : Name} {e : Term} {F : Name → Prop} {μ : Name → ℕ} : Seq M R h e F t ts → ∀ b ∈ ts, cnt μ b ≤ cnt μ t
  | .unit, _, h => by simp at h
  | .atom _, b, h => by rw [List.mem_singleton.mp h]
  | .app _ hL, b, h => by have := seqL_cnt (μ := μ) hL b h; simp only [cnt]; omega
theorem seqL_cnt {M : Module} {R h : Name} {e : Term} {F : Name → Prop} {μ : Name → ℕ} : SeqL M R h e F l ts → ∀ b ∈ ts, cnt μ b ≤ cntL μ l
  | .nil, _, h => by simp at h
  | .cons h₁ h₂, b, h => by
    rcases List.mem_append.mp h with h | h
    · have := seq_cnt (μ := μ) h₁ b h; simp only [cntL]; omega
    · have := seqL_cnt (μ := μ) h₂ b h; simp only [cntL]; omega
end

/-- `P` leads to a sequence with a stuck element. -/
def StkS (M : Module) (E : Engine) (R : Rep) (K : List Name) (P : Term) : Prop :=
  ∃ u, EqStar M E P u ∧ Canonical M E u ∧ Clean R u ∧ ∃ us, Seq M STs "__" R.nilT (freeB M K "__" · = true) u us ∧ ∃ b ∈ us, Bad M R K b

/-- `P` leads to a stuck element. -/
def Stk1 (M : Module) (E : Engine) (R : Rep) (K : List Name) (P : Term) : Prop := ∃ u, EqStar M E P u ∧ Stuck M E R K u ∧ Clean R u

/-- What the evaluation of updates needs of the module. -/
structure WrM (M : Module) (E : Engine) (R : Rep) (K : List Name) (T : SrtT) (A : List Id) : Prop where
  bd : BdM M E R K T A
  mo : ModOk M R
  st : StM M E R K
  wr : wrB M = true
  qid : ∀ a, Canonical M E (qid a)

/-- The elements of type `τ` are atoms. -/
def AtS (M : Module) (R : Rep) (K : List Name) (τ : Typ) : Prop := ∀ v t, Enc R .elem τ v t → Maude.Atom M STs R.nilT (freeB M K "__" · = true) t

inductive RdT (M : Module) (R : Rep) (K : List Name) (O : List VE) (Y : Term) (τ₀ : Typ) : Path → Typ → Term → Prop
  | root : RdT M R K O Y τ₀ .root τ₀ Y
  | dot {fs : List (Formal.Atom × Typ)} {i : ℕ} (h : RdT M R K O Y τ₀ p (.var x as) P) (hx : R.shape x = some (.struct fs)) (hf : fs[i]? = some (a, τ))
      (hc : R.clsOf τ ≠ .native) : RdT M R K O Y τ₀ (.dot p a) τ (.app "_._" [P, Encode.qid a])
  | idx (h : RdT M R K O Y τ₀ p (.iter τ .star) P) (hc : R.clsOf τ = .other) (hA : AtS M R K τ) (hi : IxT R O i I) :
      RdT M R K O Y τ₀ (.idx p i) τ (.app "_[_]" [P, I])

/-- An element of a list. -/
def elemT (R : Rep) (τ : Typ) (C : Term) : Term := match R.clsOf τ with | .seq => .app "seq" [C] | .native => .app "#_" [C] | .other => C

/-- `b`: the new value `C` has a value. -/
inductive UpT (M : Module) (R : Rep) (K : List Name) (O : List VE) (Y : Term) (τ₀ : Typ) : Bool → Path → Typ → Term → Term → Prop
  | root : UpT M R K O Y τ₀ b .root τ₀ C C
  | dot {fs : List (Formal.Atom × Typ)} {i : ℕ} (h : RdT M R K O Y τ₀ p (.var x as) P) (hx : R.shape x = some (.struct fs)) (hf : fs[i]? = some (a, τ))
      (hc : R.clsOf τ ≠ .native) (hA : AtS M R K (.var x as)) (ho : R.clsOf (.var x as) = .other)
      (h' : UpT M R K O Y τ₀ false p (.var x as) (.app "_[._=_]" [P, Encode.qid a, C]) W) : UpT M R K O Y τ₀ b (.dot p a) τ C W
  | idx (h : RdT M R K O Y τ₀ p (.iter τ .star) P) (hA : AtS M R K τ) (hb : b = true ∨ R.clsOf τ = .other) (hi : IxT R O i I)
      (h' : UpT M R K O Y τ₀ false p (.iter τ .star) (.app "_[_=_]" [P, I, elemT R τ C]) W) : UpT M R K O Y τ₀ b (.idx p i) τ C W

theorem RdT.ok (h : RdT M R K O Y τ₀ p τ P) : okPath p = true := by induction h <;> simp_all [okPath]
theorem UpT.ok (h : UpT M R K O Y τ₀ b p τ C W) : okPath p = true := by induction h <;> simp_all [okPath]

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {M : Module} {E : Engine} {R : Rep} {K : List Name} {T : SrtT}
  {A : List Id} {O : List VE} {σ : Maude.Subst} {Y : Term} {τ₀ : Typ} {y : Id} {t₀ : Term}

theorem acc_ins (hO : Vars M R L O η σ) (h : AccT R O τ e P) : ∃ e', Ins L [] (VOf L η) e e' := by
  induction h with
  | var h => exact ⟨_, .var ⟨(hO _ h).1, rfl⟩⟩
  | dot _ _ _ _ ih => obtain ⟨e', h⟩ := ih; exact ⟨_, .dot h⟩

theorem ix_ins (hO : Vars M R L O η σ) (h : IxT R O i I) : ∃ e', Ins L [] (VOf L η) i e' := by
  cases h with
  | var h _ => exact ⟨_, .sel (.proj (.var ⟨(hO _ h).1, rfl⟩))⟩
  | nat h _ => exact ⟨_, .var ⟨(hO _ h).1, rfl⟩⟩
  | rat h _ ha _ _ => obtain ⟨e', h'⟩ := acc_ins hO ha; exact ⟨_, .idx h' (.sel (.proj (.var ⟨(hO _ h).1, rfl⟩)))⟩

theorem StkS.of (hM : WrM M E R K T A) (h : Stk1 M E R K P) : StkS M E R K P := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, h1, h2.can, h3, [u], hM.st.bad_seq h2.bad, u, by simp, h2.bad⟩

theorem enc_clean (hM : WrM M E R K T A) (h : Enc R mo τ v t) : Clean R t := fun _ h1 _ _ => enc_cnt hM.mo h h1
theorem nil_clean (hM : WrM M E R K T A) : Clean R R.nilT := enc_clean hM (show Enc R .own (.iter natT .star) (.list []) (seqT R []) from .list rfl (by simp))
theorem nat_clean (hM : WrM M E R K T A) (n : ℕ) : Clean R (natLit n) := enc_clean hM (Enc.nat n)

theorem rd_mem {g : Name} (h : g ∈ rdOps) : R.encName g = true ∨ g ∈ rdOps ∨ g = "#rat" := .inr (.inl h)

/-- The value of a list and its elements. -/
theorem list_atoms (hM : WrM M E R K T A) (hA : AtS M R K τ) (h : Enc R .own (.iter τ .star) v t) : ∃ vs ts, v = .list vs ∧ t = seqOf "__" R.nilT ts ∧ vs.length = ts.length ∧
    (∀ i (h₁ : i < vs.length) (h₂ : i < ts.length), Enc R .elem τ vs[i] ts[i]) ∧ (∀ u ∈ ts, HasSort M u RuleTr.ST) ∧
    (∀ u ∈ ts, Maude.Atom M STs R.nilT (freeB M K "__" · = true) u) := by
  obtain ⟨vs, ts, h1, h2, h3, h4, h5⟩ := list_inv hM.bd h
  refine ⟨vs, ts, h1, h2, h3, h4, h5, fun u hu => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact hA _ _ (h4 i (by omega) hi)

theorem elem_canon (hM : WrM M E R K T A) (h : Enc R .elem τ v t) : Canonical M E t := by
  have h1 := hM.bd.canon (show Enc R .own (.iter τ .star) (.list [v]) (seqT R [t]) from .list rfl fun i h₁ h₂ => by
    simp at h₁; subst h₁; exact h)
  exact h1

/-- Reading the path of a value. -/
theorem rd_eval (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (hy : ∀ ρ : Id → Exp → Prop, (∀ y w, ρ y w → w = strip (η y)) → ∀ w, ρ y w → w = strip (η y))
    (h₀ : Enc R .own τ₀ (η y) t₀) (hY : EqStar M E (Y.subst σ) t₀) (h : RdT M R K O Y τ₀ p τ P) :
    (∃ ns v t, IxOk Fresh Bi S L η p ns ∧ Rd (η y) (reIdx p (nums ns)) v ∧ Enc R .own τ v t ∧ EqStar M E (P.subst σ) t) ∨
      (NoV Fresh Bi S L η (.acc (.var y) p) ∧ Stk1 M E R K (P.subst σ)) := by
  induction h with
  | root => exact .inl ⟨[], _, _, ⟨rfl, by simp [idxs]⟩, .root, h₀, hY⟩
  | @dot p x as P a τ fs i _ hx hf hc ih =>
    rcases ih with ⟨ns, v, t, h1, h2, h3, h4⟩ | ⟨h1, u, h2, h3, h4⟩
    · left
      cases h3 with
      | syn hx' | ctor _ hx' | transp _ hx' | whole _ hx' | natw _ _ hx' => rw [hx] at hx'; cases hx'
      | @str _ _ _ efs ts t₀ hx' hl₁ hl₂ ha hi =>
        rw [hx] at hx'; cases hx'
        obtain ⟨hi₀, hfi⟩ := List.getElem?_eq_some_iff.mp hf
        have g4 := hi i (by omega) hi₀ (by omega)
        have g5 : Enc R .own τ efs[i].e ts[i] := by
          rw [hfi] at g4
          generalize hg : ts[i] = u at g4
          cases g4 with
          | fieldNat h => exact (hc h).elim
          | fieldOther _ h => exact h
        have hs : ∀ t ∈ ts, HasSort M t STs := fun t ht => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
          exact enc_sort hM.bd.srt (hi j (by omega) (by omega) hj)
        have hai : (fs.map (·.1))[i]'(by simpa using hi₀) = a := by simp [hfi]
        refine ⟨ns, _, _, h1, ?_, g5, ?_⟩
        · refine .dot (n := i) h2 ?_ (List.getElem?_eq_getElem (show i < efs.length by omega)) (by rw [(ha i (by omega) hi₀).1, hfi])
          have := hM.bd.hR.atoms _ _ hx
          convert this using 1
          exact List.ext_getElem (by simpa using hl₁) fun j h₁ h₂ => by simp only [List.length_map] at h₁ h₂; simpa using (ha j h₁ h₂).1
        · simp only [Term.subst, Term.substs, Encode.qid]
          refine (star2 h4 (.ax .refl)).trans' ?_
          have := dotE (E := E) hM.bd.dot (as := fs.map (·.1)) (ts := ts) hs (i := i) (by simpa using hi₀) (by omega)
          rwa [hai] at this
    · right
      refine ⟨fun ρ hρ w hD => ?_, _, ?_, hM.st.arg₁ (g := "_._") (by simp [rdOps]) (rest := [Encode.qid a]) h3 (by simpa using hM.qid a),
        .app (rd_mem (by simp [rdOps])) (by simp [h4, Clean.qid])⟩
      · cases hD with
        | other h => simp [known] at h
        | dot h _ _ => exact h1 ρ hρ _ h
      · simp only [Term.subst, Term.substs, Encode.qid]; exact star2 h2 (.ax .refl)
  | @idx p τ P i I _ hc hA hi ih =>
    have hix := ix_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM.bd hη hO hi
    -- the index is a number or stuck; its Maude term is canonical
    obtain ⟨J, hJ, hJc, hJl⟩ : ∃ J, EqStar M E (I.subst σ) J ∧ Canonical M E J ∧ Clean R J := by
      rcases hix with ⟨n, h1, -⟩ | ⟨-, k, h1⟩
      · exact ⟨_, h1, hM.bd.sk.hN.natC n, nat_clean hM n⟩
      · exact ⟨_, h1, hM.bd.sk.canR .unit (nil_can hM.bd k), .app (.inr (.inr rfl)) (by
          simp only [List.mem_singleton, forall_eq]
          exact .app (rd_mem (by simp [rdOps])) (by simp [nil_clean hM, nat_clean hM]))⟩
    rcases ih with ⟨ns, v, t, h1, h2, h3, h4⟩ | ⟨h1, u, h2, h3, h4⟩
    · obtain ⟨vs, ts, rfl, rfl, hl, h6, h7, h8⟩ := list_atoms hM hA h3
      have hsq : Seq M STs "__" R.nilT (freeB M K "__" · = true) (seqOf "__" R.nilT ts) ts := seq_seqOf h8
      have hbad : ∀ J, Bad M R K (.app "_[_]" [seqOf "__" R.nilT ts, J]) := fun J => hM.st.bad_app (by simp [rdOps]) hsq
      rcases hix with ⟨n, h9, h10⟩ | ⟨h9, k, h10⟩
      · by_cases hr : n < ts.length
        · left
          have g8 := h6 n (by omega) hr
          have g9 : Enc R .own τ (vs[n]'(by omega)) ts[n] := by
            generalize hg : ts[n] = u at g8
            cases g8 with
            | elemSeq h => rw [hc] at h; cases h
            | elemNat h => rw [hc] at h; cases h
            | elemOther _ h => exact h
          refine ⟨n :: ns, _, _, IxOk.cons.mpr ⟨h10, h1⟩, .idx h2 (List.getElem?_eq_getElem (by omega)), g9, ?_⟩
          simp only [Term.subst, Term.substs]
          exact (star2 h4 h9).trans' (hM.bd.sk.hN.idx ts n hr h7)
        · right
          obtain ⟨k, g8⟩ := hM.bd.sk.hN.idxOut (E := E) ts n (by omega) h7
          refine ⟨fun ρ hρ w hD => ?_, _, ?_, ⟨hM.st.bad_app (g := "_[_]") (by simp [rdOps]) (a := R.nilT) (rest := [natLit k]) .unit, nil_can hM.bd k⟩,
            .app (rd_mem (by simp [rdOps])) (by simp [nil_clean hM, nat_clean hM])⟩
          · cases hD with
            | other h => simp [known] at h
            | idx h h' hb =>
              have g1 := rd_den (is := []) (hρ y) p rfl h1.1 (fun i a b w h => (h1.2 i a b).1 ρ hρ w h) h2 _ h
              have g2 := h10.1 ρ hρ _ h'
              simp only [strip, stripL_eq, Exp.list.injEq] at g1
              cases g2; subst g1
              rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
          · simp only [Term.subst, Term.substs]
            exact (star2 h4 h9).trans' g8
      · right
        refine ⟨fun ρ hρ w hD => ?_, _, ?_, ⟨hbad _, hM.bd.sk.canI hsq (hM.bd.canon h3) (hM.bd.sk.canR .unit (nil_can hM.bd k)) (.inr ⟨_, rfl⟩)⟩,
          .app (rd_mem (by simp [rdOps])) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨enc_clean hM h3, .app (.inr (.inr rfl)) (by
              simp only [List.mem_singleton, forall_eq]
              exact .app (rd_mem (by simp [rdOps])) (by simp [nil_clean hM, nat_clean hM]))⟩)⟩
        · cases hD with
          | other h => simp [known] at h
          | idx _ h' _ => exact h9 ρ hρ _ h'
        · simp only [Term.subst, Term.substs]; exact star2 h4 h10
    · right
      refine ⟨fun ρ hρ w hD => ?_, _, ?_, hM.st.arg₁ (g := "_[_]") (by simp [rdOps]) (rest := [J]) h3 (by simpa using hJc),
        .app (rd_mem (by simp [rdOps])) (by simp [h4, hJl])⟩
      · cases hD with
        | other h => simp [known] at h
        | idx h _ _ => exact h1 ρ hρ _ h
      · simp only [Term.subst, Term.substs]; exact star2 h2 hJ

theorem elemT_enc (h : Enc R .own τ v t) : Enc R .elem τ v (elemT R τ t) := by
  unfold elemT; split
  · exact .elemSeq ‹_› h
  · exact .elemNat ‹_› h
  · exact .elemOther ‹_› h

theorem elemT_star (h : EqStar M E (C.subst σ) t) : EqStar M E ((elemT R τ C).subst σ) (elemT R τ t) := by
  unfold elemT; split
  · simp only [Term.subst, Term.substs]; exact star1 h
  · simp only [Term.subst, Term.substs]; exact star1 h
  · exact h

/-- Every index of a reading has at most one value. -/
theorem rd_ins (hO : Vars M R L O η σ) (h : RdT M R K O Y τ₀ p τ P) : ∀ i ∈ idxs p, ∃ e', Ins L [] (VOf L η) i e' := by
  induction h with
  | root => simp [idxs]
  | dot _ _ _ _ ih => exact ih
  | idx _ _ _ hi ih => exact List.forall_mem_cons.mpr ⟨ix_ins hO hi, ih⟩

theorem ixOk_uniq (hη : ∀ y ∈ L, IsVal (η y)) (hi : ∀ i ∈ idxs p, ∃ e', Ins L [] (VOf L η) i e') (h : IxOk Fresh Bi S L η p ns) (h' : IxOk Fresh Bi S L η p ns') : ns = ns' := by
  refine List.ext_getElem (h.1.trans h'.1.symm) fun i h₁ h₂ => ?_
  have h3 := h.1 ▸ h₁
  simpa using ev_uniq hη (hi _ (List.getElem_mem h3)) (h.2 i h3 h₁) (h'.2 i h3 h₂)

/-- **Updating the path of a value.** -/
theorem up_eval (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (h₀ : Enc R .own τ₀ (η y) t₀) (hY : EqStar M E (Y.subst σ) t₀) (h : UpT M R K O Y τ₀ b p τ C W) :
    (∀ c t, Enc R .own τ c t → EqStar M E (C.subst σ) t →
      (∃ ns w tw, IxOk Fresh Bi S L η p ns ∧ UpdR (η y) (reIdx p (nums ns)) c w ∧ Enc R .own τ₀ w tw ∧ EqStar M E (W.subst σ) tw) ∨
        (NoU Fresh Bi S L η y p ∧ StkS M E R K (W.subst σ))) ∧
    (b = false → StkS M E R K (C.subst σ) → StkS M E R K (W.subst σ)) := by
  induction h with
  | root => exact ⟨fun c t h1 h2 => .inl ⟨[], c, t, ⟨rfl, by simp [idxs]⟩, .root, h1, h2⟩, fun _ h => h⟩
  | @dot p x as P a τ C W b fs i hrd hx hf hc hA ho h' ih =>
    have hr := rd_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM hη hO (fun _ h w hw => h _ w hw) h₀ hY hrd
    obtain ⟨ih1, ih2⟩ := ih
    have hsub : Term.subst σ (.app "_[._=_]" [P, Encode.qid a, C]) = .app "_[._=_]" [P.subst σ, Encode.qid a, C.subst σ] := by
      simp [Term.subst, Term.substs, Encode.qid]
    refine ⟨fun c t h1 h2 => ?_, fun hb hC => ih2 rfl ?_⟩
    · rcases hr with ⟨ns, v, tv, g1, g2, g3, g4⟩ | ⟨g1, u, g2, g3, g4⟩
      · cases g3 with
        | syn hx' | ctor _ hx' | transp _ hx' | whole _ hx' | natw _ _ hx' => rw [hx] at hx'; cases hx'
        | @str _ _ _ efs ts tt hx' hl₁ hl₂ ha hi =>
          rw [hx] at hx'; cases hx'
          obtain ⟨hi₀, hfi⟩ := List.getElem?_eq_some_iff.mp hf
          have hs : ∀ t ∈ ts, HasSort M t STs := fun t ht => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
            exact enc_sort hM.bd.srt (hi j (by omega) (by omega) hj)
          have hai : (fs.map (·.1))[i]'(by simpa using hi₀) = a := by simp [hfi]
          have hts : HasSort M t STs := enc_sort hM.bd.srt (Enc.fieldOther hc h1)
          have hnew : Enc R .own (.var x as) (.str tt (efs.set i (.mk a c (some trueqpr)))) (.app "{_}" [fieldsT R (List.zipWith fieldT (fs.map (·.1)) (ts.set i t))]) := by
            refine .str tt hx (by simpa using hl₁) (by simpa using hl₂) (fun j a₁ a₂ => ?_) fun j a₁ a₂ a₃ => ?_
            · simp only [List.length_set] at a₁
              rw [List.getElem_set]; split
              · rename_i h; subst h; simp [ExpField.a, ExpField.qp, hfi]
              · exact ha j a₁ a₂
            · simp only [List.length_set] at a₁ a₃
              rw [List.getElem_set, List.getElem_set]; split
              · rename_i h; subst h; rw [hfi]; exact .fieldOther hc h1
              · exact hi j a₁ a₂ a₃
          have hstep : EqStar M E (Term.subst σ (.app "_[._=_]" [P, Encode.qid a, C])) (.app "{_}" [fieldsT R (List.zipWith fieldT (fs.map (·.1)) (ts.set i t))]) := by
            rw [hsub]
            refine (star3 g4 (.ax .refl) h2).trans' ?_
            have := dotU (E := E) hM.bd.dot hM.wr (as := fs.map (·.1)) (ts := ts) hs hts (i := i) (by simpa using hi₀) (by omega)
            rwa [hai] at this
          rcases ih1 _ _ hnew hstep with ⟨ns', w, tw, k1, k2, k3, k4⟩ | ⟨k1, k2⟩
          · obtain rfl := ixOk_uniq hη (rd_ins hO hrd) k1 g1
            refine .inl ⟨ns', w, tw, g1, .dot (n := i) g2 ?_ (by omega) (by rw [(ha i (by omega) hi₀).1, hfi]) k2, k3, k4⟩
            have := hM.bd.hR.atoms _ _ hx
            convert this using 1
            exact List.ext_getElem (by simpa using hl₁) fun j h₁ h₂ => by simp only [List.length_map] at h₁ h₂; simpa using (ha j h₁ h₂).1
          · refine .inr ⟨fun ρ hρ c w hD => ?_, k2⟩
            obtain ⟨_, _, _, _, -, -, -, hD⟩ := ud_dot.mp hD
            exact k1 ρ hρ _ _ hD
      · refine .inr ⟨fun ρ hρ c w hD => ?_, ih2 rfl (.of hM ⟨_, ?_, hM.st.arg₁ (g := "_[._=_]") (by simp [rdOps]) (rest := [Encode.qid a, t]) g3 (by simp [hM.qid a, hM.bd.canon h1]),
          .app (rd_mem (by simp [rdOps])) (by simp [g4, Clean.qid, enc_clean hM h1])⟩)⟩
        · obtain ⟨_, _, _, _, hD, -⟩ := ud_dot.mp hD
          exact g1 ρ hρ _ hD
        · rw [hsub]; exact star3 g2 (.ax .refl) h2
    · obtain ⟨u, k1, k2, k3, us, k4, bb, k5, k6⟩ := hC
      rcases hr with ⟨ns, v, tv, g1, g2, g3, g4⟩ | ⟨g1, u', g2, g3, g4⟩
      · exact .of hM ⟨_, by rw [hsub]; exact star3 g4 (.ax .refl) k1, hM.st.arg₃ (.inr rfl) (.atom (hA _ _ (.elemOther ho g3))) (hM.bd.canon g3) (hM.qid a) k2 k4 k5 k6,
          .app (rd_mem (by simp [rdOps])) (by simp [enc_clean hM g3, Clean.qid, k3])⟩
      · exact .of hM ⟨_, by rw [hsub]; exact star3 g2 (.ax .refl) k1, hM.st.arg₁ (g := "_[._=_]") (by simp [rdOps]) (rest := [Encode.qid a, u]) g3 (by simp [hM.qid a, k2]),
          .app (rd_mem (by simp [rdOps])) (by simp [g4, Clean.qid, k3])⟩
  | @idx p τ P b i I C W hrd hA hb hi h' ih =>
    have hr := rd_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM hη hO (fun _ h w hw => h _ w hw) h₀ hY hrd
    have hix := ix_eval (Fresh := Fresh) (Bi := Bi) (S := S) hM.bd hη hO hi
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨J, hJ, hJc, hJl⟩ : ∃ J, EqStar M E (I.subst σ) J ∧ Canonical M E J ∧ Clean R J := by
      rcases hix with ⟨n, h1, -⟩ | ⟨-, k, h1⟩
      · exact ⟨_, h1, hM.bd.sk.hN.natC n, nat_clean hM n⟩
      · exact ⟨_, h1, hM.bd.sk.canR .unit (nil_can hM.bd k), .app (.inr (.inr rfl)) (by
          simp only [List.mem_singleton, forall_eq]
          exact .app (rd_mem (by simp [rdOps])) (by simp [nil_clean hM, nat_clean hM]))⟩
    have hsub : Term.subst σ (.app "_[_=_]" [P, I, elemT R τ C]) = .app "_[_=_]" [P.subst σ, I.subst σ, (elemT R τ C).subst σ] := by
      simp [Term.subst, Term.substs]
    refine ⟨fun c t h1 h2 => ?_, fun hb' hC => ih2 rfl ?_⟩
    · have he := elemT_enc h1
      have hes := elemT_star (R := R) (τ := τ) h2
      have hec := elem_canon hM he
      rcases hr with ⟨ns, v, tv, g1, g2, g3, g4⟩ | ⟨g1, u, g2, g3, g4⟩
      · obtain ⟨vs, ts, rfl, rfl, hl, h6, h7, h8⟩ := list_atoms hM hA g3
        have hsq : Seq M STs "__" R.nilT (freeB M K "__" · = true) (seqOf "__" R.nilT ts) ts := seq_seqOf h8
        rcases hix with ⟨n, h9, h10⟩ | ⟨h9, k, h10⟩
        · by_cases hrn : n < ts.length
          · have hnew : Enc R .own (.iter τ .star) (.list (vs.set n c)) (seqOf "__" R.nilT (ts.set n (elemT R τ t))) := by
              rw [← seqT_seqOf]
              refine .list (by simpa using hl) fun j a₁ a₂ => ?_
              simp only [List.length_set] at a₁ a₂
              rw [List.getElem_set, List.getElem_set]; split
              · exact he
              · exact h6 j a₁ a₂
            have hstep : EqStar M E (Term.subst σ (.app "_[_=_]" [P, I, elemT R τ C])) (seqOf "__" R.nilT (ts.set n (elemT R τ t))) := by
              rw [hsub]
              exact (star3 g4 h9 hes).trans' (hM.bd.sk.hN.setIdx hM.wr (enc_sort hM.bd.srt he).2 ts n hrn h7)
            rcases ih1 _ _ hnew hstep with ⟨ns', w, tw, k1, k2, k3, k4⟩ | ⟨k1, k2⟩
            · obtain rfl := ixOk_uniq hη (rd_ins hO hrd) k1 g1
              exact .inl ⟨n :: ns', w, tw, IxOk.cons.mpr ⟨h10, g1⟩, .idx g2 (by omega) k2, k3, k4⟩
            · refine .inr ⟨fun ρ hρ c w hD => ?_, k2⟩
              obtain ⟨_, _, -, -, -, hD⟩ := ud_idx.mp hD
              exact k1 ρ hρ _ _ hD
          · obtain ⟨u, bb, k1, k2, k3, ⟨j, rfl⟩, k7⟩ := hM.st.setOut hM.wr (enc_sort hM.bd.srt he).2 hec ts n (by omega) h7
              (fun u hu => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; exact elem_canon hM (h6 i (by omega) hi)) h8
            refine .inr ⟨fun ρ hρ c w hD => ?_, ih2 rfl ⟨u, by rw [hsub]; exact (star3 g4 h9 hes).trans' k1, ?_, ?_, _, k3, _, by simp, k2.bad⟩⟩
            · obtain ⟨l, m, hD, hD', hlt, -⟩ := ud_idx.mp hD
              have q1 := rd_den (is := []) (hρ y) p rfl g1.1 (fun i a b w h => (g1.2 i a b).1 ρ hρ w h) g2 _ hD
              have q2 := h10.1 ρ hρ _ hD'
              simp only [strip, stripL_eq, Exp.list.injEq] at q1
              cases q2; subst q1; simp at hlt; omega
            · refine hM.bd.sk.hN.sm.canonicalL hM.bd.sk.hN.hE hM.bd.sk.idxF.2.2 k3 fun a ha => ?_
              rcases List.mem_append.mp ha with ha | ha
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact elem_canon hM (h6 i (by omega) hi)
              · rw [List.mem_singleton.mp ha]; exact k2.can
            · intro g l1 l2 l3
              refine k7 _ (by simp [ind]; rintro rfl; simp [Rep.encName] at l1) (fun a ha => ?_) (Clean.app (R := R) (rd_mem (by simp [rdOps])) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                exact ⟨nil_clean hM, nat_clean hM j, enc_clean hM he⟩) g l1 l2 l3)
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact enc_clean hM (h6 i (by omega) hi) g l1 l2 l3
        · refine .inr ⟨fun ρ hρ c w hD => ?_, ih2 rfl (.of hM ⟨_, by rw [hsub]; exact star3 g4 h10 hes, hM.st.idx hsq (hM.bd.canon g3)
            (hM.bd.sk.canR .unit (nil_can hM.bd k)) hec (.inr ⟨_, rfl⟩), .app (rd_mem (by simp [rdOps])) ?_⟩)⟩
          · obtain ⟨_, _, -, hD', -⟩ := ud_idx.mp hD
            exact h9 ρ hρ _ hD'
          · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨enc_clean hM g3, .app (.inr (.inr rfl)) (by
              simp only [List.mem_singleton, forall_eq]
              exact .app (rd_mem (by simp [rdOps])) (by simp [nil_clean hM, nat_clean hM])), enc_clean hM he⟩
      · refine .inr ⟨fun ρ hρ c w hD => ?_, ih2 rfl (.of hM ⟨_, by rw [hsub]; exact star3 g2 hJ hes, hM.st.arg₁ (g := "_[_=_]") (by simp [rdOps])
          (rest := [J, elemT R τ t]) g3 (by simp [hJc, hec]), .app (rd_mem (by simp [rdOps])) (by simp [g4, hJl, enc_clean hM he])⟩)⟩
        obtain ⟨_, _, hD, -⟩ := ud_idx.mp hD
        exact g1 ρ hρ _ hD
    · have ho := hb.resolve_left (by simp [hb'])
      have he : elemT R τ C = C := by simp [elemT, ho]
      obtain ⟨u, k1, k2, k3, us, k4, bb, k5, k6⟩ := hC
      rw [hsub, he]
      rcases hr with ⟨ns, v, tv, g1, g2, g3, g4⟩ | ⟨g1, u', g2, g3, g4⟩
      · obtain ⟨vs, ts, rfl, rfl, hl, h6, h7, h8⟩ := list_atoms hM hA g3
        exact .of hM ⟨_, star3 g4 hJ k1, hM.st.arg₃ (.inl rfl) (seq_seqOf h8) (hM.bd.canon g3) hJc k2 k4 k5 k6,
          .app (rd_mem (by simp [rdOps])) (by simp [enc_clean hM g3, hJl, k3])⟩
      · exact .of hM ⟨_, star3 g2 hJ k1, hM.st.arg₁ (g := "_[_=_]") (by simp [rdOps]) (rest := [J, u]) g3 (by simp [hJc, k2]),
          .app (rd_mem (by simp [rdOps])) (by simp [g4, hJl, k3])⟩

end

end RuleTr
