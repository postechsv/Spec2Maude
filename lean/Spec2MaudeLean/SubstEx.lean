import Spec2MaudeLean.Formal.Subst

/-!
# Substitution always has a result (step 13 of `PLAN.md`)

`SubstR` is a relation, because refreshing chooses names. To apply a rule of a relation, the
formal semantics substitutes into *all* rules of the relation, so building a derivation needs a
result for each of them. `subst_ex`: there is one for every piece of syntax without a `NOT`
premise (upstream defines no substitution for `NOT`), if there are enough fresh names.

The proof is by induction on the size of the syntax: refreshing only renames, so it keeps the
size (`size_keep`). `NOT` weighs `K`, more than the whole piece may weigh (`sz K x < K`).
-/

namespace Formal

mutual
def szT (K : ℕ) : Typ → ℕ
  | .op _ => 1
  | .tup tbs => szTbs K tbs + 1
  | .iter t it => szT K t + szI K it + 1
  | .var _ as => szAs K as + 1
  | .match_ _ as is => szAs K as + szInsts K is + 1
def szDt (K : ℕ) : DefTyp → ℕ
  | .alias_ t => szT K t + 1
  | .struct tfs => szTfs K tfs + 1
  | .variant tcs => szTcs K tcs + 1
def szTb (K : ℕ) : TypBind → ℕ | .mk _ t => szT K t + 1
def szTf (K : ℕ) : TypField → ℕ | .mk _ tp => szTp K tp + 1
def szTc (K : ℕ) : TypCase → ℕ | .mk _ tp => szTp K tp + 1
def szTp (K : ℕ) : TypPrems → ℕ | .mk t qp => szT K t + szQp K qp + 1
def szQp (K : ℕ) : QuantPrems → ℕ | .mk qs prs => szPs K qs + szPrs K prs + 1
def szI (K : ℕ) : Iter → ℕ
  | .quest | .star | .plus => 1
  | .sup _ e => szE K e + 1
def szE (K : ℕ) : Exp → ℕ
  | .num _ | .var _ | .bool _ | .text _ => 1
  | .un _ e | .lift e | .sel e _ | .len e | .cvt e _ _ => szE K e + 1
  | .bin _ a b | .cmp _ a b | .mem a b | .cat a b => szE K a + szE K b + 1
  | .tup es | .list es => szEs K es + 1
  | .inj t _ e qp => szT K t + szE K e + szQpo K qp + 1
  | .opt eo => szEo K eo + 1
  | .str t fs => szT K t + szFs K fs + 1
  | .acc e p => szE K e + szPath K p + 1
  | .upd a p b | .ext a p b => szE K a + szPath K p + szE K b + 1
  | .call _ as => szAs K as + 1
  | .iter e it eps => szE K e + szI K it + szPulls K eps + 1
  | .sub e a b => szE K e + szT K a + szT K b + 1
  | .match_ as cls => szAs K as + szCls K cls + 1
def szF (K : ℕ) : ExpField → ℕ | .mk _ e qp => szE K e + szQpo K qp + 1
def szPull (K : ℕ) : ExpPull → ℕ | .mk _ t e => szT K t + szE K e + 1
def szPush (K : ℕ) : ExpPush → ℕ | .mk e _ t => szE K e + szT K t + 1
def szEp (K : ℕ) : ExpPrems → ℕ | .mk e prs => szE K e + szPrs K prs + 1
def szPath (K : ℕ) : Path → ℕ
  | .root => 1
  | .the p | .dot p _ | .proj p _ => szPath K p + 1
  | .idx p e => szPath K p + szE K e + 1
  | .slice p a b => szPath K p + szE K a + szE K b + 1
def szG (K : ℕ) : Sym → ℕ
  | .var _ as => szAs K as + 1
  | .num _ | .text _ => 1
  | .seq gs | .alt gs => szGs K gs + 1
  | .range a b => szG K a + szG K b + 1
  | .iter g it eps => szG K g + szI K it + szPulls K eps + 1
  | .attr e g => szE K e + szG K g + 1
def szA (K : ℕ) : Arg → ℕ
  | .typ t => szT K t + 1
  | .exp e => szE K e + 1
  | .fun_ _ => 1
  | .gram g => szG K g + 1
def szP (K : ℕ) : Param → ℕ
  | .typ _ => 1
  | .exp _ t => szT K t + 1
  | .fun_ _ ps t | .gram _ ps t => szPs K ps + szT K t + 1
def szPr (K : ℕ) : Prem → ℕ
  | .rel _ as e => szAs K as + szE K e + 1
  | .if_ e => szE K e + 1
  | .else_ => 1
  | .not _ => K
  | .let_ qs a b => szPs K qs + szE K a + szE K b + 1
  | .iter pr it eps eqs => szPr K pr + szI K it + szPulls K eps + szPushs K eqs + 1
def szInst (K : ℕ) : Inst → ℕ | .mk qs as dt => szPs K qs + szAs K as + szDt K dt + 1
def szCl (K : ℕ) : Clause → ℕ | .mk qs as epr => szPs K qs + szAs K as + szEp K epr + 1
def szQpo (K : ℕ) : Option QuantPrems → ℕ | none => 0 | some qp => szQp K qp
def szEo (K : ℕ) : Option Exp → ℕ | none => 0 | some e => szE K e
def szTbs (K : ℕ) : List TypBind → ℕ | [] => 0 | x :: xs => szTb K x + szTbs K xs
def szTfs (K : ℕ) : List TypField → ℕ | [] => 0 | x :: xs => szTf K x + szTfs K xs
def szTcs (K : ℕ) : List TypCase → ℕ | [] => 0 | x :: xs => szTc K x + szTcs K xs
def szAs (K : ℕ) : List Arg → ℕ | [] => 0 | x :: xs => szA K x + szAs K xs
def szInsts (K : ℕ) : List Inst → ℕ | [] => 0 | x :: xs => szInst K x + szInsts K xs
def szPs (K : ℕ) : List Param → ℕ | [] => 0 | x :: xs => szP K x + szPs K xs
def szPrs (K : ℕ) : List Prem → ℕ | [] => 0 | x :: xs => szPr K x + szPrs K xs
def szEs (K : ℕ) : List Exp → ℕ | [] => 0 | x :: xs => szE K x + szEs K xs
def szFs (K : ℕ) : List ExpField → ℕ | [] => 0 | x :: xs => szF K x + szFs K xs
def szPulls (K : ℕ) : List ExpPull → ℕ | [] => 0 | x :: xs => szPull K x + szPulls K xs
def szPushs (K : ℕ) : List ExpPush → ℕ | [] => 0 | x :: xs => szPush K x + szPushs K xs
def szCls (K : ℕ) : List Clause → ℕ | [] => 0 | x :: xs => szCl K x + szCls K xs
def szGs (K : ℕ) : List Sym → ℕ | [] => 0 | x :: xs => szG K x + szGs K xs
end

/-- A list function that sums `f`. -/
structure SumOf {α : Type} (F : List α → ℕ) (f : α → ℕ) : Prop where
  nil : F [] = 0
  cons : ∀ x xs, F (x :: xs) = f x + F xs

theorem SumOf.eq {α : Type} {F : List α → ℕ} {f : α → ℕ} (h : SumOf F f) : ∀ {xs ys : List α},
    xs.length = ys.length → (∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), f ys[i] = f xs[i]) → F ys = F xs
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, hi => by
    rw [h.cons, h.cons, h.eq (by simpa using hl) (fun i h₁ h₂ => hi (i + 1) (by simpa using h₁) (by simpa using h₂))]
    have : f y = f x := hi 0 (by simp) (by simp)
    omega

theorem SumOf.mem {α : Type} {F : List α → ℕ} {f : α → ℕ} (h : SumOf F f) : ∀ {xs : List α}, ∀ x ∈ xs, f x ≤ F xs
  | y :: ys, x, hx => by
    rw [h.cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := h.mem x hx; omega

section
variable (K : ℕ)
theorem sTbs : SumOf (szTbs K) (szTb K) := ⟨by simp [szTbs], fun _ _ => by simp [szTbs]⟩
theorem sTfs : SumOf (szTfs K) (szTf K) := ⟨by simp [szTfs], fun _ _ => by simp [szTfs]⟩
theorem sTcs : SumOf (szTcs K) (szTc K) := ⟨by simp [szTcs], fun _ _ => by simp [szTcs]⟩
theorem sAs : SumOf (szAs K) (szA K) := ⟨by simp [szAs], fun _ _ => by simp [szAs]⟩
theorem sInsts : SumOf (szInsts K) (szInst K) := ⟨by simp [szInsts], fun _ _ => by simp [szInsts]⟩
theorem sPs : SumOf (szPs K) (szP K) := ⟨by simp [szPs], fun _ _ => by simp [szPs]⟩
theorem sPrs : SumOf (szPrs K) (szPr K) := ⟨by simp [szPrs], fun _ _ => by simp [szPrs]⟩
theorem sEs : SumOf (szEs K) (szE K) := ⟨by simp [szEs], fun _ _ => by simp [szEs]⟩
theorem sFs : SumOf (szFs K) (szF K) := ⟨by simp [szFs], fun _ _ => by simp [szFs]⟩
theorem sPulls : SumOf (szPulls K) (szPull K) := ⟨by simp [szPulls], fun _ _ => by simp [szPulls]⟩
theorem sPushs : SumOf (szPushs K) (szPush K) := ⟨by simp [szPushs], fun _ _ => by simp [szPushs]⟩
theorem sCls : SumOf (szCls K) (szCl K) := ⟨by simp [szCls], fun _ _ => by simp [szCls]⟩
theorem sGs : SumOf (szGs K) (szG K) := ⟨by simp [szGs], fun _ _ => by simp [szGs]⟩
end

/-! ## Renaming keeps the size -/

/-- A substitution of names for names. -/
structure RenS (s : Subst) : Prop where
  exp : ∀ x e, (x, e) ∈ s.exp → ∃ y, e = .var y
  typ : ∀ x t, (x, t) ∈ s.typ → ∃ y, t = .var y []
  gram : ∀ x g, (x, g) ∈ s.gram → ∃ y, g = .var y []

theorem RenS.empty : RenS {} := ⟨by simp, by simp, by simp⟩

theorem RenS.app {s s' : Subst} (h : RenS s) (h' : RenS s') : RenS (s ++ s') := by
  constructor <;> intro x e he
  · rcases List.mem_append.mp (show _ ∈ s.exp ++ s'.exp from he) with he | he
    exacts [h.exp _ _ he, h'.exp _ _ he]
  · rcases List.mem_append.mp (show _ ∈ s.typ ++ s'.typ from he) with he | he
    exacts [h.typ _ _ he, h'.typ _ _ he]
  · rcases List.mem_append.mp (show _ ∈ s.gram ++ s'.gram from he) with he | he
    exacts [h.gram _ _ he, h'.gram _ _ he]

theorem RenS.one {x x' : Id} : RenS { exp := [(x, .var x')] } := ⟨by simp, by simp, by simp⟩

theorem RenS.compose {ss : List Subst} (h : ∀ s ∈ ss, RenS s) : RenS (composesubsts ss) := by
  induction ss with
  | nil => exact .empty
  | cons s ss ih => exact (h s (by simp)).app (ih fun t ht => h t (by simp [ht]))

section
variable {Fresh : Id → Prop} {K : ℕ}

theorem refreshParam_size {p p' : Param} {s : Subst} (h : RefreshParam Fresh p p' s) : szP K p' = szP K p ∧ RenS s := by
  cases p <;> obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := h <;> exact ⟨by simp [szP], ⟨by simp, by simp, by simp⟩⟩

theorem refreshPulls_size {eps eps' : List ExpPull} {s : Subst} (h : RefreshExppulls Fresh eps eps' s) :
    szPulls K eps' = szPulls K eps ∧ RenS s := by
  obtain ⟨ss, hl, hl', hi, rfl⟩ := h
  constructor
  · refine (sPulls K).eq hl.symm fun i h₁ h₂ => ?_
    have := hi i h₁ h₂ (by omega)
    revert this; generalize eps[i] = a; generalize eps'[i] = b
    intro h; obtain ⟨x, t, e⟩ := a; obtain ⟨x', -, rfl⟩ := h; simp [szPull]
  · refine .compose fun s hs => ?_
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hs
    have := hi i (by omega) (by omega) hi'
    revert this; generalize eps[i] = a; generalize ss[i] = b
    intro h; obtain ⟨x, t, e⟩ := a; obtain ⟨x', ⟨-, rfl⟩, -⟩ := h; exact .one

theorem refreshPushs_size {eqs eqs' : List ExpPush} {s : Subst} (h : RefreshExppushs Fresh eqs eqs' s) :
    szPushs K eqs' = szPushs K eqs ∧ RenS s := by
  obtain ⟨ss, hl, hl', hi, rfl⟩ := h
  constructor
  · refine (sPushs K).eq hl.symm fun i h₁ h₂ => ?_
    have := hi i h₁ h₂ (by omega)
    revert this; generalize eqs[i] = a; generalize eqs'[i] = b
    intro h; obtain ⟨e, x, t⟩ := a; obtain ⟨x', -, rfl⟩ := h; simp [szPush]
  · refine .compose fun s hs => ?_
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hs
    have := hi i (by omega) (by omega) hi'
    revert this; generalize eqs[i] = a; generalize ss[i] = b
    intro h; obtain ⟨e, x, t⟩ := a; obtain ⟨x', ⟨-, rfl⟩, -⟩ := h; exact .one

theorem refreshIter_size {it it' : Iter} {s : Subst} (h : RefreshIter Fresh it it' s) : szI K it' = szI K it ∧ RenS s := by
  cases it with
  | sup x e => obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := h; exact ⟨by simp [szI], .one⟩
  | _ => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .empty⟩

def SizeJ (K : ℕ) : SJ → Prop
  | .refreshParams a b s => szPs K b = szPs K a ∧ RenS s
  | .refreshTyp a b s => szT K b = szT K a ∧ RenS s
  | .refreshTypbinds a b s => szTbs K b = szTbs K a ∧ RenS s
  | .refreshPrem a b s => szPr K b = szPr K a ∧ RenS s
  | .refreshPrems a b s => szPrs K b = szPrs K a ∧ RenS s
  | .typ s a b => RenS s → szT K b = szT K a
  | .deftyp s a b => RenS s → szDt K b = szDt K a
  | .typfield s a b => RenS s → szTf K b = szTf K a
  | .typcase s a b => RenS s → szTc K b = szTc K a
  | .typbind s a b => RenS s → szTb K b = szTb K a
  | .iter s a b => RenS s → szI K b = szI K a
  | .exppull s a b => RenS s → szPull K b = szPull K a
  | .exppush s a b => RenS s → szPush K b = szPush K a
  | .exp s a b => RenS s → szE K b = szE K a
  | .expfield s a b => RenS s → szF K b = szF K a
  | .path s a b => RenS s → szPath K b = szPath K a
  | .sym s a b => RenS s → szG K b = szG K a
  | .arg s a b => RenS s → szA K b = szA K a
  | .param s a b => RenS s → szP K b = szP K a
  | .prem s a b => RenS s → szPr K b = szPr K a
  | .quantprems s a b => RenS s → szQp K b = szQp K a
  | .typprems s a b => RenS s → szTp K b = szTp K a
  | .expprems s a b => RenS s → szEp K b = szEp K a
  | .inst s a b => RenS s → szInst K b = szInst K a
  | .clause s a b => RenS s → szCl K b = szCl K a
  | _ => True

theorem optQp_size {R : QuantPrems → QuantPrems → Prop} {o o' : Option QuantPrems} (ho : o.isSome = o'.isSome)
    (h : OptR R o o') (hR : ∀ a b, R a b → szQp K b = szQp K a) : szQpo K o' = szQpo K o := by
  cases o <;> cases o' <;> simp [szQpo] at ho ⊢
  exact hR _ _ (h _ _ rfl rfl)

theorem optE_size {R : Exp → Exp → Prop} {o o' : Option Exp} (ho : o.isSome = o'.isSome)
    (h : OptR R o o') (hR : ∀ a b, R a b → szE K b = szE K a) : szEo K o' = szEo K o := by
  cases o <;> cases o' <;> simp [szEo] at ho ⊢
  exact hR _ _ (h _ _ rfl rfl)

theorem size_keep {j : SJ} (h : SubstR Fresh j) : SizeJ K j := by
  induction h with
  | refreshParams_nil | refreshTypbinds_nil | refreshPrems_nil => exact ⟨rfl, .empty⟩
  | refreshTyp_VAR | refreshTyp_optyp | refreshTyp_ITER | refreshTyp_MATCH | refreshPrem_REL | refreshPrem_IF
  | refreshPrem_ELSE => exact ⟨rfl, .empty⟩
  | refreshParams_cons h₁ _ hl _ _ ih₂ ih₃ =>
    obtain ⟨e₁, r₁⟩ := refreshParam_size (K := K) h₁
    obtain ⟨e₂, r₂⟩ := ih₃
    refine ⟨?_, r₁.app r₂⟩
    have := (sPs K).eq hl fun i a b => ih₂ i a b r₁
    simp only [szPs]; omega
  | refreshTyp_TUP _ ih => exact ⟨by simp only [szT]; rw [ih.1], ih.2⟩
  | @refreshTypbinds_cons tb₁ tb₁' s₁ _ _ _ _ h₁ hl _ _ ih₂ ih₃ =>
    obtain ⟨x, t⟩ := tb₁
    obtain ⟨x', ⟨-, rfl⟩, rfl⟩ := h₁
    refine ⟨?_, RenS.one.app ih₃.2⟩
    have := (sTbs K).eq hl fun i a b => ih₂ i a b .one
    have := ih₃.1
    simp only [szTbs, szTb]; omega
  | refreshPrem_LET _ _ ih₁ ih₂ => exact ⟨by simp only [szPr]; rw [ih₁.1, ih₂ ih₁.2], ih₁.2⟩
  | refreshPrem_ITER h =>
    obtain ⟨h1, h2⟩ := refreshPushs_size (K := K) h
    exact ⟨by simp only [szPr]; rw [h1], h2⟩
  | refreshPrems_cons _ hl _ _ ih₁ ih₂ ih₃ =>
    refine ⟨?_, ih₁.2.app ih₃.2⟩
    have := (sPrs K).eq hl fun i a b => ih₂ i a b ih₁.2
    have := ih₃.1; have := ih₁.1
    simp only [szPrs]; omega
  | typ_VAR_subst h _ => intro hr; obtain ⟨y, rfl⟩ := hr.typ _ _ h; simp [szT]
  | exp_VAR_subst h _ => intro hr; obtain ⟨y, rfl⟩ := hr.exp _ _ h; simp [szE]
  | sym_VAR_subst h _ => intro hr; obtain ⟨y, rfl⟩ := hr.gram _ _ h; simp [szG]
  | argsForParams_nil | argsForParams_cons | rule | prod => trivial
  | typ_VAR _ hl _ ih | sym_VAR_rename _ _ hl _ ih | sym_VAR _ _ hl _ ih | exp_CALL _ hl _ ih =>
    intro hr; have := (sAs K).eq hl fun i a b => ih i a b hr
    simp only [szT, szG, szE]; omega
  | typ_TUP hl _ ih => intro hr; have := (sTbs K).eq hl fun i a b => ih i a b hr; simp only [szT]; omega
  | typ_ITER h₁ _ _ ih₂ ih₃ =>
    intro hr; obtain ⟨e₁, r₁⟩ := refreshIter_size (K := K) h₁
    have := ih₂ (hr.app r₁); have := ih₃ hr
    simp only [szT]; omega
  | typ_MATCH hl _ hl' _ ih ih' =>
    intro hr; have := (sAs K).eq hl fun i a b => ih i a b hr
    have := (sInsts K).eq hl' fun i a b => ih' i a b hr
    simp only [szT]; omega
  | deftyp_ALIAS _ ih | typfield _ ih | typcase _ ih | typbind _ ih | iter_SUP _ ih | arg_TYP _ ih | arg_EXP _ ih
  | arg_GRAM _ ih | param_EXP _ ih | prem_IF _ ih | path_THE _ ih | path_DOT _ ih | path_PROJ _ ih | exp_UN _ ih
  | exp_LIFT _ ih | exp_SEL _ ih | exp_LEN _ ih | exp_CVT _ ih =>
    intro hr; have := ih hr
    simp only [szDt, szTf, szTc, szTb, szI, szA, szP, szPr, szPath, szE]; omega
  | deftyp_STRUCT hl _ ih => intro hr; have := (sTfs K).eq hl fun i a b => ih i a b hr; simp only [szDt]; omega
  | deftyp_VARIANT hl _ ih => intro hr; have := (sTcs K).eq hl fun i a b => ih i a b hr; simp only [szDt]; omega
  | exppull _ _ ih₁ ih₂ | exppush _ _ ih₁ ih₂ | exp_BIN _ _ ih₁ ih₂ | exp_CMP _ _ ih₁ ih₂ | exp_MEM _ _ ih₁ ih₂
  | exp_CAT _ _ ih₁ ih₂ | exp_ACC _ _ ih₁ ih₂ | path_IDX _ _ ih₁ ih₂ | sym_RANGE _ _ ih₁ ih₂ | sym_ATTR _ _ ih₁ ih₂ =>
    intro hr; have := ih₁ hr; have := ih₂ hr
    simp only [szPull, szPush, szE, szPath, szG]; omega
  | exp_UPD _ _ _ ih₁ ih₂ ih₃ | exp_EXT _ _ _ ih₁ ih₂ ih₃ | exp_SUB _ _ _ ih₁ ih₂ ih₃ | path_SLICE _ _ _ ih₁ ih₂ ih₃ =>
    intro hr; have := ih₁ hr; have := ih₂ hr; have := ih₃ hr
    simp only [szE, szPath]; omega
  | exp_TUP hl _ ih | exp_LIST hl _ ih => intro hr; have := (sEs K).eq hl fun i a b => ih i a b hr; simp only [szE]; omega
  | exp_INJ _ _ ho _ ih₁ ih₂ ih₃ =>
    intro hr; have := ih₁ hr; have := ih₂ hr
    have := optQp_size (K := K) ho ih₃ fun a b h => h hr
    simp only [szE]; omega
  | exp_OPT ho _ ih => intro hr; have := optE_size (K := K) ho ih fun a b h => h hr; simp only [szE]; omega
  | exp_STR _ hl _ ih₁ ih₂ =>
    intro hr; have := ih₁ hr; have := (sFs K).eq hl fun i a b => ih₂ i a b hr
    simp only [szE]; omega
  | expfield _ ho _ ih₁ ih₂ =>
    intro hr; have := ih₁ hr; have := optQp_size (K := K) ho ih₂ fun a b h => h hr
    simp only [szF]; omega
  | exp_ITER h₁ h₂ _ _ _ _ hl _ ih₃ ih₄ ih₅ | sym_ITER h₁ h₂ _ _ _ _ hl _ ih₃ ih₄ ih₅ =>
    intro hr
    obtain ⟨e₁, r₁⟩ := refreshIter_size (K := K) h₁
    obtain ⟨e₂, r₂⟩ := refreshPulls_size (K := K) h₂
    have := ih₃ ((hr.app r₁).app r₂); have := ih₄ hr
    have := (sPulls K).eq hl fun i a b => ih₅ i a b hr
    simp only [szE, szG]; omega
  | exp_MATCH hl _ hl' _ ih ih' =>
    intro hr; have := (sAs K).eq hl fun i a b => ih i a b hr
    have := (sCls K).eq hl' fun i a b => ih' i a b hr
    simp only [szE]; omega
  | sym_SEQ hl _ ih | sym_ALT hl _ ih => intro hr; have := (sGs K).eq hl fun i a b => ih i a b hr; simp only [szG]; omega
  | param_FUN _ _ hl _ _ ih₁ ih₂ ih₃ | param_GRAM _ _ hl _ _ ih₁ ih₂ ih₃ =>
    intro hr; have := (sPs K).eq hl fun i a b => ih₂ i a b hr
    have := ih₁.1; have := ih₃ (hr.app ih₁.2)
    simp only [szP]; omega
  | prem_REL hl _ _ ih₁ ih₂ =>
    intro hr; have := (sAs K).eq hl fun i a b => ih₁ i a b hr; have := ih₂ hr
    simp only [szPr]; omega
  | prem_LET hl _ _ _ ih₁ ih₂ ih₃ =>
    intro hr; have := (sPs K).eq hl fun i a b => ih₁ i a b hr; have := ih₂ hr; have := ih₃ hr
    simp only [szPr]; omega
  | prem_ITER h₁ h₂ _ _ _ _ _ hl _ hl' _ ih₃ ih₄ ih₅ ih₆ ih₇ =>
    intro hr
    obtain ⟨e₁, r₁⟩ := refreshIter_size (K := K) h₁
    obtain ⟨e₂, r₂⟩ := refreshPulls_size (K := K) h₂
    have := ih₃.1; have := ih₄ ((hr.app r₁).app r₂); have := ih₅ hr
    have := (sPulls K).eq hl fun i a b => ih₆ i a b hr
    have := (sPushs K).eq hl' fun i a b => ih₇ i a b (hr.app ih₃.2)
    simp only [szPr]; omega
  | quantprems _ _ hl _ hl' _ ih₁ ih₂ ih₃ =>
    intro hr; have := ih₁.1; have := (sPs K).eq hl fun i a b => ih₂ i a b hr
    have := (sPrs K).eq hl' fun i a b => ih₃ i a b (hr.app ih₁.2)
    simp only [szQp]; omega
  | typprems _ _ _ _ _ hl _ hl' _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
    intro hr; have := ih₁.1; have := ih₂.1; have := ih₃.1; have := ih₄ hr
    have := (sPs K).eq hl fun i a b => ih₅ i a b (hr.app ih₁.2)
    have := (sPrs K).eq hl' fun i a b => ih₆ i a b ((hr.app ih₁.2).app ih₂.2)
    simp only [szTp, szQp]; omega
  | expprems _ _ hl _ ih₁ ih₂ ih₃ =>
    intro hr; have := ih₁.1; have := ih₂ (hr.app ih₁.2)
    have := (sPrs K).eq hl fun i a b => ih₃ i a b hr
    simp only [szEp]; omega
  | inst _ _ hl _ hl' _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro hr; have := ih₁.1; have := (sPs K).eq hl fun i a b => ih₂ i a b hr
    have := (sAs K).eq hl' fun i a b => ih₃ i a b (hr.app ih₁.2); have := ih₄ (hr.app ih₁.2)
    simp only [szInst]; omega
  | clause _ _ hl _ hl' _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro hr; have := ih₁.1; have := (sPs K).eq hl fun i a b => ih₂ i a b hr
    have := (sAs K).eq hl' fun i a b => ih₃ i a b (hr.app ih₁.2); have := ih₄ (hr.app ih₁.2)
    simp only [szCl]; omega
  | _ => intro _; rfl

/-! ## Existence -/

/-- Any piece of syntax. -/
inductive Syn where
  | T (t : Typ) | Dt (t : DefTyp) | Tb (t : TypBind) | Tf (t : TypField) | Tc (t : TypCase) | Tp (t : TypPrems)
  | Qp (t : QuantPrems) | I (t : Iter) | E (t : Exp) | F (t : ExpField) | Pull (t : ExpPull) | Push (t : ExpPush)
  | Ep (t : ExpPrems) | Path (t : Path) | G (t : Sym) | A (t : Arg) | P (t : Param) | Pr (t : Prem)
  | Inst (t : Inst) | Cl (t : Clause)
  | rPs (t : List Param) | rTbs (t : List TypBind) | rPrs (t : List Prem) | rT (t : Typ) | rPr (t : Prem)

def Syn.sz (K : ℕ) : Syn → ℕ
  | .T t => szT K t | .Dt t => szDt K t | .Tb t => szTb K t | .Tf t => szTf K t | .Tc t => szTc K t | .Tp t => szTp K t
  | .Qp t => szQp K t | .I t => szI K t | .E t => szE K t | .F t => szF K t | .Pull t => szPull K t
  | .Push t => szPush K t | .Ep t => szEp K t | .Path t => szPath K t | .G t => szG K t | .A t => szA K t
  | .P t => szP K t | .Pr t => szPr K t | .Inst t => szInst K t | .Cl t => szCl K t
  | .rPs t => szPs K t | .rTbs t => szTbs K t | .rPrs t => szPrs K t + 1 | .rT t => szT K t | .rPr t => szPr K t

/-- It has a substitution (or refreshing) result. New names can avoid any given names. -/
def Syn.Ok (Fresh : Id → Prop) : Syn → Prop
  | .T t => ∀ s, ∃ t', SubstR Fresh (.typ s t t')
  | .Dt t => ∀ s, ∃ t', SubstR Fresh (.deftyp s t t')
  | .Tb t => ∀ s, ∃ t', SubstR Fresh (.typbind s t t')
  | .Tf t => ∀ s, ∃ t', SubstR Fresh (.typfield s t t')
  | .Tc t => ∀ s, ∃ t', SubstR Fresh (.typcase s t t')
  | .Tp t => ∀ s, ∃ t', SubstR Fresh (.typprems s t t')
  | .Qp t => ∀ s, ∃ t', SubstR Fresh (.quantprems s t t')
  | .I t => ∀ s, ∃ t', SubstR Fresh (.iter s t t')
  | .E t => ∀ s, ∃ t', SubstR Fresh (.exp s t t')
  | .F t => ∀ s, ∃ t', SubstR Fresh (.expfield s t t')
  | .Pull t => ∀ s, ∃ t', SubstR Fresh (.exppull s t t')
  | .Push t => ∀ s, ∃ t', SubstR Fresh (.exppush s t t')
  | .Ep t => ∀ s, ∃ t', SubstR Fresh (.expprems s t t')
  | .Path t => ∀ s, ∃ t', SubstR Fresh (.path s t t')
  | .G t => ∀ s, ∃ t', SubstR Fresh (.sym s t t')
  | .A t => ∀ s, ∃ t', SubstR Fresh (.arg s t t')
  | .P t => ∀ s, ∃ t', SubstR Fresh (.param s t t')
  | .Pr t => ∀ s, ∃ t', SubstR Fresh (.prem s t t')
  | .Inst t => ∀ s, ∃ t', SubstR Fresh (.inst s t t')
  | .Cl t => ∀ s, ∃ t', SubstR Fresh (.clause s t t')
  | .rPs t => ∀ xs : List Id, ∃ t' s, SubstR Fresh (.refreshParams t t' s) ∧ ∀ p ∈ t', p.name ∉ xs
  | .rTbs t => ∃ t' s, SubstR Fresh (.refreshTypbinds t t' s)
  | .rPrs t => ∃ t' s, SubstR Fresh (.refreshPrems t t' s)
  | .rT t => ∃ t' s, SubstR Fresh (.refreshTyp t t' s)
  | .rPr t => ∃ t' s, SubstR Fresh (.refreshPrem t t' s)

/-- The names among the values of `s`. -/
def capNames (s : Subst) : List Id :=
  (s.exp.filterMap fun p => match p.2 with | .var x => some x | _ => none) ++
    s.typ.filterMap fun p => match p.2 with | .var x [] => some x | _ => none

theorem noCap_of {s : Subst} {qs : List Param} (h : ∀ q ∈ qs, q.name ∉ capNames s) : NoCap s qs := fun q hq =>
  ⟨fun z hz => h q hq (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hz, rfl⟩)),
    fun z hz => h q hq (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hz, rfl⟩))⟩

theorem all2_ex {α β : Type} {R : α → β → Prop} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, R x y) →
    ∃ ys : List β, xs.length = ys.length ∧ All2 R xs ys
  | [], _ => ⟨[], rfl, fun i h => by simp at h⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hl, hys⟩ := all2_ex (xs := xs) fun z hz => h z (by simp [hz])
    refine ⟨y :: ys, by simp [hl], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero => exact hy
    | succ i => exact hys i (by simpa using h₁) (by simpa using h₂)

theorem optR_ex {α β : Type} {R : α → β → Prop} {o : Option α} (h : ∀ x, o = some x → ∃ y, R x y) :
    ∃ o' : Option β, o.isSome = o'.isSome ∧ OptR R o o' := by
  cases o with
  | none => exact ⟨none, rfl, fun a b h => by cases h⟩
  | some x => obtain ⟨y, hy⟩ := h x rfl; exact ⟨some y, rfl, fun a b h h' => by cases h; cases h'; exact hy⟩

theorem substFun_ex (s : Subst) (x : Id) : ∃ y, SubstFun s x y := by
  by_cases h : ∃ y, (x, y) ∈ s.fun_
  · obtain ⟨y, h⟩ := h; obtain ⟨y, h⟩ := Last.ex h; exact ⟨y, .inl h⟩
  · exact ⟨x, .inr ⟨fun y hy => h ⟨y, hy⟩, rfl⟩⟩

variable (hF : ∀ xs : List Id, ∃ x, Fresh x ∧ x ∉ xs)
include hF

theorem refreshPulls_ex : ∀ (eps : List ExpPull) (xs : List Id), ∃ eps' s, RefreshExppulls Fresh eps eps' s ∧
    (eps'.map (·.x)).Nodup ∧ ∀ x ∈ eps'.map (·.x), x ∉ xs
  | [], xs => ⟨[], {}, ⟨[], rfl, rfl, fun i h => by simp at h, rfl⟩, by simp, by simp⟩
  | .mk x t e :: eps, xs => by
    obtain ⟨x', hx, hx'⟩ := hF xs
    obtain ⟨eps', s, ⟨ss, hl, hl', hi, rfl⟩, hn, ha⟩ := refreshPulls_ex eps (x' :: xs)
    refine ⟨.mk x' t e :: eps', _, ⟨{ exp := [(x, .var x')] } :: ss, by simp [hl], by simp [hl'], ?_, rfl⟩, ?_, ?_⟩
    · intro i h₁ h₂ h₃
      cases i with
      | zero => exact ⟨x', ⟨hx, rfl⟩, rfl⟩
      | succ i => exact hi i (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun h => ha _ h (by simp [ExpPull.x]), hn⟩
    · intro y hy
      simp only [List.map_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx'
      · exact fun h => ha y hy (by simp [h])

theorem refreshPushs_ex : ∀ (eqs : List ExpPush), ∃ eqs' s, RefreshExppushs Fresh eqs eqs' s
  | [] => ⟨[], {}, ⟨[], rfl, rfl, fun i h => by simp at h, rfl⟩⟩
  | .mk e x t :: eqs => by
    obtain ⟨x', hx, -⟩ := hF []
    obtain ⟨eqs', s, ⟨ss, hl, hl', hi, rfl⟩⟩ := refreshPushs_ex eqs
    refine ⟨.mk e x' t :: eqs', _, ⟨{ exp := [(x, .var x')] } :: ss, by simp [hl], by simp [hl'], ?_, rfl⟩⟩
    intro i h₁ h₂ h₃
    cases i with
    | zero => exact ⟨x', ⟨hx, rfl⟩, rfl⟩
    | succ i => exact hi i (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)

/-- The variables among the values of `s`. -/
theorem iter_ex (it : Iter) (eps : List ExpPull) (s : Subst) : ∃ it' s' eps' s'', RefreshIter Fresh it it' s' ∧
    RefreshExppulls Fresh eps eps' s'' ∧ (iterVars it' eps').Nodup ∧
    ∀ x ∈ iterVars it' eps', ∀ z, (z, Exp.var x) ∉ s.exp := by
  let vs : List Id := s.exp.filterMap fun p => match p.2 with | .var x => some x | _ => none
  have hvs : ∀ x, x ∉ vs → ∀ z, (z, Exp.var x) ∉ s.exp := fun x hx z hz =>
    hx (List.mem_filterMap.mpr ⟨_, hz, rfl⟩)
  obtain ⟨y', hy, hy'⟩ := hF vs
  obtain ⟨eps', s'', h1, h2, h3⟩ := refreshPulls_ex hF eps (y' :: vs)
  have h4 : ∀ x ∈ eps'.map (·.x), ∀ z, (z, Exp.var x) ∉ s.exp := fun x hx => hvs x fun h => h3 x hx (by simp [h])
  cases it with
  | sup y e =>
    refine ⟨.sup y' e, _, eps', s'', ⟨y', ⟨hy, rfl⟩, rfl⟩, h1, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun h => h3 _ h (by simp), h2⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hvs _ hy', h4 x hx]
  | _ => exact ⟨_, _, eps', s'', ⟨rfl, rfl⟩, h1, h2, h4⟩

theorem subst_ex (K : ℕ) : ∀ (n : ℕ) (x : Syn), x.sz K ≤ n → n < K → x.Ok Fresh := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hK
  have sub : ∀ y : Syn, y.sz K < x.sz K → y.Ok Fresh := fun y hy => ih (y.sz K) (by omega) y le_rfl (by omega)
  have lst : ∀ {α : Type} (C : α → Syn) {F : List α → ℕ} {xs : List α}, SumOf F (fun a => (C a).sz K) →
      F xs < x.sz K → ∀ a ∈ xs, (C a).Ok Fresh := fun C F xs hS hlt a ha => sub _ (lt_of_le_of_lt (hS.mem a ha) hlt)
  -- lists of parts, all with the same substitution
  have As : ∀ {as : List Arg} (s : Subst), szAs K as < x.sz K →
      ∃ as', as.length = as'.length ∧ All2 (fun a b => SubstR Fresh (.arg s a b)) as as' :=
    fun s h => all2_ex fun a ha => lst .A (sAs K) h a ha s
  have Ps : ∀ {ps : List Param} (s : Subst), szPs K ps < x.sz K →
      ∃ ps', ps.length = ps'.length ∧ All2 (fun a b => SubstR Fresh (.param s a b)) ps ps' :=
    fun s h => all2_ex fun a ha => lst .P (sPs K) h a ha s
  have Prs : ∀ {ps : List Prem} (s : Subst), szPrs K ps < x.sz K →
      ∃ ps', ps.length = ps'.length ∧ All2 (fun a b => SubstR Fresh (.prem s a b)) ps ps' :=
    fun s h => all2_ex fun a ha => lst .Pr (sPrs K) h a ha s
  have Es : ∀ {es : List Exp} (s : Subst), szEs K es < x.sz K →
      ∃ es', es.length = es'.length ∧ All2 (fun a b => SubstR Fresh (.exp s a b)) es es' :=
    fun s h => all2_ex fun a ha => lst .E (sEs K) h a ha s
  have Pulls : ∀ {es : List ExpPull} (s : Subst), szPulls K es < x.sz K →
      ∃ es', es.length = es'.length ∧ All2 (fun a b => SubstR Fresh (.exppull s a b)) es es' :=
    fun s h => all2_ex fun a ha => lst .Pull (sPulls K) h a ha s
  have Pushs : ∀ {es : List ExpPush} (s : Subst), szPushs K es < x.sz K →
      ∃ es', es.length = es'.length ∧ All2 (fun a b => SubstR Fresh (.exppush s a b)) es es' :=
    fun s h => all2_ex fun a ha => lst .Push (sPushs K) h a ha s
  have Qo : ∀ {o : Option QuantPrems} (s : Subst), szQpo K o < x.sz K →
      ∃ o', o.isSome = o'.isSome ∧ OptR (fun a b => SubstR Fresh (.quantprems s a b)) o o' :=
    fun s h => optR_ex fun a ha => sub (.Qp a) (by subst ha; simpa [szQpo, Syn.sz] using h) s
  -- refreshed parts have the same size
  have rP : ∀ {ps : List Param} (s : Subst), szPs K ps < x.sz K → ∃ ps' s', SubstR Fresh (.refreshParams ps ps' s') ∧
      NoCap s ps' ∧ szPs K ps' < x.sz K := by
    intro ps s h
    obtain ⟨ps', s', h1, h2⟩ := sub (.rPs ps) h (capNames s)
    exact ⟨ps', s', h1, noCap_of h2, by rw [(size_keep (K := K) h1).1]; exact h⟩
  have rR : ∀ {ps : List Prem}, szPrs K ps + 1 < x.sz K → ∃ ps' s', SubstR Fresh (.refreshPrems ps ps' s') ∧
      szPrs K ps' < x.sz K := by
    intro ps h
    obtain ⟨ps', s', h1⟩ := sub (.rPrs ps) h
    exact ⟨ps', s', h1, by rw [(size_keep (K := K) h1).1]; omega⟩
  cases x with
  | T t =>
    intro s
    cases t with
    | op => exact ⟨_, .typ_optyp⟩
    | tup tbs =>
      obtain ⟨tbs', hl, h⟩ := all2_ex fun a ha => lst (xs := tbs) .Tb (sTbs K) (by simp [Syn.sz, szT]) a ha s
      exact ⟨_, .typ_TUP hl h⟩
    | iter t it =>
      obtain ⟨it', s', -, -, h1, -⟩ := iter_ex hF it [] s
      obtain ⟨t', h2⟩ := sub (.T t) (by simp [Syn.sz, szT] <;> omega) (s ++ s')
      obtain ⟨it'', h3⟩ := sub (.I it') (by simp [Syn.sz, szT, (refreshIter_size (K := K) h1).1] <;> omega) s
      exact ⟨_, .typ_ITER h1 h2 h3⟩
    | var y as =>
      by_cases h : (∃ t, (y, t) ∈ s.typ) ∧ as = []
      · obtain ⟨⟨t, h⟩, rfl⟩ := h; obtain ⟨t, h, hl⟩ := Last.ex h; exact ⟨t, .typ_VAR_subst h hl⟩
      · obtain ⟨as', hl, h'⟩ := As (as := as) s (by simp [Syn.sz, szT]); exact ⟨_, .typ_VAR h hl h'⟩
    | match_ y as is =>
      obtain ⟨as', hl, h⟩ := As (as := as) s (by simp [Syn.sz, szT] <;> omega)
      obtain ⟨is', hl', h'⟩ := all2_ex fun a ha => lst (xs := is) .Inst (sInsts K) (by simp [Syn.sz, szT] <;> omega) a ha s
      exact ⟨_, .typ_MATCH hl h hl' h'⟩
  | Dt t =>
    intro s
    cases t with
    | alias_ t => obtain ⟨t', h⟩ := sub (.T t) (by simp [Syn.sz, szDt]) s; exact ⟨_, .deftyp_ALIAS h⟩
    | struct tfs =>
      obtain ⟨l, hl, h⟩ := all2_ex fun a ha => lst (xs := tfs) .Tf (sTfs K) (by simp [Syn.sz, szDt]) a ha s
      exact ⟨_, .deftyp_STRUCT hl h⟩
    | variant tcs =>
      obtain ⟨l, hl, h⟩ := all2_ex fun a ha => lst (xs := tcs) .Tc (sTcs K) (by simp [Syn.sz, szDt]) a ha s
      exact ⟨_, .deftyp_VARIANT hl h⟩
  | Tb t => obtain ⟨y, t⟩ := t; intro s; obtain ⟨t', h⟩ := sub (.T t) (by simp [Syn.sz, szTb]) s; exact ⟨_, .typbind h⟩
  | Tf t => obtain ⟨y, t⟩ := t; intro s; obtain ⟨t', h⟩ := sub (.Tp t) (by simp [Syn.sz, szTf]) s; exact ⟨_, .typfield h⟩
  | Tc t => obtain ⟨y, t⟩ := t; intro s; obtain ⟨t', h⟩ := sub (.Tp t) (by simp [Syn.sz, szTc]) s; exact ⟨_, .typcase h⟩
  | Tp t =>
    obtain ⟨t, qs, prs⟩ := t
    intro s
    obtain ⟨t', s', h1⟩ := sub (.rT t) (by simp [Syn.sz, szTp] <;> omega)
    obtain ⟨qs', s'', h2, c2, z2⟩ := rP (ps := qs) (s ++ s') (by simp [Syn.sz, szTp, szQp] <;> omega)
    obtain ⟨prs', s''', h3, z3⟩ := rR (ps := prs) (by simp [Syn.sz, szTp, szQp] <;> omega)
    obtain ⟨t'', h4⟩ := sub (.T t') (by simp [Syn.sz, szTp, (size_keep (K := K) h1).1] <;> omega) s
    obtain ⟨qs'', hl, h5⟩ := Ps (s ++ s') z2
    obtain ⟨prs'', hl', h6⟩ := Prs (s ++ s' ++ s'') z3
    exact ⟨_, .typprems h1 h2 c2 h3 h4 hl h5 hl' h6⟩
  | Qp t =>
    obtain ⟨qs, prs⟩ := t
    intro s
    obtain ⟨qs', s', h2, c2, z2⟩ := rP (ps := qs) s (by simp [Syn.sz, szQp] <;> omega)
    obtain ⟨qs'', hl, h5⟩ := Ps s z2
    obtain ⟨prs'', hl', h6⟩ := Prs (ps := prs) (s ++ s') (by simp [Syn.sz, szQp] <;> omega)
    exact ⟨_, .quantprems h2 c2 hl h5 hl' h6⟩
  | I t =>
    intro s
    cases t with
    | quest => exact ⟨_, .iter_QUEST⟩
    | star => exact ⟨_, .iter_STAR⟩
    | plus => exact ⟨_, .iter_PLUS⟩
    | sup y e => obtain ⟨e', h⟩ := sub (.E e) (by simp [Syn.sz, szI]) s; exact ⟨_, .iter_SUP h⟩
  | E t =>
    intro s
    have one : ∀ e : Exp, szE K e < Syn.sz K (.E t) → ∃ e', SubstR Fresh (.exp s e e') := fun e h => sub (.E e) h s
    cases t with
    | num => exact ⟨_, .exp_num⟩
    | bool => exact ⟨_, .exp_BOOL⟩
    | text => exact ⟨_, .exp_TEXT⟩
    | var y =>
      by_cases h : ∃ e, (y, e) ∈ s.exp
      · obtain ⟨e, h⟩ := h; obtain ⟨e, h, hl⟩ := Last.ex h; exact ⟨e, .exp_VAR_subst h hl⟩
      · exact ⟨_, .exp_VAR fun e he => h ⟨e, he⟩⟩
    | un op e => obtain ⟨e', h⟩ := one e (by simp [Syn.sz, szE]); exact ⟨_, .exp_UN h⟩
    | lift e => obtain ⟨e', h⟩ := one e (by simp [Syn.sz, szE]); exact ⟨_, .exp_LIFT h⟩
    | sel e n => obtain ⟨e', h⟩ := one e (by simp [Syn.sz, szE]); exact ⟨_, .exp_SEL h⟩
    | len e => obtain ⟨e', h⟩ := one e (by simp [Syn.sz, szE]); exact ⟨_, .exp_LEN h⟩
    | cvt e a b => obtain ⟨e', h⟩ := one e (by simp [Syn.sz, szE]); exact ⟨_, .exp_CVT h⟩
    | bin op a b =>
      obtain ⟨a', h⟩ := one a (by simp [Syn.sz, szE] <;> omega); obtain ⟨b', h'⟩ := one b (by simp [Syn.sz, szE] <;> omega)
      exact ⟨_, .exp_BIN h h'⟩
    | cmp op a b =>
      obtain ⟨a', h⟩ := one a (by simp [Syn.sz, szE] <;> omega); obtain ⟨b', h'⟩ := one b (by simp [Syn.sz, szE] <;> omega)
      exact ⟨_, .exp_CMP h h'⟩
    | mem a b =>
      obtain ⟨a', h⟩ := one a (by simp [Syn.sz, szE] <;> omega); obtain ⟨b', h'⟩ := one b (by simp [Syn.sz, szE] <;> omega)
      exact ⟨_, .exp_MEM h h'⟩
    | cat a b =>
      obtain ⟨a', h⟩ := one a (by simp [Syn.sz, szE] <;> omega); obtain ⟨b', h'⟩ := one b (by simp [Syn.sz, szE] <;> omega)
      exact ⟨_, .exp_CAT h h'⟩
    | tup es => obtain ⟨es', hl, h⟩ := Es (es := es) s (by simp [Syn.sz, szE]); exact ⟨_, .exp_TUP hl h⟩
    | list es => obtain ⟨es', hl, h⟩ := Es (es := es) s (by simp [Syn.sz, szE]); exact ⟨_, .exp_LIST hl h⟩
    | inj t m e qp =>
      obtain ⟨t', h1⟩ := sub (.T t) (by simp [Syn.sz, szE] <;> omega) s
      obtain ⟨e', h2⟩ := one e (by simp [Syn.sz, szE] <;> omega)
      obtain ⟨qp', ho, h3⟩ := Qo (o := qp) s (by simp [Syn.sz, szE] <;> omega)
      exact ⟨_, .exp_INJ h1 h2 ho h3⟩
    | opt eo =>
      obtain ⟨eo', ho, h⟩ := optR_ex (R := fun a b => SubstR Fresh (.exp s a b)) (o := eo) fun a ha => one a (by
        subst ha; simp [Syn.sz, szE, szEo])
      exact ⟨_, .exp_OPT ho h⟩
    | str t fs =>
      obtain ⟨t', h1⟩ := sub (.T t) (by simp [Syn.sz, szE] <;> omega) s
      obtain ⟨fs', hl, h⟩ := all2_ex fun a ha => lst (xs := fs) .F (sFs K) (by simp [Syn.sz, szE] <;> omega) a ha s
      exact ⟨_, .exp_STR h1 hl h⟩
    | acc e p =>
      obtain ⟨e', h⟩ := one e (by simp [Syn.sz, szE] <;> omega)
      obtain ⟨p', h'⟩ := sub (.Path p) (by simp [Syn.sz, szE] <;> omega) s
      exact ⟨_, .exp_ACC h h'⟩
    | upd a p b =>
      obtain ⟨a', h⟩ := one a (by simp [Syn.sz, szE] <;> omega); obtain ⟨b', h''⟩ := one b (by simp [Syn.sz, szE] <;> omega)
      obtain ⟨p', h'⟩ := sub (.Path p) (by simp [Syn.sz, szE] <;> omega) s
      exact ⟨_, .exp_UPD h h' h''⟩
    | ext a p b =>
      obtain ⟨a', h⟩ := one a (by simp [Syn.sz, szE] <;> omega); obtain ⟨b', h''⟩ := one b (by simp [Syn.sz, szE] <;> omega)
      obtain ⟨p', h'⟩ := sub (.Path p) (by simp [Syn.sz, szE] <;> omega) s
      exact ⟨_, .exp_EXT h h' h''⟩
    | call y as =>
      obtain ⟨z, h⟩ := substFun_ex s y
      obtain ⟨as', hl, h'⟩ := As (as := as) s (by simp [Syn.sz, szE])
      exact ⟨_, .exp_CALL h hl h'⟩
    | iter e it eps =>
      obtain ⟨it', s', eps', s'', h1, h2, hd, hc⟩ := iter_ex hF it eps s
      obtain ⟨e', h3⟩ := sub (.E e) (by simp [Syn.sz, szE] <;> omega) (s ++ s' ++ s'')
      obtain ⟨it'', h4⟩ := sub (.I it') (by simp [Syn.sz, szE, (refreshIter_size (K := K) h1).1] <;> omega) s
      obtain ⟨eps'', hl, h5⟩ := Pulls (es := eps') s (by simp [Syn.sz, szE, (refreshPulls_size (K := K) h2).1] <;> omega)
      exact ⟨_, .exp_ITER h1 h2 hd hc h3 h4 hl h5⟩
    | sub e a b =>
      obtain ⟨e', h⟩ := one e (by simp [Syn.sz, szE] <;> omega)
      obtain ⟨a', h1⟩ := sub (.T a) (by simp [Syn.sz, szE] <;> omega) s
      obtain ⟨b', h2⟩ := sub (.T b) (by simp [Syn.sz, szE] <;> omega) s
      exact ⟨_, .exp_SUB h h1 h2⟩
    | match_ as cls =>
      obtain ⟨as', hl, h⟩ := As (as := as) s (by simp [Syn.sz, szE] <;> omega)
      obtain ⟨cls', hl', h'⟩ := all2_ex fun a ha => lst (xs := cls) .Cl (sCls K) (by simp [Syn.sz, szE] <;> omega) a ha s
      exact ⟨_, .exp_MATCH hl h hl' h'⟩
  | F t =>
    obtain ⟨a, e, qp⟩ := t
    intro s
    obtain ⟨e', h⟩ := sub (.E e) (by simp [Syn.sz, szF] <;> omega) s
    obtain ⟨qp', ho, h3⟩ := Qo (o := qp) s (by simp [Syn.sz, szF] <;> omega)
    exact ⟨_, .expfield h ho h3⟩
  | Pull t =>
    obtain ⟨y, t, e⟩ := t
    intro s
    obtain ⟨t', h⟩ := sub (.T t) (by simp [Syn.sz, szPull] <;> omega) s
    obtain ⟨e', h'⟩ := sub (.E e) (by simp [Syn.sz, szPull] <;> omega) s
    exact ⟨_, .exppull h h'⟩
  | Push t =>
    obtain ⟨e, y, t⟩ := t
    intro s
    obtain ⟨t', h⟩ := sub (.T t) (by simp [Syn.sz, szPush] <;> omega) s
    obtain ⟨e', h'⟩ := sub (.E e) (by simp [Syn.sz, szPush] <;> omega) s
    exact ⟨_, .exppush h' h⟩
  | Ep t =>
    obtain ⟨e, prs⟩ := t
    intro s
    have he : 1 ≤ szE K e := by cases e <;> simp [szE]
    obtain ⟨prs', s', h1, z1⟩ := rR (ps := prs) (by simp [Syn.sz, szEp] <;> omega)
    obtain ⟨e', h2⟩ := sub (.E e) (by simp [Syn.sz, szEp] <;> omega) (s ++ s')
    obtain ⟨prs'', hl, h3⟩ := Prs s z1
    exact ⟨_, .expprems h1 h2 hl h3⟩
  | Path t =>
    intro s
    cases t with
    | root => exact ⟨_, .path_ROOT⟩
    | the p => obtain ⟨p', h⟩ := sub (.Path p) (by simp [Syn.sz, szPath]) s; exact ⟨_, .path_THE h⟩
    | dot p a => obtain ⟨p', h⟩ := sub (.Path p) (by simp [Syn.sz, szPath]) s; exact ⟨_, .path_DOT h⟩
    | proj p a => obtain ⟨p', h⟩ := sub (.Path p) (by simp [Syn.sz, szPath]) s; exact ⟨_, .path_PROJ h⟩
    | idx p e =>
      obtain ⟨p', h⟩ := sub (.Path p) (by simp [Syn.sz, szPath] <;> omega) s
      obtain ⟨e', h'⟩ := sub (.E e) (by simp [Syn.sz, szPath] <;> omega) s
      exact ⟨_, .path_IDX h h'⟩
    | slice p a b =>
      obtain ⟨p', h⟩ := sub (.Path p) (by simp [Syn.sz, szPath] <;> omega) s
      obtain ⟨a', h'⟩ := sub (.E a) (by simp [Syn.sz, szPath] <;> omega) s
      obtain ⟨b', h''⟩ := sub (.E b) (by simp [Syn.sz, szPath] <;> omega) s
      exact ⟨_, .path_SLICE h h' h''⟩
  | G t =>
    intro s
    cases t with
    | num => exact ⟨_, .sym_NUM⟩
    | text => exact ⟨_, .sym_TEXT⟩
    | var y as =>
      by_cases h : as = [] ∧ ∃ g, (y, g) ∈ s.gram
      · obtain ⟨rfl, g, h⟩ := h; obtain ⟨g, h, hl⟩ := Last.ex h; exact ⟨g, .sym_VAR_subst h hl⟩
      obtain ⟨as', hl, h'⟩ := As (as := as) s (by simp [Syn.sz, szG])
      by_cases h2 : ∃ z, Last s.gram y (Sym.var z [])
      · obtain ⟨z, h2⟩ := h2; exact ⟨_, .sym_VAR_rename h h2 hl h'⟩
      · exact ⟨_, .sym_VAR h (fun z hz => h2 ⟨z, hz⟩) hl h'⟩
    | seq gs =>
      obtain ⟨l, hl, h⟩ := all2_ex fun a ha => lst (xs := gs) .G (sGs K) (by simp [Syn.sz, szG]) a ha s
      exact ⟨_, .sym_SEQ hl h⟩
    | alt gs =>
      obtain ⟨l, hl, h⟩ := all2_ex fun a ha => lst (xs := gs) .G (sGs K) (by simp [Syn.sz, szG]) a ha s
      exact ⟨_, .sym_ALT hl h⟩
    | range a b =>
      obtain ⟨a', h⟩ := sub (.G a) (by simp [Syn.sz, szG] <;> omega) s
      obtain ⟨b', h'⟩ := sub (.G b) (by simp [Syn.sz, szG] <;> omega) s
      exact ⟨_, .sym_RANGE h h'⟩
    | attr e g =>
      obtain ⟨a', h⟩ := sub (.E e) (by simp [Syn.sz, szG] <;> omega) s
      obtain ⟨b', h'⟩ := sub (.G g) (by simp [Syn.sz, szG] <;> omega) s
      exact ⟨_, .sym_ATTR h h'⟩
    | iter g it eps =>
      obtain ⟨it', s', eps', s'', h1, h2, hd, hc⟩ := iter_ex hF it eps s
      obtain ⟨e', h3⟩ := sub (.G g) (by simp [Syn.sz, szG] <;> omega) (s ++ s' ++ s'')
      obtain ⟨it'', h4⟩ := sub (.I it') (by simp [Syn.sz, szG, (refreshIter_size (K := K) h1).1] <;> omega) s
      obtain ⟨eps'', hl, h5⟩ := Pulls (es := eps') s (by simp [Syn.sz, szG, (refreshPulls_size (K := K) h2).1] <;> omega)
      exact ⟨_, .sym_ITER h1 h2 hd hc h3 h4 hl h5⟩
  | A t =>
    intro s
    cases t with
    | typ t => obtain ⟨t', h⟩ := sub (.T t) (by simp [Syn.sz, szA]) s; exact ⟨_, .arg_TYP h⟩
    | exp t => obtain ⟨t', h⟩ := sub (.E t) (by simp [Syn.sz, szA]) s; exact ⟨_, .arg_EXP h⟩
    | gram t => obtain ⟨t', h⟩ := sub (.G t) (by simp [Syn.sz, szA]) s; exact ⟨_, .arg_GRAM h⟩
    | fun_ y => obtain ⟨z, h⟩ := substFun_ex s y; exact ⟨_, .arg_FUN h⟩
  | P t =>
    intro s
    cases t with
    | typ => exact ⟨_, .param_TYP⟩
    | exp y t => obtain ⟨t', h⟩ := sub (.T t) (by simp [Syn.sz, szP]) s; exact ⟨_, .param_EXP h⟩
    | fun_ y ps t =>
      obtain ⟨ps', s', h1, c1, z1⟩ := rP (ps := ps) s (by simp [Syn.sz, szP] <;> omega)
      obtain ⟨ps'', hl, h2⟩ := Ps s z1
      obtain ⟨t', h3⟩ := sub (.T t) (by simp [Syn.sz, szP] <;> omega) (s ++ s')
      exact ⟨_, .param_FUN h1 c1 hl h2 h3⟩
    | gram y ps t =>
      obtain ⟨ps', s', h1, c1, z1⟩ := rP (ps := ps) s (by simp [Syn.sz, szP] <;> omega)
      obtain ⟨ps'', hl, h2⟩ := Ps s z1
      obtain ⟨t', h3⟩ := sub (.T t) (by simp [Syn.sz, szP] <;> omega) (s ++ s')
      exact ⟨_, .param_GRAM h1 c1 hl h2 h3⟩
  | Pr t =>
    intro s
    cases t with
    | else_ => exact ⟨_, .prem_ELSE⟩
    | not => simp [Syn.sz, szPr] at hx; omega
    | if_ e => obtain ⟨e', h⟩ := sub (.E e) (by simp [Syn.sz, szPr]) s; exact ⟨_, .prem_IF h⟩
    | rel y as e =>
      obtain ⟨as', hl, h'⟩ := As (as := as) s (by simp [Syn.sz, szPr] <;> omega)
      obtain ⟨e', h⟩ := sub (.E e) (by simp [Syn.sz, szPr] <;> omega) s
      exact ⟨_, .prem_REL hl h' h⟩
    | let_ qs a b =>
      obtain ⟨qs', hl, h⟩ := Ps (ps := qs) s (by simp [Syn.sz, szPr] <;> omega)
      obtain ⟨a', h1⟩ := sub (.E a) (by simp [Syn.sz, szPr] <;> omega) s
      obtain ⟨b', h2⟩ := sub (.E b) (by simp [Syn.sz, szPr] <;> omega) s
      exact ⟨_, .prem_LET hl h h1 h2⟩
    | iter pr it eps eqs =>
      obtain ⟨it', s', eps', s'', h1, h2, hd, hc⟩ := iter_ex hF it eps s
      obtain ⟨pr', s''', h3⟩ := sub (.rPr pr) (by simp [Syn.sz, szPr] <;> omega)
      obtain ⟨pr'', h4⟩ := sub (.Pr pr') (by simp [Syn.sz, szPr, (size_keep (K := K) h3).1] <;> omega) (s ++ s' ++ s'')
      obtain ⟨it'', h5⟩ := sub (.I it') (by simp [Syn.sz, szPr, (refreshIter_size (K := K) h1).1] <;> omega) s
      obtain ⟨eps'', hl, h6⟩ := Pulls (es := eps') s (by simp [Syn.sz, szPr, (refreshPulls_size (K := K) h2).1] <;> omega)
      obtain ⟨eqs', hl', h7⟩ := Pushs (es := eqs) (s ++ s''') (by simp [Syn.sz, szPr] <;> omega)
      exact ⟨_, .prem_ITER h1 h2 hd hc h3 h4 h5 hl h6 hl' h7⟩
  | Inst t =>
    obtain ⟨qs, as, dt⟩ := t
    intro s
    obtain ⟨qs', s', h2, c2, z2⟩ := rP (ps := qs) s (by simp [Syn.sz, szInst] <;> omega)
    obtain ⟨qs'', hl, h5⟩ := Ps s z2
    obtain ⟨as', hl', h6⟩ := As (as := as) (s ++ s') (by simp [Syn.sz, szInst] <;> omega)
    obtain ⟨dt', h7⟩ := sub (.Dt dt) (by simp [Syn.sz, szInst] <;> omega) (s ++ s')
    exact ⟨_, .inst h2 c2 hl h5 hl' h6 h7⟩
  | Cl t =>
    obtain ⟨qs, as, dt⟩ := t
    intro s
    obtain ⟨qs', s', h2, c2, z2⟩ := rP (ps := qs) s (by simp [Syn.sz, szCl] <;> omega)
    obtain ⟨qs'', hl, h5⟩ := Ps s z2
    obtain ⟨as', hl', h6⟩ := As (as := as) (s ++ s') (by simp [Syn.sz, szCl] <;> omega)
    obtain ⟨dt', h7⟩ := sub (.Ep dt) (by simp [Syn.sz, szCl] <;> omega) (s ++ s')
    exact ⟨_, .clause h2 c2 hl h5 hl' h6 h7⟩
  | rPs t =>
    intro xs
    cases t with
    | nil => exact ⟨[], {}, .refreshParams_nil, by simp⟩
    | cons p ps =>
      obtain ⟨x', hf, hx'⟩ := hF xs
      obtain ⟨p', s₁, h1, hn⟩ : ∃ p' s₁, RefreshParam Fresh p p' s₁ ∧ p'.name = x' := by
        cases p <;> exact ⟨_, _, ⟨x', ⟨hf, rfl⟩, rfl⟩, rfl⟩
      have hr := refreshParam_size (K := K) h1
      have hp : 1 ≤ szP K p := by cases p <;> simp [szP]
      obtain ⟨qs, hl, h2⟩ := Ps (ps := ps) s₁ (by simp [Syn.sz, szPs] <;> omega)
      have hz : szPs K qs = szPs K ps := (sPs K).eq hl fun i a b => size_keep (K := K) (h2 i a b) hr.2
      obtain ⟨ps', s, h3, h4⟩ := sub (.rPs qs) (by simp [Syn.sz, szPs, hz] <;> omega) (x' :: xs)
      refine ⟨p' :: ps', _, .refreshParams_cons h1 ?_ hl h2 h3, ?_⟩
      · rw [hn]; intro h; obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h; exact h4 q hq (by simp [hq'])
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [hn]; exact hx'
        · exact fun h => h4 q hq (by simp [h])
  | rTbs t =>
    cases t with
    | nil => exact ⟨[], {}, .refreshTypbinds_nil⟩
    | cons p ps =>
      obtain ⟨y, t⟩ := p
      obtain ⟨x', hf, -⟩ := hF []
      obtain ⟨qs, hl, h2⟩ := all2_ex fun a ha =>
        lst (xs := ps) .Tb (sTbs K) (by simp [Syn.sz, szTbs, szTb] <;> omega) a ha { exp := [(y, .var x')] }
      have hz : szTbs K qs = szTbs K ps := (sTbs K).eq hl fun i a b => size_keep (K := K) (h2 i a b) .one
      obtain ⟨ps', s, h3⟩ := sub (.rTbs qs) (by simp [Syn.sz, szTbs, szTb, hz] <;> omega)
      exact ⟨_, _, .refreshTypbinds_cons ⟨x', ⟨hf, rfl⟩, rfl⟩ hl h2 h3⟩
  | rPrs t =>
    cases t with
    | nil => exact ⟨[], {}, .refreshPrems_nil⟩
    | cons p ps =>
      have hp : 1 ≤ szPr K p := by cases p <;> simp [szPr] <;> omega
      obtain ⟨p', s₁, h1⟩ := sub (.rPr p) (by simp [Syn.sz, szPrs] <;> omega)
      have hr := size_keep (K := K) h1
      obtain ⟨qs, hl, h2⟩ := Prs (ps := ps) s₁ (by simp [Syn.sz, szPrs] <;> omega)
      have hz : szPrs K qs = szPrs K ps := (sPrs K).eq hl fun i a b => size_keep (K := K) (h2 i a b) hr.2
      obtain ⟨ps', s, h3⟩ := sub (.rPrs qs) (by simp [Syn.sz, szPrs, hz] <;> omega)
      exact ⟨_, _, .refreshPrems_cons h1 hl h2 h3⟩
  | rT t =>
    cases t with
    | tup tbs => obtain ⟨tbs', s, h⟩ := sub (.rTbs tbs) (by simp [Syn.sz, szT]); exact ⟨_, _, .refreshTyp_TUP h⟩
    | op => exact ⟨_, _, .refreshTyp_optyp⟩
    | iter => exact ⟨_, _, .refreshTyp_ITER⟩
    | var => exact ⟨_, _, .refreshTyp_VAR⟩
    | match_ => exact ⟨_, _, .refreshTyp_MATCH⟩
  | rPr t =>
    cases t with
    | else_ => exact ⟨_, _, .refreshPrem_ELSE⟩
    | not => simp [Syn.sz, szPr] at hx; omega
    | if_ e => exact ⟨_, _, .refreshPrem_IF⟩
    | rel => exact ⟨_, _, .refreshPrem_REL⟩
    | let_ qs a b =>
      obtain ⟨qs', s, h, -, -⟩ := rP (ps := qs) {} (by simp [Syn.sz, szPr] <;> omega)
      obtain ⟨a', h1⟩ := sub (.E a) (by simp [Syn.sz, szPr] <;> omega) s
      exact ⟨_, _, .refreshPrem_LET h h1⟩
    | iter pr it eps eqs => obtain ⟨eqs', s, h⟩ := refreshPushs_ex hF eqs; exact ⟨_, _, .refreshPrem_ITER h⟩

end

end Formal
