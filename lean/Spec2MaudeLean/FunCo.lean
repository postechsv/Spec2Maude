import Spec2MaudeLean.FunMn

/-!
# Conditions on numbers (step H7 of `PLAN.md`)

`CoT c P`: `P` is the translation of the condition `c`: a comparison (`<`, `<=`) of two numbers, or `and` of two comparisons.
`co_eval`: both have the same truth value, or `c` has none and `P` does not become `true`.

`PairOp`: an associative and commutative operator applied to two terms that are not applications of it: only their order can
change (`PairOp.axEq`), so `and` with a stuck argument stays (`and_nt`).
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true
open DefMaude Check Encode RuleTr

/-- `g` has no identity element and is not built in; it may be associative and commutative. -/
structure PairOp (M : Module) (g : Name) : Prop where
  special : ∀ d ∈ M.ops, d.name = g → ¬ IsSpecial d
  poly : ∀ d ∈ M.ops, d.name = g → d.range ≠ "Universal"
  idOp : ∀ d ∈ M.ops, ∀ e, Attr.id e ∈ d.attrs ∨ Attr.leftId e ∈ d.attrs ∨ Attr.rightId e ∈ d.attrs →
    d.name ≠ g ∧ ∀ d' ∈ M.ops, d'.name = g → ¬ SameKind M (baseSort d'.range) (baseSort (d.domain.headD ""))
  iter : ∀ d ∈ M.ops, Attr.iter ∈ d.attrs → d.name ≠ g ∧ ∀ n, iterName d.name n ≠ g
  mbs : ∀ q ∈ M.mbs, q.AppOf (· ≠ g)
  nk : NoKindSub M

/-- `t` is `g(a, b)`, in one order or the other. -/
def Pr (M : Module) (g : Name) (a b t : Term) : Prop := ∃ x y, t = .app g [x, y] ∧ ((AxEq M x a ∧ AxEq M y b) ∨ (AxEq M x b ∧ AxEq M y a))
/-- `a` is no application of `g`. -/
def NG (M : Module) (g : Name) (a : Term) : Prop := ∀ as, ¬ AxEq M (.app g as) a

section
variable {M : Module} {g : Name} {a b : Term}

theorem pr_cong {x y : Term} (h : AxEq M x y) (hp : Pr M g a b (.app f (xs ++ x :: ys))) : Pr M g a b (.app f (xs ++ y :: ys)) := by
  obtain ⟨u, v, he, hd⟩ := hp
  simp only [Term.app.injEq] at he
  obtain ⟨rfl, he⟩ := he
  match xs, ys, he with
  | [], [w], he =>
    simp only [List.nil_append, List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
    exact ⟨y, w, rfl, hd.imp (fun ⟨h1, h2⟩ => ⟨h.symm.trans h1, h2⟩) fun ⟨h1, h2⟩ => ⟨h.symm.trans h1, h2⟩⟩
  | [w], [], he =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
    exact ⟨w, y, rfl, hd.imp (fun ⟨h1, h2⟩ => ⟨h1, h.symm.trans h2⟩) fun ⟨h1, h2⟩ => ⟨h1, h.symm.trans h2⟩⟩
  | [], [], he => simp at he
  | [], _ :: _ :: _, he => simp at he
  | [_], _ :: _, he => simp at he
  | _ :: _ :: _, _, he => simp at he

mutual
theorem PairOp.axEq (h : PairOp M g) (ha : NG M g a) (hb : NG M g b) : AxEq M t u → (Pr M g a b t → Pr M g a b u) ∧ (Pr M g a b u → Pr M g a b t)
  | .refl => ⟨id, id⟩
  | .symm h' => (h.axEq ha hb h').symm
  | .trans h₁ h₂ => ⟨fun hp => (h.axEq ha hb h₂).1 ((h.axEq ha hb h₁).1 hp), fun hp => (h.axEq ha hb h₁).2 ((h.axEq ha hb h₂).2 hp)⟩
  | .cong h' => ⟨pr_cong h', pr_cong h'.symm⟩
  | .assoc (f := f) (xs := xs) (ys := ys) (zs := zs) _ _ _ _ hy hxz => by
    constructor
    · rintro ⟨u, v, he, hd⟩
      simp only [Term.app.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hm : Term.app f ys ∈ [u, v] := by rw [← he]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [(ha _ h1).elim, (hb _ h1).elim, (hb _ h2).elim, (ha _ h2).elim]
    · rintro ⟨u, v, he, -⟩
      simp only [Term.app.injEq] at he
      have h1 := congrArg List.length he.2
      have h2 : 0 < (xs ++ zs).length := List.length_pos_iff.mpr hxz
      simp at h1 h2; omega
  | .comm _ _ _ _ _ => by
    constructor <;> (rintro ⟨u, v, he, hd⟩; simp only [Term.app.injEq, List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact ⟨_, _, rfl, hd.symm.imp And.symm And.symm⟩)
  | .leftId (e := e) hd hn he hk => by
    have hi := h.idOp _ hd e (by tauto)
    refine ⟨fun ⟨u, v, he, _⟩ => ?_, fun hp => ?_⟩
    · simp only [Term.app.injEq] at he; exact (hi.1 (hn.trans he.1)).elim
    · obtain ⟨d', h1, h2, h3⟩ := h.inKind ha hb hk hp; exact (hi.2 d' h1 h2 h3).elim
  | .rightId (e := e) hd hn he hk => by
    have hi := h.idOp _ hd e (by tauto)
    refine ⟨fun ⟨u, v, he, _⟩ => ?_, fun hp => ?_⟩
    · simp only [Term.app.injEq] at he; exact (hi.1 (hn.trans he.1)).elim
    · obtain ⟨d', h1, h2, h3⟩ := h.inKind ha hb hk hp; exact (hi.2 d' h1 h2 h3).elim
  | .iter1 (d := d) hd hn ha' _ => by
    have hi := h.iter _ hd ha'
    subst hn
    exact ⟨fun ⟨u, v, he, _⟩ => by simp at he, fun ⟨u, v, he, _⟩ => by simp at he⟩
  | .iterSucc (d := d) hd hn ha' _ => by
    subst hn
    exact ⟨fun ⟨u, v, he, _⟩ => by simp at he, fun ⟨u, v, he, _⟩ => by simp at he⟩
theorem PairOp.hasSort (h : PairOp M g) (ha : NG M g a) (hb : NG M g b) : HasSort M t s → Pr M g a b t → ∃ d ∈ M.ops, d.name = g ∧ SameKind M (baseSort d.range) (baseSort s)
  | .const, ⟨_, _, he, _⟩ => by cases he
  | .app hd hn _ _ _, ⟨_, _, he, _⟩ => by simp only [Term.app.injEq] at he; exact ⟨_, hd, hn.trans he.1, .refl⟩
  | .poly hd hn _ _ _ hr, ⟨_, _, he, _⟩ => by simp only [Term.app.injEq] at he; exact (h.poly _ hd (hn.trans he.1) hr).elim
  | .sub h' hs, hp => by obtain ⟨d, h1, h2, h3⟩ := h.hasSort ha hb h' hp; exact ⟨d, h1, h2, h3.trans' ((SameKind.up hs .refl).base h.nk)⟩
  | .mb hq _, ⟨_, _, he, _⟩ => by
    obtain ⟨f, bs, ht, hf⟩ := h.mbs _ hq
    rw [ht] at he; simp only [Term.subst, Term.app.injEq] at he; exact (hf he.1).elim
  | .ax h' h'', hp => h.hasSort ha hb h'' ((h.axEq ha hb h').1 hp)
theorem PairOp.inKind (h : PairOp M g) (ha : NG M g a) (hb : NG M g b) : InKind M t s → Pr M g a b t → ∃ d ∈ M.ops, d.name = g ∧ SameKind M (baseSort d.range) (baseSort s)
  | .mk h' hs, hp => by obtain ⟨d, h1, h2, h3⟩ := h.hasSort ha hb h' hp; exact ⟨d, h1, h2, h3.trans' hs⟩
end

/-- A pattern that matches only terms with a sort, or applications of `_xor_`. -/
def boolP : Term → Bool
  | .var _ s => !isKind s && s != "Universal"
  | .const _ s => !isKind s
  | .app f _ => f == "_xor_"

def pairB (M : Module) (g : Name) : Bool :=
  (M.ops.all fun d => d.name != g || (!d.attrs.any Attr.isSpecial && d.range != "Universal")) &&
  (M.ops.all fun d => !d.attrs.any Attr.isId || (d.name != g && M.ops.all fun d' => d'.name != g || notKindB M (baseSort d'.range) (baseSort (d.domain.headD "")))) &&
  (M.ops.all fun d => !d.attrs.any Attr.isIter || (d.name != g && !iterPrefixed d.name g)) &&
  M.mbs.all (Mb.appB fun f => f != g) && (M.subsorts.all fun p => !isKind p.1 && !isKind p.2) &&
  M.eqs.all fun q => decide (topOp q.lhs ≠ some g) || match q.lhs with | .app _ [p, q] => boolP p && boolP q | _ => false

theorem pairB_sound (h : pairB M g = true) : PairOp M g ∧ ∀ q ∈ M.eqs, topOp q.lhs = some g → ∃ p₁ p₂, q.lhs = .app g [p₁, p₂] ∧ boolP p₁ = true ∧ boolP p₂ = true := by
  simp only [pairB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨⟨fun d hd hn => ?_, fun d hd hn => ?_, fun d hd e he => ?_, fun d hd hi => ?_, fun q hq => ?_, fun p hp => by simpa using h5 p hp⟩, fun q hq ht => ?_⟩
  · have := h1 d hd; simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this; exact notSpecial this.1
  · have := h1 d hd; simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at this; exact this.2
  · have h7 : d.attrs.any Attr.isId = true := by rcases he with he | he | he <;> exact List.any_eq_true.mpr ⟨_, he, rfl⟩
    have := h2 d hd
    simp only [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1, fun d' hd' hn => notKindB_sound ((this.2 d' hd').resolve_left fun h => h hn)⟩
  · have h7 : d.attrs.any Attr.isIter = true := List.any_eq_true.mpr ⟨_, hi, rfl⟩
    have := h3 d hd
    simp only [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    exact ⟨this.1, fun n => ne_iterName this.2 n⟩
  · obtain ⟨f, as, h7, h8⟩ := Mb.appB_sound (h4 q hq); exact ⟨f, as, h7, by simpa using h8⟩
  · have := h6 q hq
    simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
    split at this
    · rename_i f p₁ p₂ hl
      rw [hl] at ht; simp only [topOp, Option.some.injEq] at ht; subst ht
      rw [Bool.and_eq_true] at this; exact ⟨p₁, p₂, hl, this⟩
    · cases this

/-- `g(a, b)` does not reduce if `a` and `b` do not and `b` is matched by no pattern. -/
theorem PairOp.canonical {E : Engine} (hE : E.Sound M) (h : PairOp M g) (hr : ∀ q ∈ M.eqs, topOp q.lhs ≠ none) (he : ∀ q ∈ M.eqs, topOp q.lhs = some g → ∃ p₁ p₂, q.lhs = .app g [p₁, p₂] ∧ boolP p₁ = true ∧ boolP p₂ = true)
    (ha : NG M g a) (hb : NG M g b) (ca : Canonical M E a) (cb : Canonical M E b) (hs : ∀ s, isKind s = false → ¬ HasSort M b s) (hx : NG M "_xor_" b) : Canonical M E (.app g [a, b]) ∧ Canonical M E (.app g [b, a]) := by
  -- no pattern matches `b`
  have pno : ∀ {p : Term} {σ : Subst}, boolP p = true → SubstOk M σ → (∀ x ∈ p.vars, x ∈ σ.map Prod.fst) → ¬ AxEq M (p.subst σ) b := by
    intro p σ hp hσ hv h1
    cases p with
    | var X s =>
      simp only [boolP, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hp
      obtain ⟨t, h2⟩ := sig_mem.mp (hv (X, s) (by simp [Term.vars]))
      have h3 : Term.subst σ (.var X s) = t := by simp [Term.subst, h2]
      rw [h3] at h1
      cases hσ _ _ _ (Sk.other.lookup_mem2 h2) with
      | sort _ _ hh => exact hs s hp.1 (.ax h1.symm hh)
      | kind k => rw [hp.1] at k; cases k
      | universal => exact hp.2 rfl
    | const c s => simp only [boolP, Bool.not_eq_true'] at hp; exact hs s hp (.ax h1.symm (by simp only [Term.subst]; exact .const))
    | app f ps => simp only [boolP, beq_iff_eq] at hp; subst hp; exact hx _ (by simpa only [Term.subst] using h1)
  have key : ∀ {t u}, EqStep M E t u → Pr M g a b t → False := by
    intro t u h'
    -- an equation whose left-hand side is such a term
    have eqno : ∀ {q : Stmt} {σ : Subst}, q ∈ M.eqs → SubstOk M σ → Binds σ q.lhs → Pr M g a b (q.lhs.subst σ) → False := by
      rintro q σ hq hσ hB ⟨x, y, h1, h2⟩
      have h3 : topOp q.lhs = some g := by
        have := hr q hq
        generalize hl : q.lhs = l at this h1
        cases l with
        | var => simp [topOp] at this
        | const => simp [Term.subst] at h1
        | app => simp only [Term.subst, Term.app.injEq] at h1; simp [topOp, h1.1]
      obtain ⟨p₁, p₂, h4, h5, h6⟩ := he q hq h3
      rw [h4] at h1 hB
      simp only [Term.subst, Term.substs, Term.app.injEq, List.cons.injEq, and_true, true_and] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact pno h6 hσ (fun x hx => (hB x).mpr (by simp [Term.vars, Term.varsL, hx])) h2
      · exact pno h5 hσ (fun x hx => (hB x).mpr (by simp [Term.vars, Term.varsL, hx])) h2
    induction h' with
    | top h' =>
      intro hp
      cases h' with
      | ordinary hq _ hmt _ => exact eqno hq hmt.1.1 hmt.1.2 ((h.axEq ha hb hmt.2).2 hp)
      | @owise _ f as as' _ _ hq _ _ hln hrd _ hmt _ =>
        obtain ⟨x, y, h1, h2⟩ := hp
        simp only [Term.app.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
        match as', hln with
        | [x', y'], _ =>
          have g1 := hrd 0 x x' rfl rfl
          have g2 := hrd 1 y y' rfl rfl
          have red : ∀ {x x' c}, E.red x = some x' → AxEq M x c → Canonical M E c → AxEq M x' c := fun h1 h2 h3 => by
            obtain ⟨v, h4, h5⟩ := hE.red_complete (.ax h2) h3
            rw [h1] at h4; cases h4; exact h5.symm
          refine eqno hq hmt.1.1 hmt.1.2 ((h.axEq ha hb hmt.2).2 ⟨x', y', rfl, h2.imp (fun ⟨h3, h4⟩ => ⟨red g1 h3 ca, red g2 h4 cb⟩) fun ⟨h3, h4⟩ => ⟨red g1 h3 cb, red g2 h4 ca⟩⟩)
    | builtin h' =>
      rintro ⟨x, y, rfl, _⟩
      obtain ⟨f, cs, d, h1, hd, hn, hs, -⟩ := hE.builtin_special h'
      cases h1; exact h.special d hd hn hs
    | @cong c d f xs ys h' ih =>
      rintro ⟨x, y, h1, h2⟩
      simp only [Term.app.injEq] at h1
      have hm : c ∈ [x, y] := by rw [← h1.2]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      exacts [ca _ (.ax h3.symm h'), cb _ (.ax h3.symm h'), cb _ (.ax h4.symm h'), ca _ (.ax h4.symm h')]
    | ax h1 _ ih => exact fun hp => ih ((h.axEq ha hb h1).1 hp)
  exact ⟨fun u hu => key hu ⟨a, b, rfl, .inl ⟨.refl, .refl⟩⟩, fun u hu => key hu ⟨b, a, rfl, .inr ⟨.refl, .refl⟩⟩⟩

end

end Maude

namespace RuleTr

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Maude.Mbs]

open Formal Maude DefIL DefMaude Encode RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-- A comparison. -/
inductive CmT (R : Rep) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) : Exp → Term → Prop
  | lt (h₁ : NuT R O C k e₁ P₁) (h₂ : NuT R O C k e₂ P₂) : CmT R O C (.cmp (.num .lt) e₁ e₂) (.app "_<_" [P₁, P₂])
  | le (h₁ : NuT R O C k e₁ P₁) (h₂ : NuT R O C k e₂ P₂) : CmT R O C (.cmp (.num .le) e₁ e₂) (.app "_<=_" [P₁, P₂])
  | gt (h₁ : NuT R O C k e₁ P₁) (h₂ : NuT R O C k e₂ P₂) : CmT R O C (.cmp (.num .gt) e₁ e₂) (.app "_>_" [P₁, P₂])
  | ge (h₁ : NuT R O C k e₁ P₁) (h₂ : NuT R O C k e₂ P₂) : CmT R O C (.cmp (.num .ge) e₁ e₂) (.app "_>=_" [P₁, P₂])
  | eq (h₁ : ArT R O τ e₁ P₁) (h₂ : ArT R O τ e₂ P₂) : CmT R O C (.cmp (.poly .eq) e₁ e₂) (.app "_==_" [P₁, P₂])
  | ne (h₁ : ArT R O τ e₁ P₁) (h₂ : ArT R O τ e₂ P₂) : CmT R O C (.cmp (.poly .ne) e₁ e₂) (.app "_=/=_" [P₁, P₂])

inductive CoT (R : Rep) (O : List VE) (C : Id → Name → List Typ → Typ → Prop) : Exp → Term → Prop
  | cm (h : CmT R O C c P) : CoT R O C c P
  | and (h₁ : CmT R O C c₁ P₁) (h₂ : CmT R O C c₂ P₂) (ho : Q = [P₁, P₂] ∨ Q = [P₂, P₁]) : CoT R O C (.bin (.bool .and) c₁ c₂) (.app "_and_" Q)

section
variable {M : Module} {E : Engine} {R : Rep} {F : Name → Prop} {fr : Id → Prop} {bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp} {K : List Name} {T : SrtT} {A : List Id}
  {O : List VE} {σ : Maude.Subst} {C : Id → Name → List Typ → Typ → Prop}

theorem nst_true (hN : Na M E R F) {u : Term} (h : NSt M E R u) : ¬ AxEq M u trueT := fun hx => h.ns "Bool" (hN.nk (by simp)) (.ax hx .const)

/-- Two terms are equal in Maude exactly when the values are. -/
theorem cm_same (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ) (h₁ : ArT R O τ e₁ P₁) (h₂ : ArT R O τ e₂ P₂) :
    ∃ (b : Bool) (v v' : Exp), EV fr bi S L η e₁ v ∧ EV fr bi S L η e₂ v' ∧ (b = true ↔ v = v') ∧ EqStar M E (.app "_==_" [P₁.subst σ, P₂.subst σ]) (boolC b) ∧
      EqStar M E (.app "_=/=_" [P₁.subst σ, P₂.subst σ]) (boolC (!b)) := by
  classical
  obtain ⟨v, t, a1, a2, a3⟩ := ar_eval (fr := fr) (bi := bi) (S := S) hU.hN.hk hM hη hO h₁
  obtain ⟨v', t', b1, b2, b3⟩ := ar_eval (fr := fr) (bi := bi) (S := S) hU.hN.hk hM hη hO h₂
  obtain ⟨u, r1, r2⟩ := hU.hN.hE.red_complete a2 (hU.hcan a1)
  obtain ⟨u', r1', r2'⟩ := hU.hN.hE.red_complete b2 (hU.hcan b1)
  have hx : AxEq M u u' ↔ strip v = strip v' := by
    constructor
    · intro h
      exact sameVal_strip (enc_inj hM.bd.hR hU.hMo a1 b1 (axEq_obs hU.hMo.obsOk (r2.trans (h.trans r2'.symm))))
    · intro h
      obtain rfl := enc_det hM.bd.hR a1 (strip_sameVal (enc_val a1) (enc_val b1) h) b1
      exact r2.symm.trans r2'
  by_cases h : strip v = strip v'
  · exact ⟨true, _, _, a3, b3, by simp [h], star_bi (hU.hN.hk.eq_true r1 r1' (hx.mpr h)), star_bi (hU.hN.hk.ne_false r1 r1' (hx.mpr h))⟩
  · exact ⟨false, _, _, a3, b3, by simp [h], star_bi (hU.hN.hk.eq_false r1 r1' fun g => h (hx.mp g)), star_bi (hU.hN.hk.ne_true r1 r1' fun g => h (hx.mp g))⟩

theorem cm_eval (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (h : CmT R O C c P) :
    (∃ b, EqStar M E (P.subst σ) (boolC b) ∧ EV fr bi S L η c (.bool b)) ∨ ((∃ h ∈ hz c, NoV fr bi S L η h) ∧ ∃ u, EqStar M E (P.subst σ) u ∧ NSt M E R u) := by
  have key : ∀ {k e₁ e₂ P₁ P₂} {op : NumCmpop} {f : Name} {G : ℤ → ℤ → Bool}, NuT R O C k e₁ P₁ → NuT R O C k e₂ P₂ → f ∈ arOps →
      (∀ a b, E.builtin (.app f [intLit a, intLit b]) (boolC (G a b))) → (∀ k a b, (k = .nat → 0 ≤ a) → (k = .nat → 0 ≤ b) → ∃ n m, numE k a = .num n ∧ numE k b = .num m ∧ numcmp op n m = some (G a b)) →
      (∃ b, EqStar M E (Term.subst σ (.app f [P₁, P₂])) (boolC b) ∧ EV fr bi S L η (.cmp (.num op) e₁ e₂) (.bool b)) ∨ ((∃ h ∈ hz (.cmp (.num op) e₁ e₂), NoV fr bi S L η h) ∧ ∃ u, EqStar M E (Term.subst σ (.app f [P₁, P₂])) u ∧ NSt M E R u) := by
    intro k e₁ e₂ P₁ P₂ op f G g1 g2 hf hb hG
    simp only [Term.subst, Term.substs]
    rcases nu_eval' hU hM hη hO hC g1 with ⟨z, h1, h2, h3⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩ <;> rcases nu_eval' hU hM hη hO hC g2 with ⟨z', h1', h2', h3'⟩ | ⟨⟨x', hx', h1'⟩, u', h2', h3'⟩
    · obtain ⟨n, m, e1, e2, e3⟩ := hG k z z' h1 h1'
      rw [e1] at h3; rw [e2] at h3'
      exact .inl ⟨_, (star2 h2 h2').trans' (star_bi (hb z z')), .cmpNum h3 h3' e3⟩
    · exact .inr ⟨⟨x', List.mem_append_right _ hx', h1'⟩, _, star2 h2 h2', hU.stuck hf (hU.arI z) h3'.ar (.inr h3')⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 h2', hU.stuck hf h3.ar (hU.arI z') (.inl h3)⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, _, star2 h2 h2', hU.stuck hf h3.ar h3'.ar (.inl h3)⟩
  cases h with
  | lt h₁ h₂ =>
    refine key (G := fun a b => decide (a < b)) h₁ h₂ (by simp [arOps]) (fun a b => by simpa [boolC] using hU.hN.hk.int_lt a b) fun k a b h1 h2 => ?_
    cases k with
    | nat => exact ⟨_, _, rfl, rfl, by have := h1 rfl; have := h2 rfl; simp only [numcmp, Option.some.injEq, decide_eq_decide]; omega⟩
    | _ => exact ⟨_, _, rfl, rfl, rfl⟩
  | le h₁ h₂ =>
    refine key (G := fun a b => decide (a ≤ b)) h₁ h₂ (by simp [arOps]) (fun a b => by simpa [boolC] using hU.hN.hk.int_le a b) fun k a b h1 h2 => ?_
    cases k with
    | nat => exact ⟨_, _, rfl, rfl, by have := h1 rfl; have := h2 rfl; simp only [numcmp, Option.some.injEq, decide_eq_decide]; omega⟩
    | _ => exact ⟨_, _, rfl, rfl, rfl⟩
  | gt h₁ h₂ =>
    refine key (G := fun a b => decide (a > b)) h₁ h₂ (by simp [arOps]) (fun a b => by simpa [boolC] using hU.hN.hk.int_gt a b) fun k a b h1 h2 => ?_
    cases k with
    | nat => exact ⟨_, _, rfl, rfl, by have := h1 rfl; have := h2 rfl; simp only [numcmp, Option.some.injEq, decide_eq_decide]; omega⟩
    | _ => exact ⟨_, _, rfl, rfl, rfl⟩
  | ge h₁ h₂ =>
    refine key (G := fun a b => decide (a ≥ b)) h₁ h₂ (by simp [arOps]) (fun a b => by simpa [boolC] using hU.hN.hk.int_ge a b) fun k a b h1 h2 => ?_
    cases k with
    | nat => exact ⟨_, _, rfl, rfl, by have := h1 rfl; have := h2 rfl; simp only [numcmp, Option.some.injEq, decide_eq_decide]; omega⟩
    | _ => exact ⟨_, _, rfl, rfl, rfl⟩
  | eq h₁ h₂ =>
    obtain ⟨b, v, v', h1, h2, h3, h4, -⟩ := cm_same hU hM hη hO h₁ h₂
    exact .inl ⟨b, by simpa only [Term.subst, Term.substs] using h4, .eq h1 h2 h3⟩
  | ne h₁ h₂ =>
    obtain ⟨b, v, v', h1, h2, h3, -, h4⟩ := cm_same (fr := fr) (bi := bi) (S := S) hU hM hη hO h₁ h₂
    exact .inl ⟨!b, by simpa only [Term.subst, Term.substs] using h4, .ne h1 h2 (by rw [ne_eq, ← h3]; cases b <;> simp)⟩

theorem ng_of (hU : NuM M E R F) {g : Name} {u : Term} (hg : g ∈ gone) (h0 : cnt (ind g) u = 0) : NG M g u := fun as hx => by
  have := (axEq_pos (hU.rest.2.2.1 _ hg).1 hx).mp (pos_app_self _ _); omega

theorem ng_bool (hU : NuM M E R F) (b : Bool) : NG M "_and_" (boolC b) :=
  ng_of hU (by simp [gone]) (by cases b <;> simp [boolC, trueT, falseT, cnt, ind])

/-- `a and u` with a stuck `u` is stuck. -/
theorem and_st (hP : pairB M "_and_" = true) (hU : NuM M E R F) {a u : Term} (ca : Canonical M E a) (ga : NG M "_and_" a) (hu : NSt M E R u) {A B t₁ t₂ : Term} {Q : List Term}
    (ht : (t₁ = a ∧ t₂ = u) ∨ (t₁ = u ∧ t₂ = a)) (s1 : EqStar M E A t₁) (s2 : EqStar M E B t₂) (ho : Q = [A, B] ∨ Q = [B, A]) :
    ∃ v, EqStar M E (.app "_and_" Q) v ∧ Canonical M E v ∧ ¬ AxEq M v trueT := by
  obtain ⟨hp1, hp2⟩ := pairB_sound hP
  have gu := ng_of hU (g := "_and_") (by simp [gone]) (hu.nd _ (by simp [gone]))
  obtain ⟨k1, k2⟩ := hp1.canonical hU.hN.hE hU.hN.hf.eqRooted hp2 ga gu ca hu.can hu.ns (ng_of hU (by simp [gone]) (hu.nd _ (by simp [gone])))
  have k3 : ∀ t, Pr M "_and_" a u t → ¬ AxEq M t trueT := fun t hp hx => by
    obtain ⟨_, _, h, _⟩ := (hp1.axEq ga gu hx).1 hp; cases h
  have q1 : Pr M "_and_" a u (.app "_and_" [a, u]) := ⟨_, _, rfl, .inl ⟨.refl, .refl⟩⟩
  have q2 : Pr M "_and_" a u (.app "_and_" [u, a]) := ⟨_, _, rfl, .inr ⟨.refl, .refl⟩⟩
  rcases ho with rfl | rfl <;> rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨_, star2 s1 s2, k1, k3 _ q1⟩, ⟨_, star2 s1 s2, k2, k3 _ q2⟩, ⟨_, star2 s2 s1, k2, k3 _ q2⟩, ⟨_, star2 s2 s1, k1, k3 _ q1⟩]

/-- **Conditions.** -/
theorem co_eval (hP : pairB M "_and_" = true) (hU : NuM M E R F) (hM : WrM M E R K T A) (hη : ∀ y ∈ L, IsVal (η y)) (hO : Vars M R L O η σ)
    (hC : ∀ {x g τs τ}, C x g τs τ → CalOk fr bi S M E R x g τs τ) (h : CoT R O C c P) :
    (∃ b, EqStar M E (P.subst σ) (boolC b) ∧ EV fr bi S L η c (.bool b)) ∨
      ((∃ h ∈ hz c, NoV fr bi S L η h) ∧ ∃ u, EqStar M E (P.subst σ) u ∧ Canonical M E u ∧ ¬ AxEq M u trueT) := by
  cases h with
  | cm h => exact (cm_eval hU hM hη hO hC h).imp id fun ⟨a, u, h1, h2⟩ => ⟨a, u, h1, h2.can, nst_true hU.hN h2⟩
  | @and c₁ P₁ c₂ P₂ Q h₁ h₂ ho =>
    have hng := @ng_of _ M E R F hU
    have hbo := fun b => @ng_bool _ M E R F hU b
    have fin := fun {a u : Term} (ca : Canonical M E a) (ga : NG M "_and_" a) (hu : NSt M E R u) {t₁ t₂ : Term} (ht : (t₁ = a ∧ t₂ = u) ∨ (t₁ = u ∧ t₂ = a)) (s1 : EqStar M E (P₁.subst σ) t₁) (s2 : EqStar M E (P₂.subst σ) t₂) =>
      show ∃ v, EqStar M E (Term.subst σ (.app "_and_" Q)) v ∧ Canonical M E v ∧ ¬ AxEq M v trueT by
        rcases ho with rfl | rfl <;> simp only [Term.subst, Term.substs]
        exacts [and_st hP hU ca ga hu ht s1 s2 (.inl rfl), and_st hP hU ca ga hu ht s1 s2 (.inr rfl)]
    have hga : ∀ {u}, NSt M E R u → NG M "_and_" u := fun hu => hng (by simp [gone]) (hu.nd _ (by simp [gone]))
    rcases cm_eval hU hM hη hO hC h₁ with ⟨b, h1, h2⟩ | ⟨⟨x, hx, h1⟩, u, h2, h3⟩ <;> rcases cm_eval hU hM hη hO hC h₂ with ⟨b', h1', h2'⟩ | ⟨⟨x', hx', h1'⟩, u', h2', h3'⟩
    · refine .inl ⟨b && b', ?_, .binBool h2 h2'⟩
      rcases ho with rfl | rfl <;> simp only [Term.subst, Term.substs]
      · exact (star2 h1 h1').trans' (hU.hN.and b b')
      · rw [Bool.and_comm]; exact (star2 h1' h1).trans' (hU.hN.and b' b)
    · exact .inr ⟨⟨x', List.mem_append_right _ hx', h1'⟩, fin (hU.hN.boolCan b) (hbo _) h3' (.inl ⟨rfl, rfl⟩) h1 h2'⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, fin (hU.hN.boolCan b') (hbo _) h3 (.inr ⟨rfl, rfl⟩) h2 h1'⟩
    · exact .inr ⟨⟨x, List.mem_append_left _ hx, h1⟩, fin h3.can (hga h3) h3' (.inl ⟨rfl, rfl⟩) h2 h2'⟩

end

end RuleTr
