import Spec2MaudeLean.RuleNa

/-!
# Field access in Maude

`dotE`: `{ F₁ ; field(A, V) ; F₂ } . A` is `V`, by the equation `eDot` of the module (`dotB`).
-/

namespace Maude

set_option linter.unusedSectionVars false
variable [Maude.Mbs]
set_option autoImplicit true
set_option relaxedAutoImplicit true
open DefMaude Check Encode RuleTr

/-- `h` is an associative operator on `R` with the identity `e`. -/
structure AsId (M : Module) (R h : Name) (e : Term) : Prop where
  sort : isKind R = false ∧ R ≠ "Universal"
  unit : HasSort M e R
  decl : ∃ d ∈ M.ops, d.name = h ∧ Attr.assoc ∈ d.attrs ∧ Attr.id e ∈ d.attrs ∧ d.domain = [R, R] ∧ d.range = R

section
variable {M : Module} {R h : Name} {e : Term}

theorem AsId.axioms (hg : AsId M R h e) : ∃ d ∈ M.ops, d.name = h ∧ Attr.assoc ∈ d.attrs ∧
    Attr.id e ∈ d.attrs ∧ ∀ x, HasSort M x R → InKind M x (d.domain.headD "") := by
  obtain ⟨d, hd, hn, ha, hi, hdom, -⟩ := hg.decl
  refine ⟨d, hd, hn, ha, hi, fun x hx => ?_⟩
  rw [hdom]
  exact .mk hx (by rw [List.headD_cons, baseSort_of hg.sort.1]; exact .refl)

theorem AsId.flat (hg : AsId M R h e) {ts : List Term} (hl : 2 ≤ ts.length) (hs : ∀ t ∈ ts, HasSort M t R) : HasSort M (.app h ts) R := by
  obtain ⟨d, hd, hn, ha, -, hdom, hr⟩ := hg.decl
  exact flatSort hd hn ha hdom hr hg.sort.1 hg.sort.2 (ts.length - 2) _ (by omega) hs

theorem AsId.seqSort (hg : AsId M R h e) : ∀ {ts : List Term}, (∀ x ∈ ts, HasSort M x R) → HasSort M (seqOf h e ts) R
  | [], _ => hg.unit
  | [t], hs => hs t (by simp)
  | _ :: _ :: _, hs => hg.flat (by simp) hs

theorem AsId.cons (hg : AsId M R h e) (ht : HasSort M t R) : ∀ {ts : List Term}, (∀ x ∈ ts, HasSort M x R) →
    AxEq M (.app h [t, seqOf h e ts]) (seqOf h e (t :: ts))
  | [], _ => by
    obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.axioms
    exact .rightId hd hn (.inl hi) (hk _ ht)
  | [u], _ => .refl
  | u :: u' :: us, hs => by
    obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.axioms
    have := AxEq.assoc (M := M) (f := h) (xs := [t]) (ys := u :: u' :: us) (zs := []) hd hn ha
      (fun x hx => hk x (by
        simp only [List.append_nil, List.singleton_append, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ht
        · exact hs x (by simpa using hx))) (by simp) (by simp)
    exact (by simpa using this : AxEq M (.app h [t, .app h (u :: u' :: us)]) (.app h (t :: u :: u' :: us)))

/-- `h(h(xs), t, h(ys))` is `h(xs, t, ys)`. -/
theorem AsId.split (hg : AsId M R h e) (ht : HasSort M t R) {ys : List Term} (hy : ∀ x ∈ ys, HasSort M x R) :
    ∀ {xs : List Term}, (∀ x ∈ xs, HasSort M x R) →
    AxEq M (.app h [seqOf h e xs, t, seqOf h e ys]) (seqOf h e (xs ++ t :: ys)) := by
  obtain ⟨d, hd, hn, ha, hi, hk⟩ := hg.axioms
  have h1 : ∀ x ∈ t :: ys, HasSort M x R := by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [ht, hy x hx]
  have h2 : ∀ a, HasSort M a R → AxEq M (.app h [a, t, seqOf h e ys]) (.app h [a, seqOf h e (t :: ys)]) := by
    intro a hs
    have hall : ∀ x ∈ [a] ++ [t, seqOf h e ys] ++ [], InKind M x (d.domain.headD "") := fun x hx => hk x (by
      simp at hx; rcases hx with rfl | rfl | rfl
      exacts [hs, ht, hg.seqSort hy])
    have := AxEq.assoc (M := M) (f := h) (xs := [a]) (ys := [t, seqOf h e ys]) (zs := []) hd hn ha hall (by simp) (by simp)
    exact .trans (.symm (by simpa using this)) (axEq_two .refl (hg.cons ht hy))
  have h3 : ∀ {xs : List Term}, (∀ x ∈ xs, HasSort M x R) → ∀ {zs : List Term}, (∀ x ∈ zs, HasSort M x R) →
      AxEq M (.app h [seqOf h e xs, seqOf h e zs]) (seqOf h e (xs ++ zs)) := by
    intro xs
    induction xs with
    | nil => intro _ zs hz; exact .leftId hd hn (.inl hi) (hk _ (hg.seqSort hz))
    | cons x xs ih =>
      intro hx zs hz
      have hx0 := hx x (by simp)
      have hxs : ∀ y ∈ xs, HasSort M y R := fun y hy => hx y (by simp [hy])
      refine .trans (axEq_two (hg.cons hx0 hxs).symm .refl) ?_
      have hall : ∀ y ∈ [x, seqOf h e xs, seqOf h e zs], InKind M y (d.domain.headD "") := fun y hy => hk y (by
        simp at hy; rcases hy with rfl | rfl | rfl
        exacts [hx0, hg.seqSort hxs, hg.seqSort hz])
      have a1 := AxEq.assoc (M := M) (f := h) (xs := []) (ys := [x, seqOf h e xs]) (zs := [seqOf h e zs]) hd hn ha (by simpa using hall)
        (by simp) (by simp)
      have a2 := AxEq.assoc (M := M) (f := h) (xs := [x]) (ys := [seqOf h e xs, seqOf h e zs]) (zs := []) hd hn ha (by simpa using hall)
        (by simp) (by simp)
      refine .trans (.trans (by simpa using a1) (.symm (by simpa using a2))) (.trans (axEq_two .refl (ih hxs hz)) ?_)
      exact hg.cons hx0 fun y hy => by rcases List.mem_append.mp hy with hy | hy; exacts [hxs y hy, hz y hy]
  exact fun {_} hx => (h2 _ (hg.seqSort hx)).trans (h3 hx h1)
end

def eDot : Stmt := mkEq
  (.app "_._" [.app "{_}" [.app "_;_" [.var "RECORD-PREFIX" "RecordFields", .app "field" [.var "FIELD" "Qid", .var "VALUE" "SpectecTerminals"],
    .var "RECORD-SUFFIX" "RecordFields"]], .var "FIELD" "Qid"]) (.var "VALUE" "SpectecTerminals")

/-- The tests for `dotE`; `e` is the empty record. -/
def dotB (M : Module) (e : Term) : Bool :=
  hasEq M eDot && recB M e && !isKind "Qid" && !isKind STs &&
    M.ops.any fun d => d.name == "_;_" && d.attrs.any Attr.isAssoc && d.attrs.any (isIdOf e) && d.domain == ["RecordFields", "RecordFields"] && d.range == "RecordFields"

theorem fieldsT_eq (R : Rep) (ts : List Term) : fieldsT R ts = seqOf "_;_" R.emptyT ts := by
  match ts with | [] | [_] | _ :: _ :: _ => rfl

variable {M : Module} {E : Engine} {R : Rep}

theorem dotB_as (h : dotB M e = true) : AsId M "RecordFields" "_;_" e := by
  simp only [dotB, recB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨-, ⟨⟨⟨h1, -⟩, -⟩, h3⟩, -⟩, -⟩, -⟩, d, hd, ⟨⟨⟨hn, a, ha, ha'⟩, b, hb, hb'⟩, hdom⟩, hr⟩ := h
  refine ⟨⟨h3, by decide⟩, ?_, d, hd, hn, ?_, ?_, hdom, hr⟩
  · split at h1
    · simp at h1; subst h1; exact .const
    · cases h1
  · cases a <;> simp_all [Attr.isAssoc]
  · cases b <;> simp_all [isIdOf, tEq_iff]

/-- `{...} . A` is the field `A`. -/
theorem dotE (h : dotB M R.emptyT = true) {as : List Formal.Atom} {ts : List Term} (hs : ∀ t ∈ ts, HasSort M t STs) {i : ℕ} (h₁ : i < as.length)
    (h₂ : i < ts.length) : EqStar M E (.app "_._" [.app "{_}" [fieldsT R (List.zipWith fieldT as ts)], qid as[i]]) ts[i] := by
  have hg := dotB_as h
  simp only [dotB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨he, hrec⟩, hq⟩, hst⟩, -⟩ := h
  simp only [recB, Bool.and_eq_true] at hrec
  have hf : ∀ a t, HasSort M t STs → HasSort M (fieldT a t) "RecordFields" := fun a t ht => by
    refine appB_sound hrec.1.1.2 rfl fun j h₁ h₂ => ?_
    match j with
    | 0 => exact .const
    | 1 => exact ht
    | j + 2 => simp at h₁
  have hz : ∀ (as : List Formal.Atom) (ts : List Term), (∀ t ∈ ts, HasSort M t STs) → ∀ x ∈ List.zipWith fieldT as ts, HasSort M x "RecordFields" := by
    intro as ts hs x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_zipWith]
    exact hf _ _ (hs _ (List.getElem_mem _))
  have hsp : List.zipWith fieldT as ts = List.zipWith fieldT (as.take i) (ts.take i) ++ fieldT as[i] ts[i] ::
      List.zipWith fieldT (as.drop (i + 1)) (ts.drop (i + 1)) := by
    rw [← List.take_append_drop i (List.zipWith fieldT as ts), List.take_zipWith, List.drop_zipWith]
    congr 1
    rw [List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂]; rfl
  have s1 := hz (as.take i) (ts.take i) fun t ht => hs t (List.mem_of_mem_take ht)
  have s2 := hz (as.drop (i + 1)) (ts.drop (i + 1)) fun t ht => hs t (List.mem_of_mem_drop ht)
  have ht := hs ts[i] (List.getElem_mem _)
  rw [fieldsT_eq, hsp]
  refine eqTop1 (hasEq_mem he) [(("RECORD-PREFIX", "RecordFields"), seqOf "_;_" R.emptyT (List.zipWith fieldT (as.take i) (ts.take i))),
    (("FIELD", "Qid"), qid as[i]), (("VALUE", "SpectecTerminals"), ts[i]),
    (("RECORD-SUFFIX", "RecordFields"), seqOf "_;_" R.emptyT (List.zipWith fieldT (as.drop (i + 1)) (ts.drop (i + 1))))]
    (substOk_cons (hg.seqSort s1) hg.sort.1 hg.sort.2 (substOk_cons .const hq (by decide) (substOk_cons ht hst (by decide)
      (substOk_cons (hg.seqSort s2) hg.sort.1 hg.sort.2 substOk_nil)))) ?_ ?_ ?_
  · intro x; simp [Term.vars, Term.varsL]; tauto
  · simp only [Term.subst, Term.substs, Subst.lookup]
    simp only [String.reduceEq, and_self, and_false, false_and, if_true, if_false, Option.getD_some]
    exact .cong (xs := []) (.cong (xs := []) (ys := []) (hg.split (hf _ _ ht) s2 s1))
  · simp [Term.subst, Subst.lookup]; exact .ax .refl

end Maude
