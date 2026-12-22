import Spec2MaudeLean.FunCa

/-!
# Field access in a premise or a body

`EV.dot`: the value of `e.a` is the field `a` of the value of `e`, when the names of the fields differ.
-/

namespace RuleTr

set_option linter.unusedSectionVars false
variable [Maude.Mbs]

open Formal DefIL RelEv Goal

set_option autoImplicit true
set_option relaxedAutoImplicit true

section
variable {Fresh : Id → Prop} {Bi : Builtins} {S : Store} {L : List Id} {η : Id → Exp}

theorem strip_str_inv {r : Exp} {fs : List ExpField} (h : strip r = .str dT fs) : ∃ t gs, r = .str t gs ∧ fs = gs.map stripFd := by
  cases r with
  | str t gs => simp only [strip, stripF_eq, Exp.str.injEq, true_and] at h; exact ⟨t, gs, rfl, h.symm⟩
  | opt o => cases o <;> simp [strip] at h
  | _ => simp [strip] at h

theorem field_uniq {fs : List ExpField} (hn : (fs.map (·.a)).Nodup) {n m : ℕ} {f g : ExpField} (h : fs[n]? = some f) (h' : fs[m]? = some g)
    (e : f.a = g.a) : f = g := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp h'
  have := (List.nodup_iff_injective_get.mp hn) (a₁ := ⟨n, by simpa using h1⟩) (a₂ := ⟨m, by simpa using h2⟩) (by simpa using e)
  simp only [Fin.mk.injEq] at this; subst this; rfl

theorem EV.dot {e : Exp} {fs : List ExpField} {n : ℕ} {f : ExpField} {a : Atom} (h : EV Fresh Bi S L η e (.str dT fs))
    (hu : (fs.map (·.a)).Nodup) (hn : fs[n]? = some f) (ha : f.a = a) : EV Fresh Bi S L η (.acc e (.dot .root a)) f.e := by
  refine ⟨fun ρ hρ w hD => ?_, fun e' hi => ?_⟩
  · cases hD with
    | other h => simp [known] at h
    | dot h1 h2 h3 =>
      cases h1 with
      | other h => simp [known] at h
      | root h1 =>
        have := h.1 ρ hρ _ h1; cases this
        rw [field_uniq hu h2 hn (h3.trans ha.symm)]
  · cases hi with
    | dot hi =>
      obtain ⟨r, ⟨h0, h1⟩, h2⟩ := h.2 _ hi
      obtain ⟨t, gs, rfl, rfl⟩ := strip_str_inv h2
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hn
      obtain ⟨g, hn, rfl⟩ := hn
      cases h0 with
      | str _ _ hq hv =>
        refine ⟨g.e, ⟨hv g (List.mem_of_getElem? hn), ?_⟩, rfl⟩
        exact reduce_trans (reduce_lift (fun e => .acc e _) (fun h => .stepExp_ACC_ctx1 h) h1)
          (reduce_one (.stepExp_ACC_DOT .stepExp_ACC_ROOT hq hv hn ha))

end

end RuleTr
