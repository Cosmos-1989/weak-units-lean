module
public import Geometry.RealizedComponents
public import WeakUnits.TopCriterion

@[expose] public section

/-! # Homotopy equivalences of zero-types from the actual map on path components -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace ComponentsOfSpace
open Pasting (Truncated HEquiv)
variable {X Y : Pasting.Simp} (f : Pasting.Map X Y)

abbrev induced := Based.components (realize f).hom

theorem onto_iff : Function.Surjective (induced f) ↔ Function.Surjective f.components := by
  constructor
  · intro h t
    obtain ⟨s,e⟩ := h ((homeomorphism Y).symm t)
    refine ⟨homeomorphism X s,?_⟩
    exact (natural f s).symm.trans ((congrArg (homeomorphism Y) e).trans
      ((homeomorphism Y).apply_symm_apply t))
  intro h y
  obtain ⟨x,e⟩ := h (homeomorphism Y y)
  refine ⟨(homeomorphism X).symm x,(homeomorphism Y).injective ?_⟩
  erw [induced,natural,(homeomorphism X).apply_symm_apply]
  exact e

theorem one_iff : Function.Injective (induced f) ↔ Function.Injective f.components := by
  constructor
  · intro h x y e
    apply (homeomorphism X).symm.injective
    apply h
    apply (homeomorphism Y).injective
    erw [induced,natural,natural,(homeomorphism X).apply_symm_apply,
      (homeomorphism X).apply_symm_apply]
    exact e
  intro h x y e
  apply (homeomorphism X).injective
  apply h
  rw [← natural,← natural]
  exact congrArg (homeomorphism Y) e

theorem onto_vertices : Function.Surjective (induced f) ↔
    ∀ y : Y.obj 0, ∃ x : X.obj 0, Y.cls (f.app x) = Y.cls y := by
  rw [onto_iff]
  constructor
  · intro h y
    obtain ⟨s,e⟩ := h (Y.cls y)
    obtain ⟨x,rfl⟩ := Quotient.exists_rep s
    exact ⟨x,e⟩
  intro h t
  obtain ⟨y,rfl⟩ := Quotient.exists_rep t
  obtain ⟨x,e⟩ := h y
  exact ⟨X.cls x,e⟩

theorem zero_test (k : Truncated X) (l : Truncated Y) :
    HEquiv f ↔ Function.Bijective (induced f) := by
  have q : f.thenMap Y.quotient = X.quotient.thenMap (Pasting.onDiscrete f.components) :=
    Pasting.Map.ext fun s => f.quotient_natural s
  have u : HEquiv X.quotient := .of_trivial k
  have v : HEquiv Y.quotient := .of_trivial l
  rw [Function.Bijective,one_iff,onto_iff,← Pasting.discrete_iff]
  constructor
  · intro h
    apply HEquiv.cancel_left u
    rw [← q]
    exact h.comp v
  intro h
  apply HEquiv.cancel_right v
  rw [q]
  exact u.comp h

end ComponentsOfSpace

end
end WeakUnits.Geometry
