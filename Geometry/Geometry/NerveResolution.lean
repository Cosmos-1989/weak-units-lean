module
public import Geometry.DirectedComparison
public import Geometry.AbsoluteStrictComparison
public import Geometry.NerveTransformation

@[expose] public section

/-! # Weak resolution maps on marked nerves -/
namespace WeakUnits.Geometry.Localization.Derived
open CategoryTheory Opposite Categories MonoidalCategory
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Joyal.Flow
open Joyal.Prism (endAt atPoint Good)
open SimplicialHo (named diagrams Related)
open CategoryTheory (nerveMap)
variable {C D : Relative.{1,0}}
variable {S : Base C ⥤ Base C} (η : 𝟭 (Base C) ⟶ S)

/-- The cylinder remembers the direction of the weak replacement. -/
def resolve (η : 𝟭 (Base C) ⟶ S) : Resolution (original C) where
  op := nerveMap S
  unit := cylinderMap η
  start := cylinder_start η
  finish := cylinder_end η

theorem marked_unit (w : ∀ x, weak C (η.app x)) :
    (resolve η).MarkedUnit (marked C) := by
  intro x
  obtain ⟨x,rfl⟩ := (CategoryTheory.nerveEquiv (C := Base C)).symm.surjective x
  change marked C (atPoint (cylinderMap η) (CategoryTheory.nerveEquiv.symm x))
  rw [cylinder_arrow]
  exact w x

variable [(weak D).IsMultiplicative]

def raw (F : Base C ⥤ Base D) : original C ⟶ quasi D :=
  nerveMap F ≫ quasiUnit D

theorem resolved_good (F : Base C ⥤ Base D)
    (h : ∀ x, weak D (F.map (η.app (S.obj x)))) :
    Good (Δ[1] ◁ (resolve η).op ≫ (resolve η).unit ≫ raw F) := by
  intro x
  obtain ⟨x,rfl⟩ := (CategoryTheory.nerveEquiv (C := Base C)).symm.surjective x
  have e : atPoint (Δ[1] ◁ (resolve η).op ≫
      (resolve η).unit ≫ raw F) (CategoryTheory.nerveEquiv.symm x) =
      (raw F).app _ (atPoint (cylinderMap η) (CategoryTheory.nerveEquiv.symm (S.obj x))) := by
    have u : (resolve η).op.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x) =
        CategoryTheory.nerveEquiv.symm (S.obj x) := by
      apply CategoryTheory.nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← u]
    exact congrArg (((resolve η).unit ≫ raw F).app _)
      (Prod.ext rfl (SSet.σ_naturality_apply (resolve η).op 0 (CategoryTheory.nerveEquiv.symm x)))
  rw [e,cylinder_arrow]
  exact (isLocalization D).arrows
    ((nerveMap F).app _ (ComposableArrows.mk₁ (η.app (S.obj x)))) (h x)

end
end WeakUnits.Geometry.Localization.Derived
