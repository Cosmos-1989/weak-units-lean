module
public import Geometry.DefinitionSevenLocalization

@[expose] public section

/-! # Theorem 1.2 for the actual recursive source and the full subcategory of weak four-categories -/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Wreath (present extract presentation)
open Joyal.Marked (IsLocalization)
def toTheta : quasi source ⟶ weakTheta 4 :=
  inducedQuasi send ≫ into (inducedQuasi (thetaInclusion 4))

def fromTheta : weakTheta 4 ⟶ quasi source :=
  incl (inducedQuasi (thetaInclusion 4)) ≫ inducedQuasi (truncateTheta 4) ≫ inducedQuasi back

theorem pair : Pair toTheta fromTheta :=
  (thetaImage 4).compose concrete.localizedComparison.equivalence

/-- Equality of simplicial maps on the input nerve, before localization. -/
theorem original_square :
    quasiUnit source ≫ toTheta ≫ incl (inducedQuasi (thetaInclusion 4)) =
      originalMap ambient ≫ quasiUnit (allTheta 4) := by
  rw [toTheta,Category.assoc,Joyal.Image.into_incl,← Category.assoc,
    quasiUnit_natural,Category.assoc,quasiUnit_natural,← Category.assoc]
  rfl

theorem image : ImageTest ambient (thetaCondition 4) :=
  (theta_test 4).precompose (F := send) concrete.categorical.1

theorem theorem_1_2 :
    Pair toTheta fromTheta ∧ FullPresentation ambient (thetaCondition 4) ∧
      FullPresentation ambient (pairCondition 3) ∧
      LocalizedComparison send back ∧ Independent send back :=
  ⟨pair,image.presentation,(pair_eq 3) ▸ image.presentation,
    concrete.localizedComparison,concrete.in_models⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
