module
public import Geometry.WreathInclusion
public import Geometry.GeometricPairTest

@[expose] public section

/-! # The localization square from recursive four-categories to the full target -/
namespace WeakUnits.Geometry.Localization.Wreath
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Theta.Direct (spaces space_laws space_ids backward)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels theta_description intrinsic chooseIntrinsic)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells

variable (F : RelFun Algebraic.source (spaces 4))

abbrev ambientOf : RelFun Algebraic.source (allTheta 4) :=
  (F.follow (present 4)).follow (thetaInclusion 4)

def inclusionOf : quasi Algebraic.source ⟶ weakTheta 4 :=
  (inducedQuasi F ≫ inducedQuasi (present 4)) ≫
    into (inducedQuasi (thetaInclusion 4))

def outOfTheta : weakTheta 4 ⟶ quasi Algebraic.source :=
  incl (inducedQuasi (thetaInclusion 4)) ≫ inducedQuasi (truncateTheta 4) ≫
    inducedQuasi (extract 4) ≫ inducedQuasi backward

theorem pair_of (h : LocalizedComparison F backward) : Pair (inclusionOf F) outOfTheta :=
  (thetaImage 4).compose (Joyal.Image.pair_comp h.equivalence
    (presentation 4).equivalence)

/-- Equality on the entire ordinary nerve, including all strings of
composable strict functors before inversion. -/
theorem original_square :
    quasiUnit Algebraic.source ≫ inclusionOf F ≫ incl (inducedQuasi (thetaInclusion 4)) =
      originalMap (ambientOf F) ≫ quasiUnit (allTheta 4) := by
  rw [inclusionOf,Category.assoc,Joyal.Image.into_incl,Category.assoc,
    ← Category.assoc,quasiUnit_natural,Category.assoc,← Category.assoc (quasiUnit _),
    quasiUnit_natural,Category.assoc,quasiUnit_natural,
    ← Category.assoc,← Category.assoc]
  rfl

abbrev ambient := ambientOf Theta.Direct.forward
abbrev intoTheta := inclusionOf Theta.Direct.forward

theorem full_pair : Pair intoTheta outOfTheta :=
  pair_of _ theorem_1_2

theorem image_test : ImageTest ambient (thetaCondition 4) :=
  (theta_test 4).precompose (F := intrinsic) Sites.intrinsic_comparison.categorical.1

/-- The same strict realization has this full image in any presentation
of the ambient localization. Membership can be tested on free spheres. -/
theorem theorem_1_2_full :
    Pair intoTheta outOfTheta ∧
    FullPresentation ambient (thetaCondition 4) ∧
    FullPresentation ambient (pairCondition 3) :=
  ⟨full_pair,image_test.presentation,(pair_eq 3) ▸ image_test.presentation⟩

end
end WeakUnits.Geometry.Localization.Wreath
