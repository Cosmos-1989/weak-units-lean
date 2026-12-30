module
public import Geometry.IteratedWreathFold

@[expose] public section

/-! # Full images for the same recursive object with either target -/
namespace WeakUnits.Geometry.Localization.Wreath.Successive
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids backward UniversalRealization)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Multi.Iteration.Iterated (Level stages)
open Sites.Presented (thetaInclusion allTheta)
open Multi.Global (gridInclusion allComplete)
open SimplicialHo (Related)
open Cells
open Joyal.Marked (IsLocalization)
open Theta.Direct.Grid
open Tamsamani.Recursive.Essential (tupleSets)
open Tuples (Results results)
variable {n : ℕ}
variable (T : Level n)

abbrev onTheta := (flatten T).follow (Tuples.completedSets n)
abbrev onGrid := T.realize.follow (gridInclusion n)
abbrev reflectTheta := (T.realize.follow (Multi.toTheta n)).follow (thetaInclusion n)

theorem direct_image : ImageTest (onTheta T) (thetaCondition n) :=
  (Tuples.sets_image n).precompose (F := flatten T) (flatten_results T).compare.categorical.1

theorem reflected_image : ImageTest (reflectTheta T) (thetaCondition n) :=
  ((theta_test n).precompose (F := Multi.toTheta n)
    (Multi.theta_comparison n).categorical.2).precompose (F := T.realize)
      T.comparison.categorical.1

theorem grid_image : ImageTest (onGrid T) (gridCondition n) :=
  (grid_test n).precompose (F := T.realize) T.comparison.categorical.1

theorem same_image : Zigzag (onTheta T) (reflectTheta T) :=
  (with_reflection T).post (thetaInclusion n)

theorem proposition_15_1 :
    FullPresentation (onGrid T) (gridCondition n) ∧
    FullPresentation (onTheta T) (thetaCondition n) ∧
    FullPresentation (reflectTheta T) (thetaCondition n) ∧
    Zigzag (onTheta T) (reflectTheta T) :=
  ⟨(grid_image T).presentation,(direct_image T).presentation,
    (reflected_image T).presentation,same_image T⟩

end
end WeakUnits.Geometry.Localization.Wreath.Successive
