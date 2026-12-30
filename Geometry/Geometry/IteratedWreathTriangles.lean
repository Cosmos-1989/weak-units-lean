module
public import Geometry.IteratedWreathFunctors

@[expose] public section

/-! # Both triangles commute through both target categories, uniformly in the realization -/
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
variable (T : Level 4) (R : UniversalRealization)

abbrev completeGridOf := (viaGrid R).follow (gridInclusion 4)

theorem grid_full : FullPresentation (completeGridOf R) (gridCondition 4) :=
  ((((grid_test 4).precompose (F := Multi.fromTheta 4)
    (Multi.theta_comparison 4).categorical.1).precompose
      (F := present 4) (presentation 4).equivalence.toInverses.categorical).precompose
        (F := R.functor) (Cylinders.compare R).categorical.1).presentation

theorem backward_triangle :
    Zigzag T.realize ((reverse T).follow (viaGrid R)) :=
  ((Multi.from_to 4).2.pre T.realize).join
    (((with_reflection T).rev.post (Multi.fromTheta 4)).join
      (((R.compared.2.pre (toWreath T)).post (present 4)).post (Multi.fromTheta 4)))

theorem across_theta (S : UniversalRealization) :
    Zigzag (ambientOf R.functor) ((forward T S).follow (onTheta T)) :=
  (Tuples.forward_change R S).join
    (((flatten_results T).diagrams.2.pre (tuples S.functor)).post (Tuples.completedSets 4))

theorem back_theta :
    Zigzag (onTheta T) ((reverse T).follow (ambientOf R.functor)) :=
  (Tuples.backward_change R).pre (flatten T)

end
end WeakUnits.Geometry.Localization.Wreath.Successive
