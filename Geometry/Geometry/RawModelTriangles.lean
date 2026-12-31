module
public import Geometry.UnrestrictedGridImage
public import Geometry.PresheafRealizationImage

@[expose] public section

/-! # Both recursive realizations into presheaves and the four natural comparison triangles -/
namespace WeakUnits.Geometry.Localization.GridCriterion
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta.Positive.Rect (product)
open Ordinary (Relative RelFun)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global WeakUnits.Geometry.Sites.Presented
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Sites.Presented (fibrantDiagrams)
open Sites.RezkTests (Grid grid_iff)
open Multi.Iteration.Iterated (Level stages)
open Multi.Global (allDiagrams includeAll indexed truncatedGrid)
noncomputable section
variable {n : ℕ}
open scoped WeakUnits.Geometry.Localization.RecursiveSource
open RecursiveSource (send concrete toSets ofSets ambient)
open Cells.DefinitionSeven (source toCellular)
open Wreath (standard)
open Wreath.Successive (forward_triangle backward_triangle across_theta back_theta same_image both_targets)
open RecursiveSource.Unrestricted (Raw)
open Sites.Presented (topTheta completeTheta)
open Joyal.Marked (IsLocalization)
open SimplicialHo (Pair Related)
variable (T : Level 4)
abbrev onTheta (L : Level n) :=
  (L.realize.follow (Multi.toTheta n)).follow (topTheta n).includeAll

theorem recursive_image (L : Level (n+1)) :
    FullPresentation (onTheta L) (RecursiveSource.Unrestricted.property n) :=
  (((RecursiveSource.Unrestricted.include_test n).precompose (F := Multi.toTheta (n+1))
    (Multi.theta_comparison (n+1)).categorical.2).precompose
      (F := L.realize) L.comparison.categorical.1).presentation

theorem to_theta :
    Ordinary.Zigzag RecursiveSource.Unrestricted.realize ((toSets T).follow (onTheta T)) :=
  (((across_theta T standard standard).pre toCellular).join
    ((same_image T).pre (toSets T))).post (completeTheta 4).includeAll

theorem from_theta :
    Ordinary.Zigzag (onTheta T)
      ((ofSets T).follow RecursiveSource.Unrestricted.realize) :=
  ((same_image T).rev.join (back_theta T standard)).post (completeTheta 4).includeAll

theorem to_grid :
    Ordinary.Zigzag fromStrict ((toSets T).follow (fromSets T)) :=
  ((forward_triangle T standard standard).pre toCellular).post (includeAll (truncatedGrid 4))

theorem from_grid :
    Ordinary.Zigzag (fromSets T) ((ofSets T).follow fromStrict) :=
  (backward_triangle T standard).post (includeAll (truncatedGrid 4))

end
end WeakUnits.Geometry.Localization.GridCriterion
