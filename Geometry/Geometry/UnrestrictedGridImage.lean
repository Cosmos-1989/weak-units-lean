module
public import Geometry.GridSphereCriterion
public import Geometry.DefinitionSevenCorollary

@[expose] public section

/-! # The common full image inside the localization of all multisimplicial presheaves -/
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
open RecursiveSource (send concrete)
open Cells.DefinitionSeven (source)

theorem include_test (n : ℕ) :
    ImageTest (includeAll (truncatedGrid n)) (property n) :=
  ⟨(Multi.Global.ambientReflection (truncatedGrid n)).full.toInverses.categorical,
   fun t => (Multi.Global.type_iff (truncatedGrid n) t.val).trans (models _)⟩

abbrev fromSets (T : Level n) := T.realize.follow (includeAll (truncatedGrid n))

abbrev fromStrict : RelFun source (allDiagrams 4) :=
  (send.follow (Multi.fromTheta 4)).follow (includeAll (truncatedGrid 4))

theorem from_sets (T : Level n) :
    ImageTest (fromSets T) (property n) :=
  (include_test n).precompose T.comparison.categorical.1

theorem from_strict : ImageTest fromStrict (property 4) :=
  ((include_test 4).precompose (F := Multi.fromTheta 4)
    (Multi.theta_comparison 4).categorical.1).precompose concrete.categorical.1

theorem proposition_15_1 (n : ℕ) : FullPresentation (fromSets (stages n)) (property n) :=
  (from_sets _).presentation

theorem common_image :
    FullPresentation fromStrict (property 4) ∧
    FullPresentation (fromSets (stages 4)) (property 4) :=
  ⟨from_strict.presentation,proposition_15_1 4⟩

end
end WeakUnits.Geometry.Localization.GridCriterion
