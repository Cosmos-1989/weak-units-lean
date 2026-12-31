module
public import Geometry.GridRezkTests
public import Geometry.SphericalTargets
public import Geometry.GridProjection
public import Geometry.IteratedTamsamaniTheorem
public import Geometry.RecursiveGridTargets

@[expose] public section

/-! # A test by the walking isomorphism and positive-dimensional spheres on arbitrary grids -/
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
abbrev AxisModel (F : Sites.Full (product n)) : Prop :=
  Grid n (Sites.read F) ∧ Sites.inHoms Small.Spherical (Sites.read F)

theorem models (F : Sites.Full (product n)) :
    (truncatedGrid n).models F ↔ AxisModel F := by
  change Sites.iterated n F ↔ _
  rw [Sites.iterated,AxisModel,grid_iff]
  exact and_congr_right fun h => Sites.direct_characterization h Small.zero_spheres

def property (n : ℕ) (X : Base (allDiagrams n)) : Prop :=
  AxisModel ((fibrantDiagrams (product n)).replacement.obj (indexed X.val))

theorem by_any (X : Base (allDiagrams n)) :
    property n X ↔ ∀ (Y : Sites.Full (product n)) (f : indexed X.val ⟶ Y),
      Sites.pointwise _ f → Sites.Fibrant Y → AxisModel Y := by
  let P := truncatedGrid n
  rw [property,← models,← P.unit_on_basic]
  refine ⟨fun w Y f h k => (models Y).mp ((P.pointwise_unit h k).mp w),fun h => ?_⟩
  let B := fibrantDiagrams (product n)
  have a := (Sites.Presented.basic_iff _).mp (B.unit_tested (indexed X.val))
  exact (P.unit_on_basic _).mpr ((models _).mpr (h _ _ a (B.replaced _)))

end
end WeakUnits.Geometry.Localization.GridCriterion
