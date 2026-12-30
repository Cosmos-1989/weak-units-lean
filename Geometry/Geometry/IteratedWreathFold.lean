module
public import Geometry.IteratedWreathSets

@[expose] public section

/-! # The tuple route and the discrete-nerve route compared before localization -/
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

/-- Complete the flattened simplicial set, then change the index to Theta. -/
def toWreath := (flatten T).follow (fromSets n)

def ofWreath := (toSets n).follow (nest T)

theorem with_R :
    (toWreath T).follow (present n) =
      (T.asGrid.follow (Multi.R n)).follow (Multi.toTheta n) := by
  have e := congrArg (fun a => (T.asGrid.follow a).follow (Sites.unfoldModel n))
    (Multi.R_sites n)
  exact e.symm

theorem with_components :
    ofWreath T = ((present n).follow (Multi.fromTheta n)).follow T.components := by
  have e := congrArg (fun a => ((((present n).follow (Sites.fold n)).follow a).follow
    (Sites.iterated_description n).parse).follow
      ((Tamsamani.Coordinates.discretize n).follow ((Multi.back n).follow T.readGrid)))
    (Multi.sites_iso n).inv_forward
  exact e.symm

/-- The right hand side uses the actual reflection of the discrete
multisimplicial object, including the ambient functor on morphisms. -/
theorem with_reflection :
    Zigzag ((toWreath T).follow (present n)) (T.realize.follow (Multi.toTheta n)) := by
  rw [with_R]
  exact ((Multi.Global.zigzag n).pre T.asGrid).post (Multi.toTheta n)

end
end WeakUnits.Geometry.Localization.Wreath.Successive
