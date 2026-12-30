module
public import Geometry.IteratedWreathCorollary

@[expose] public section

/-! # Flattening recovers the original discrete component functor on the nose -/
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

theorem flatten_nest : (flatten T).follow (nest T) = .identity T.relative := by
  have h : (Multi.asTuples n).follow (Multi.asSets n) = RelFun.identity _ := by
    change ((Multi.toRows n).follow ((Multi.constantDiagram n).follow (Multi.takeZero n))).follow
      (Multi.rows_iso n).inverse = _
    rw [Multi.retract]
    exact (Multi.rows_iso n).forward_inv
  change (T.asGrid.follow ((Multi.asTuples n).follow (Multi.asSets n))).follow T.readGrid = _
  rw [h]
  exact T.decode_encode

theorem nest_flatten :
    (nest T).follow (flatten T) = (Multi.takeZero n).follow (Multi.constantDiagram n) := by
  change ((Multi.asSets n).follow (T.readGrid.follow T.asGrid)).follow (Multi.asTuples n) = _
  rw [T.encode_decode]
  change ((Multi.takeZero n).follow
    ((Multi.rows_iso n).inverse.follow (Multi.toRows n))).follow (Multi.constantDiagram n) = _
  rw [(Multi.rows_iso n).inv_forward]
  rfl

theorem components_flatten :
    ((components n).follow (nest T)).follow (flatten T) = components n := by
  change (components n).follow ((nest T).follow (flatten T)) = _
  rw [nest_flatten]
  rfl

theorem flatten_forward (S : Level 4) (R : UniversalRealization) :
    (forward S R).follow (flatten S) = tuples R.functor :=
  congrArg (fun a => (R.functor.follow (restrictGrid 4)).follow a) (components_flatten S)

end
end WeakUnits.Geometry.Localization.Wreath.Successive
