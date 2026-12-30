module
public import Geometry.WreathCommonTarget
public import Geometry.IteratedTamsamaniCorollary

@[expose] public section

/-! # Flattening a recursive Tamsamani object to the tuple-indexed model -/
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

def flatten : RelFun T.relative (tupleSets.{0} n) :=
  T.asGrid.follow (Multi.asTuples n)

def nest : RelFun (tupleSets.{0} n) T.relative :=
  (Multi.asSets n).follow T.readGrid

theorem flatten_results : Results (flatten T) (nest T) :=
  results (Multi.comp_detects T.detects_grid (Multi.asTuples_detects n))
    (Multi.comp_detects (Multi.asSets_detects n) T.detects_read)
    (T.grid_inverse.comp (Multi.tuples_inverse n)) T.laws (Tamsamani.tuple_laws n)
    T.identities (Tamsamani.tuple_ids n)

theorem nest_results : Results (nest T) (flatten T) :=
  results (flatten_results T).reflects (flatten_results T).detects
    ((Multi.sets_inverse n).comp T.grid_reverse) (Tamsamani.tuple_laws n) T.laws
    (Tamsamani.tuple_ids n) T.identities

end
end WeakUnits.Geometry.Localization.Wreath.Successive
