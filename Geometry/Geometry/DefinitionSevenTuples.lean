module
public import Geometry.DefinitionSevenNaturalModels

@[expose] public section

/-! # Recursive Tamsamani representatives over the same strict source -/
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
open scoped WeakUnits.Geometry.Multi WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Multi.Iteration.Iterated (Level stages)
open Wreath.Tuples (Results results)
open Cells.DefinitionSeven (laws ids diagrams)
variable (T : Level 4)
theorem cellular_detects : Tamsamani.DetectsWeak toCellular ∧
    Tamsamani.DetectsWeak fromCellular := by
  constructor
  · intro A B f
    exact f.property.weak.symm
  · intro A B f
    exact (fromCellular.map f).property.weak

def toSets := toCellular.follow (Wreath.Successive.forward T Wreath.standard)
def ofSets := (Wreath.Successive.reverse T).follow fromCellular

theorem tuple_pair : Results (toSets T) (ofSets T) := by
  have d := Wreath.Successive.pair T Wreath.standard
  exact results (Multi.comp_detects cellular_detects.1 d.detects)
    (Multi.comp_detects d.reflects cellular_detects.2)
    (diagrams.comp d.diagrams) laws T.laws ids T.identities

theorem components : toSets T = (send.follow (Multi.fromTheta 4)).follow T.components :=
  congrArg (fun p => toCellular.follow p) (Wreath.Successive.through_components T Wreath.standard)

theorem completion : Zigzag (ofSets T) (T.realize.follow ((Multi.toTheta 4).follow back)) :=
  (Wreath.Successive.through_completion T).post fromCellular

end
end WeakUnits.Geometry.Localization.RecursiveSource
