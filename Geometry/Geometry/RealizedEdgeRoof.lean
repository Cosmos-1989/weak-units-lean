module
public import Geometry.CompleteRoofClasses
public import Geometry.RightTriangles

@[expose] public section

/-! # An actual triangle with a prescribed edge and two strict legs -/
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
open Joyal.Image (Linked)
open Sites.Presented (completeTheta)
open Ordinary (CommonObject)
open Sites.Presented (topTheta)
open Theta.Indexed (CoversAll)
open Ordinary (UnitArrow)
variable {A B C : source.Obj}
open Cells.DefinitionSeven (Roof dk_of_cover)
variable {Y : SSet.{1}} {j : original (allTheta 4) ⟶ Y}

open SSet.HomotopyCategory (homMk)

def modelEdge (j : original (allTheta 4) ⟶ Y) (f : source.Hom A B) :
    Y.Edge (vertex j A) (vertex j B) :=
  (CategoryTheory.nerve.edgeMk (show actualModel A ⟶ actualModel B from ambient.map f)).map j

def triangle (j : original (allTheta 4) ⟶ Y)
    (e : Y.Edge (vertex j A) (vertex j B)) (r : Roof A B) :=
  SSet.Edge.CompStruct (modelEdge j r.left) e (modelEdge j r.right)

/-- Keep the prescribed edge itself, including all three faces of the witnessing simplex. -/
theorem edge_roof (n : IsLocalization (marked (allTheta 4)) j)
    (e : Y.Edge (vertex j A) (vertex j B)) :
    ∃ r : Roof A B, Nonempty (triangle j e r) := by
  have := n.target
  obtain ⟨r,h⟩ := realize_surjective n A B (homMk e)
  refine ⟨r,Joyal.comp_iff.mpr ?_⟩
  have l := realize_comm n r
  exact (congrArg (fun v => (after j).map (X := ⟨r.src⟩) (Y := ⟨A⟩) r.left ≫ v) h.symm).trans l

end
end WeakUnits.Geometry.Localization.RecursiveSource
