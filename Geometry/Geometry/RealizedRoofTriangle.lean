module
public import Geometry.RealizedEdgeRoof
public import Geometry.DefinitionSevenNaturalModels

@[expose] public section

/-! # Comparison of strict roofs using triangles with fixed faces -/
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
variable {e : Y.Edge (vertex j A) (vertex j B)}

theorem model_iso (n : IsLocalization (marked (allTheta 4)) j) (f : source.Hom A B) :
    IsIso (homMk (modelEdge j f)) ↔ source.weak f :=
  (Joyal.isIso_iff (modelEdge j f)).trans (realizes_dk f n).symm

theorem triangle_iff (n : IsLocalization (marked (allTheta 4)) j)
    (r : Roof A B) : Nonempty (triangle j e r) ↔ realizeRoof n r = homMk e := by
  have := n.target
  have h := (model_iso n r.left).mpr (dk_of_cover r.cover)
  have k : homMk (modelEdge j r.left) ≫ realizeRoof n r = homMk (modelEdge j r.right) :=
    realize_comm n r
  refine Joyal.comp_iff.trans ?_
  exact ⟨fun p => (cancel_epi (homMk (modelEdge j r.left))).mp (k.trans p.symm),
    fun p => p ▸ k⟩

theorem triangle_dk (n : IsLocalization (marked (allTheta 4)) j)
    (r : Roof A B) (t : triangle j e r) :
    source.weak r.right ↔ Joyal.IsoEdge (X := Y) e.edge := by
  have h := (model_iso n r.left).mpr (dk_of_cover r.cover)
  have k : homMk (modelEdge j r.left) ≫ homMk e = homMk (modelEdge j r.right) :=
    SSet.HomotopyCategory.homMk_comp_homMk t
  rw [← model_iso n r.right,← k,isIso_comp_left_iff]
  exact Joyal.isIso_iff _

theorem same_triangle (n : IsLocalization (marked (allTheta 4)) j)
    (r s : Roof A B) (t : triangle j e r) :
    Nonempty (triangle j e s) ↔ r.PathTest s (Roof.label B) := by
  rw [triangle_iff n,← realize_equal n, (triangle_iff n r).mp ⟨t⟩]
  exact eq_comm

end
end WeakUnits.Geometry.Localization.RecursiveSource
