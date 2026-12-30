module
public import Geometry.RealizedRoofTriangle

@[expose] public section

/-! # A pure path decides whether three prescribed edges bound a composition triangle -/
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

theorem realize_comp (n : IsLocalization (marked (allTheta 4)) j)
    (r : Roof A B) (s : Roof B C) :
    realizeRoof n (r.comp s) = realizeRoof n r ≫ realizeRoof n s := by
  let u : (⟨A⟩ : Words source) ⟶ ⟨B⟩ := r.value
  let v : (⟨B⟩ : Words source) ⟶ ⟨C⟩ := s.value
  exact (congrArg ((toComplete n).map (X := ⟨A⟩) (Y := ⟨C⟩)) (Roof.comp_value r s)).trans
    ((toComplete n).map_comp u v)

theorem comp_iff (n : IsLocalization (marked (allTheta 4)) j)
    {f : Y.Edge (vertex j B) (vertex j C)} {g : Y.Edge (vertex j A) (vertex j C)}
    {r : Roof A B} {s : Roof B C} {t : Roof A C}
    (a : triangle j e r) (b : triangle j f s) (c : triangle j g t) :
    Nonempty (SSet.Edge.CompStruct e f g) ↔ (r.comp s).PathTest t (Roof.label C) := by
  have := n.target
  have u : realizeRoof n r = homMk e := (triangle_iff n r).mp ⟨a⟩
  have v : realizeRoof n s = homMk f := (triangle_iff n s).mp ⟨b⟩
  have w : realizeRoof n t = homMk g := (triangle_iff n t).mp ⟨c⟩
  rw [← realize_equal n,realize_comp,u,v,w]
  exact Joyal.comp_iff

theorem presentation (n : IsLocalization (marked (allTheta 4)) j)
    (e : Y.Edge (vertex j A) (vertex j B)) :
    ∃ r : Roof A B, Nonempty (triangle j e r) ∧
      (source.weak r.right ↔ Joyal.IsoEdge (X := Y) e.edge) ∧
      ∀ s : Roof A B, Nonempty (triangle j e s) ↔ r.PathTest s (Roof.label B) := by
  obtain ⟨r,⟨t⟩⟩ := edge_roof n e
  exact ⟨r,⟨t⟩,triangle_dk n r t,fun s => same_triangle n r s t⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
