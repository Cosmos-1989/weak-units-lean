module
public import Geometry.RepresentedVerticesAndEdges

@[expose] public section

/-! # All edges of the full image with choices fixed at the endpoints -/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open SSet.HomotopyCategory (homMk mk)
open Joyal (comp_iff IsoEdge)
open Joyal.Marked (IsLocalization)
open Sites.Presented (allTheta)
open Cells.DefinitionSeven (source Roof)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
variable {Y : SSet.{1}} {x y : Y _⦋0⦌}
variable {j : original (allTheta 4) ⟶ Y} {A B : source.Obj}
    {l : Y.Edge (vertex j A) x} {r : Y.Edge (vertex j B) y} {e : Y.Edge x y}

/-- Pick the representatives and the equivalences to the two endpoints
once, before quantifying over edges. The test for a second roof uses
the same endpoint data and only the pure labelling space. -/
theorem all_edges (n : IsLocalization (marked (allTheta 4)) j)
    (a : RepresentsProperty j (thetaCondition 4) x)
    (b : RepresentsProperty j (thetaCondition 4) y) :
    ∃ A B : source.Obj, ∃ (l : Y.Edge (vertex j A) x) (r : Y.Edge (vertex j B) y),
      IsoEdge (X := Y) l.edge ∧ IsoEdge (X := Y) r.edge ∧
      ∀ e : Y.Edge x y, ∃ s : Roof A B,
        Nonempty (Transported j l r e s) ∧
        (source.weak s.right ↔ IsoEdge (X := Y) e.edge) ∧
        ∀ t : Roof A B, Nonempty (Transported j l r e t) ↔ t.PathTest s (Roof.label B) := by
  obtain ⟨A,l,h⟩ := lifted_vertex n a
  obtain ⟨B,r,k⟩ := lifted_vertex n b
  refine ⟨A,B,l,r,h,k,fun e => ?_⟩
  obtain ⟨s,⟨z⟩⟩ := transport_edge n l r k e
  refine ⟨s,⟨z⟩,transported_dk n h k s z,fun t => ?_⟩
  exact (transported_equal n k s t z).trans
    ((Roof.path_test s t).symm.trans (eq_comm.trans (Roof.path_test t s)))

end
end WeakUnits.Geometry.Localization.RecursiveSource
