module
public import Geometry.FixedEndpointRoofs

@[expose] public section

/-! # Membership in the full image and detection of equivalences on transported roofs -/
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

theorem transported_dk (n : IsLocalization (marked (allTheta 4)) j)
    (a : IsoEdge (X := Y) l.edge) (b : IsoEdge (X := Y) r.edge)
    (s : Roof A B) (z : Transported j l r e s) :
    source.weak s.right ↔ IsoEdge (X := Y) e.edge := by
  have kY := n.target
  have hl : IsIso (homMk l) := (Joyal.isIso_iff l).mpr a
  have hr : IsIso (homMk r) := (Joyal.isIso_iff r).mpr b
  have : IsIso (homMk (modelEdge j s.left)) := (model_iso n s.left).mpr (Cells.DefinitionSeven.dk_of_cover s.cover)
  have k := Transport.triangles_iff.mp ⟨z⟩
  erw [← model_iso n s.right,← isIso_comp_right_iff _ (homMk r),← k,
    isIso_comp_left_iff]
  exact Joyal.isIso_iff _

theorem lifted_vertex (n : IsLocalization (marked (allTheta 4)) j)
    (h : RepresentsProperty j (thetaCondition 4) x) :
    ∃ A : source.Obj, ∃ l : Y.Edge (vertex j A) x, IsoEdge (X := Y) l.edge := by
  have := n.target
  obtain ⟨A,⟨p⟩⟩ := (vertices n x).mp h
  obtain ⟨l,k⟩ := SimplicialHo.single (K := Y) (x := vertex j A) (y := x) p.hom
  refine ⟨A,l,(Joyal.isIso_iff l).mp ?_⟩
  rw [k]
  infer_instance

end
end WeakUnits.Geometry.Localization.RecursiveSource
