module
public import Geometry.TransportedEdgeTriangles

@[expose] public section

/-! # Strict roofs with prescribed changes of both endpoints -/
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

abbrev Transported (j : original (allTheta 4) ⟶ Y)
    (l : Y.Edge (vertex j A) x) (r : Y.Edge (vertex j B) y)
    (e : Y.Edge x y) (s : Roof A B) :=
  Transport.Triangles (modelEdge j s.left) (modelEdge j s.right) l r e

theorem transported_iff (n : IsLocalization (marked (allTheta 4)) j) (s : Roof A B) :
    Nonempty (Transported j l r e s) ↔
      homMk l ≫ homMk e = realizeRoof n s ≫ homMk r := by
  have := n.target
  have h := (model_iso n s.left).mpr (Cells.DefinitionSeven.dk_of_cover s.cover)
  have k : homMk (modelEdge j s.left) ≫ realizeRoof n s = homMk (modelEdge j s.right) :=
    realize_comm n s
  refine Transport.triangles_iff.trans ?_
  erw [← k,Category.assoc,Category.assoc,cancel_epi]
  rfl

theorem transport_edge (n : IsLocalization (marked (allTheta 4)) j)
    (l : Y.Edge (vertex j A) x) (r : Y.Edge (vertex j B) y)
    (w : IsoEdge (X := Y) r.edge) (e : Y.Edge x y) :
    ∃ s : Roof A B, Nonempty (Transported j l r e s) := by
  have h := (Joyal.isIso_iff r).mpr w
  let k := asIso (homMk r)
  obtain ⟨s,p⟩ := realize_surjective n A B ((homMk l ≫ homMk e) ≫ k.inv)
  refine ⟨s,(transported_iff n s).mpr ?_⟩
  exact ((congrArg (fun v => v ≫ homMk r) p).trans
    ((Category.assoc _ k.inv k.hom).trans
      ((congrArg (fun v => (homMk l ≫ homMk e) ≫ v) k.inv_hom_id).trans
        (Category.comp_id _)))).symm

theorem transported_equal (n : IsLocalization (marked (allTheta 4)) j)
    (w : IsoEdge (X := Y) r.edge) (s t : Roof A B) (z : Transported j l r e s) :
    Nonempty (Transported j l r e t) ↔ s.PathTest t (Roof.label B) := by
  have h := (Joyal.isIso_iff r).mpr w
  let k := asIso (homMk r)
  erw [transported_iff n t,(transported_iff n s).mp ⟨z⟩,← realize_equal n]
  exact cancel_mono k.hom

end
end WeakUnits.Geometry.Localization.RecursiveSource
