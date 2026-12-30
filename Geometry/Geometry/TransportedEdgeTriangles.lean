module
public import Geometry.PureCompositionTriangles

@[expose] public section

/-! # Three compatible triangles for a change of edge representatives -/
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

namespace Transport
variable {a b c : Y _⦋0⦌} {u : Y.Edge c a} {v : Y.Edge c b}
    {l : Y.Edge a x} {r : Y.Edge b y} {e : Y.Edge x y}

structure Triangles (u : Y.Edge c a) (v : Y.Edge c b)
    (l : Y.Edge a x) (r : Y.Edge b y) (e : Y.Edge x y) where
  left : Y.Edge c x
  right : Y.Edge c y
  top : SSet.Edge.CompStruct u l left
  bottom : SSet.Edge.CompStruct v r right
  middle : SSet.Edge.CompStruct left e right

theorem triangles_iff [Y.Quasicategory] :
    Nonempty (Triangles u v l r e) ↔
      (homMk u ≫ homMk l) ≫ homMk e = homMk v ≫ homMk r := by
  constructor
  · rintro ⟨t⟩
    rw [Joyal.comp_iff.mp ⟨t.top⟩,Joyal.comp_iff.mp ⟨t.bottom⟩]
    exact Joyal.comp_iff.mp ⟨t.middle⟩
  · intro h
    obtain ⟨f,k⟩ := SimplicialHo.single (homMk u ≫ homMk l)
    obtain ⟨g,z⟩ := SimplicialHo.single (homMk v ≫ homMk r)
    refine ⟨⟨f,g,(Joyal.comp_iff.mpr k.symm).some,(Joyal.comp_iff.mpr z.symm).some,?_⟩⟩
    exact (Joyal.comp_iff.mpr (by rw [k,z,h])).some

end Transport

end
end WeakUnits.Geometry.Localization.RecursiveSource
