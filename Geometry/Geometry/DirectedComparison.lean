module
public import Geometry.AbsoluteDiagramExtension

@[expose] public section

/-! # The derived comparison is represented by the directed resolution simplex -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}
open SimplicialHo
open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)
open Joyal.Marked (IsLocalization Inverts)
namespace Resolution
variable (r : Resolution X) (a : X ⟶ Z) (i : X ⟶ Y) (b : Y ⟶ Z)
    (e : i ≫ b = r.op ≫ a)

/-- An actual edge of the functor quasicategory from the original diagram
to the restriction of its extension. -/
def link (e : i ≫ b = r.op ≫ a) :
    (diagrams X Z).Edge (vertices X Z a) (((pre i).app Z).app _ (vertices Y Z b)) :=
  Edge.mk (directed (r.unit ≫ a))
    ((directed_end _ 0).trans (by rw [← Category.assoc,r.start,Category.id_comp]))
    ((directed_end _ 1).trans (by rw [← Category.assoc,r.finish,vertices_pre,e]))

def comparison (e : i ≫ b = r.op ≫ a) :
    named a ⟶ (pull i Z).obj (named b) :=
  homMk (r.link a i b e)

theorem resolved [Z.Quasicategory] (h : Good (Δ[1] ◁ r.op ≫ r.unit ≫ a)) :
    IsIso ((pull r.op Z).map (r.comparison a i b e)) := by
  unfold pull comparison
  erw [mapHomotopyCategory_map_homMk,isIso_iff]
  change IsoEdge (X := diagrams X Z)
    (((pre r.op).app Z).app _ (directed (r.unit ≫ a)))
  rw [directed_restrict]
  exact (good_iff _).mp h

theorem absolute_comparison [Z.Quasicategory]
    (w : r.MarkedUnit W) (l : IsLocalization W i)
    (h : Good (Δ[1] ◁ r.op ≫ r.unit ≫ a)) :
    AbsoluteLeft i (r.comparison a i b e) :=
  r.absolute w l _ (r.resolved a i b e h)

end Resolution

end
end WeakUnits.Geometry.Joyal.Flow
