module
public import Geometry.MappingSpaceClasses
public import Geometry.MappingSpaceVertices

@[expose] public section

/-! # The action on edges and on homotopy classes of arrows -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings)
open MG (endsOf)
open SSet (π₀ Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}

theorem sendMaps_val (f : X ⟶ Y) (x : Vertices X m) (y : Vertices Y m)
    (h : images f x = y) (z : (Maps x) _⦋n⦌) :
    ((sendMaps f x y h).app (op ⦋n⦌) z).val = Grid.push z.val f := by
  subst y
  exact applyMap_val f x z

theorem edgeAt_natural (f : X ⟶ Y) (z : (MappingSpace X a b) _⦋0⦌) :
    edgeAt ((onPair f a b).app (op ⦋0⦌) z) = (edgeAt z).map f := by
  apply Edge.ext
  rw [edgeAt_val, Edge.map_edge, edgeAt_val]
  unfold onPair
  rw [sendMaps_val]
  rfl

variable [X.Quasicategory]

theorem edgeClasses_vertex (e : X.Edge a b) :
    edgeClasses (X := X) a b (π₀.mk ((pairEdge (X := X) a b).symm e)) = homMk e := by
  rw [edgeClasses_mk]
  exact congrArg homMk ((pairEdge (X := X) a b).apply_symm_apply e)

theorem edgeClasses_natural [Y.Quasicategory] (f : X ⟶ Y) (z : π₀ (MappingSpace X a b)) :
    edgeClasses (X := Y) (f.app _ a) (f.app _ b) (SSet.mapπ₀ (onPair f a b) z) =
      (mapHomotopyCategory f).map (edgeClasses (X := X) a b z) := by
  obtain ⟨z,rfl⟩ := π₀.mk_surjective z
  rw [SSet.mapπ₀_mk, edgeClasses_mk, edgeClasses_mk,
    SSet.mapHomotopyCategory_map_homMk, edgeAt_natural]

theorem component_iff (z w : (MappingSpace X a b) _⦋0⦌) :
    π₀.mk (X := MappingSpace X a b) z = π₀.mk w ↔ homMk (edgeAt z) = homMk (edgeAt w) := by
  rw [← (edgeClasses (X := X) a b).injective.eq_iff, edgeClasses_mk, edgeClasses_mk]

end
end WeakUnits.Geometry.Rectangular
