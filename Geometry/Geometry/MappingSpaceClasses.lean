module
public import Geometry.PairEdge

@[expose] public section

/-! # Components of the Kan mapping space and Mathlib homotopy classes -/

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

def reindexComponents {A : Space.{1} 1} {u v : Tuple A m} (h : u = v) :
    π₀ (strings A u) ≃ π₀ (strings A v) := by
  subst v
  exact Equiv.refl _

theorem reindex_mk {A : Space.{1} 1} {u v : Tuple A m} (h : u = v)
    (z : (strings A u) _⦋0⦌) :
    reindexComponents h (π₀.mk z) = π₀.mk ((reindex h).hom.app (op ⦋0⦌) z) := by
  subst v
  rfl

variable [X.Quasicategory]

def intoRowHom (a b : X _⦋0⦌) :
    (mk (X := X) a ⟶ mk (X := X) b) ≃
      (Ho.rawObject (corner X a) ⟶ Ho.rawObject (corner X b)) := by
  let _ := Underlying.underlying (complete X)
  let F := mapHomotopyCategory (rowIso X).inv
  have : F.IsEquivalence := Joyal.Marked.on_ho (categorical_iso (rowIso X).symm)
  exact Equiv.ofBijective (F.map (X := mk a) (Y := mk b))
    ⟨fun _ _ h => F.map_injective h, fun f => F.map_surjective (X := mk a) (Y := mk b) f⟩

/-- The connected components of the Kan complex of arrows are the
morphisms of Mathlib's homotopy category of a quasicategory. -/
def edgeClasses (a b : X _⦋0⦌) :
    π₀ (MappingSpace X a b) ≃ (mk (X := X) a ⟶ mk (X := X) b) :=
  ((reindexComponents (pair_tuple (X := X) a b)).trans
    (Ho.rawEquiv (complete X) (corner X a) (corner X b))).trans
      (intoRowHom (X := X) a b).symm

theorem edgeClasses_mk (z : (MappingSpace X a b) _⦋0⦌) :
    edgeClasses (X := X) a b (π₀.mk z) = homMk (edgeAt z) := by
  apply (intoRowHom (X := X) a b).injective
  unfold edgeClasses
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply, reindex_mk]
  change homMk (inRow z) = (mapHomotopyCategory (rowIso X).inv).map (homMk (edgeAt z))
  rw [SSet.mapHomotopyCategory_map_homMk, edgeAt_row]
  rfl

end
end WeakUnits.Geometry.Rectangular
