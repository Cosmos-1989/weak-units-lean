module
public import Geometry.IsomorphicTuples
public import Geometry.AllDiagramFibres
public import Geometry.DirectHorizontalComparison

@[expose] public section

/-! # Full faithfulness on the spaces of simplices with prescribed vertices -/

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

open Joyal (full)
open SegalFibre (Detected)
open SimplicialHo (diagrams)
variable {P : X _⦋0⦌ → Prop} {x : Vertices X m} {y : Vertices Y m}

/-- The induced map on the space of simplices with any specified list
of vertices is a simplicial homotopy equivalence, with the corresponding
comparison on topological realizations. -/
def FullyFaithful (f : X ⟶ Y) : Prop :=
  ∀ {m : ℕ} (x : Vertices X m), Detected (applyMap f x)

namespace FullyFaithful

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem of_iso (d : ∀ {k : ℕ} (x : Vertices X k), IsIso (applyMap f x)) :
    FullyFaithful f := by
  intro m x
  have := d x
  let r := applyMap f x
  have h : Large.IsHomotopyEquivalence r :=
    ⟨inv r, by rw [IsIso.hom_inv_id]; exact .refl _,
      by rw [IsIso.inv_hom_id]; exact .refl _⟩
  exact SegalFibre.detect (P := mapData x) (Q := mapData (images f x))
    (f := Large.back r) (Large.homotopy_equivalence.mpr h)

theorem of_equivalence [X.Quasicategory] [Y.Quasicategory] (d : Categorical f) :
    FullyFaithful f :=
  fun x => applyMap_detected d x

theorem comp (d : FullyFaithful f) (e : FullyFaithful g) : FullyFaithful (f ≫ g) := by
  intro k x
  rw [applyMap_comp]
  exact Large.detect_composite (A := mapData x) (B := mapData (images f x))
    (C := mapData (images g (images f x))) (f := applyMap f x) (p := applyMap g (images f x))
    (d x).homotopy (e (images f x)).homotopy

theorem pair (d : FullyFaithful f) (a b : X _⦋0⦌) : Detected (onPair f a b) := by
  have t (z : Vertices Y 1) (e : images f (pairVertices (X := X) a b) = z) :
      Detected (sendMaps f _ z e) := by
    subst z
    exact d _
  exact t _ (pair_images f a b)

end FullyFaithful

end
end WeakUnits.Geometry.Rectangular
