module
public import Geometry.PairEdge

@[expose] public section

/-! # The exact vertex set of the arrow complex -/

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

theorem reindex_bijective {A : Space.{1} 1} {u v : Tuple A m} (h : u = v) :
    Function.Bijective ((reindex h).hom.app (op ⦋n⦌)) := by
  subst v
  exact Function.bijective_id

theorem inRow_bijective (a b : X _⦋0⦌) :
    Function.Bijective (@inRow X a b) :=
  (Ho.asEdge_bijective (corner X a) (corner X b)).comp
    (reindex_bijective (n := 0) (pair_tuple (X := X) a b))

/-- A vertex of the mapping space records exactly one edge with the
prescribed endpoints. This statement holds before any fibrancy test. -/
theorem edgeAt_bijective (a b : X _⦋0⦌) : Function.Bijective (@edgeAt X a b) := by
  constructor
  · intro u v e
    apply (inRow_bijective (X := X) a b).1
    rw [← edgeAt_row, ← edgeAt_row, e]
  intro t
  obtain ⟨z,h⟩ := (inRow_bijective (X := X) a b).2 (t.map (rowIso X).inv)
  refine ⟨z, Edge.ext ?_⟩
  have r := congrArg Edge.edge ((edgeAt_row z).trans h)
  have u : Function.Injective (fun k => (rowIso X).inv.app (op ⦋1⦌) k) := by
    apply Function.LeftInverse.injective (g := fun k => (rowIso X).hom.app (op ⦋1⦌) k)
    exact fun k => ConcreteCategory.congr_hom (NatTrans.congr_app (rowIso X).inv_hom_id _) k
  exact u r

def pairEdge (a b : X _⦋0⦌) : (MappingSpace X a b) _⦋0⦌ ≃ X.Edge a b :=
  Equiv.ofBijective _ (edgeAt_bijective (X := X) a b)

end
end WeakUnits.Geometry.Rectangular
