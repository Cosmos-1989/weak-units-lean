module
public import Geometry.MixedTupleModel

@[expose] public section

/-! # The comparison from a strict fibre to the actual product of consecutive homs -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
open WeakUnits.Geometry.Multi (Diagrams diagrams)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid indexed indexedMap)
open WeakUnits.Geometry.Multi.Global.Models (structureOn)
open Presented (completeTheta topTheta)
variable {n : ℕ}
open Mixed (CSS shape diagonal)
variable {j r k l : ℕ}

open InnerTuples (row fibre includeFibre resolvedFibre tuplePoint resolution)
open MarkedCompletion
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
variable {m : ℕ} (Y : Full (shape n (r+1))) (z : Tuple.Points (C := shape n r) (read Y) m)

abbrev edge (i : Fin m) := Tuple.fibre (C := shape n r) (read Y) (Tuple.edge z i)
abbrev factors := ∏ᶜ (Explicit.terms (edge Y z))
abbrev fixed := fibre (I := shape n r) Y z
abbrev derived := resolvedFibre (I := shape n r) Y z

def restrictEdges : fixed Y z ⟶ factors Y z :=
  transform (Tuple.segal (read Y) z) ≫ (Explicit.prodIso (edge Y z)).hom

theorem edge_at (i : Fin m) :
    restrictEdges Y z ≫ Pi.π (Explicit.terms (edge Y z)) i =
      transform (Tuple.segal (read Y) z) ≫ Explicit.project (edge Y z) i := by
  exact (Category.assoc _ _ _).trans (congrArg (fun f =>
    transform (Tuple.segal (read Y) z) ≫ f) (Explicit.prod_projection _ i))

theorem edge_equivalence (h : CSS n (r+1) (read Y)) :
    pointwise (shape n r) (restrictEdges Y z) := by
  apply Families.pointwise_comp _ (Families.pointwise_iso _)
  apply (pointwise_iff _).mpr
  intro x
  exact (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv
    (Tuple.segal_equiv h.fibrant h.1.spines z x))

theorem all_factors (h : Mixed.Truncated n (r+1) (read Y)) :
    (bounded n r).models (factors Y z) :=
  InnerTuples.product_fibrant _ (bounded n r) (fun i => h.tuple (Tuple.edge z i))

theorem truncated_pullbacks (h : Mixed.Truncated n (r+1) (read Y)) :
    (bounded n r).models (fixed Y z) ∧ (bounded n r).models (derived Y z) := by
  have k : Fibrant Y := (fibrant_iff _).mpr h.1.fibrant
  exact ⟨h.tuple z,(InnerTuples.resolved (I := shape n r) Y z k (bounded n r) (h.tuple z)).1⟩

end
end WeakUnits.Geometry.Sites.Rectangular
