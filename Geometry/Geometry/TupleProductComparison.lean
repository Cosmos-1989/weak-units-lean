module
public import Geometry.TupleResolution
public import Geometry.GridPresentations
public import Geometry.CompleteSmallFamilies
public import WeakUnits.TupleCompleteness

@[expose] public section

/-! # Restriction to the consecutive edges of a fixed tuple -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
open Presented (fibrantDiagrams)
open WeakUnits.Geometry.Multi.Global (truncatedGrid)
open Theta.Positive.Rect.Multi (Fold TopHoms)
open MarkedCompletion
variable {n m : ℕ} (Y : Full (product (n+1))) (z : Tuple.Points (C := product n) (read Y) m)

abbrev edges (i : Fin m) := Tuple.fibre (read Y) (Tuple.edge z i)
abbrev homs := ∏ᶜ (Explicit.terms (edges Y z))

def segal : fibre Y z ⟶ homs Y z :=
  transform (Tuple.segal (read Y) z) ≫ (Explicit.prodIso (edges Y z)).hom

theorem segal_at (i : Fin m) :
    segal Y z ≫ Pi.π (Explicit.terms (edges Y z)) i =
      transform (Tuple.segal (read Y) z) ≫ Explicit.project (edges Y z) i := by
  rw [segal,Category.assoc,Explicit.prod_projection]

theorem segal_weak (h : Fold (n+1) (read Y)) : pointwise _ (segal Y z) := by
  apply Families.pointwise_comp _ (Families.pointwise_iso _)
  apply (pointwise_iff _).mpr
  intro x
  exact (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv
    (Tuple.segal_equiv h.injective h.1.spines z x))

theorem inherits (h : iterated (n+1) Y) : iterated n (fibre Y z) := by
  obtain ⟨k,t⟩ := (Theta.Positive.Rect.Multi.truncated_iff _).mp
    ((iterated_description (n+1)).objects _ |>.mp h)
  exact ((iterated_description n).objects _).mpr
    ((Theta.Positive.Rect.Multi.truncated_iff _).mpr ⟨k.onTuple z,t.onTuple k z⟩)

theorem product_inherits (h : iterated (n+1) Y) : iterated n (homs Y z) :=
  product_fibrant _ (truncatedGrid n) (fun i => inherits Y (Tuple.edge z i) h)

theorem from_complete (h : iterated (n+1) Y) : pointwise _ (segal Y z) :=
  segal_weak Y z ((Theta.Positive.Rect.Multi.truncated_iff _).mp
    (((iterated_description (n+1)).objects _).mp h)).1

end
end WeakUnits.Geometry.Sites.InnerTuples
