module
public import Geometry.TupleProductComparison

@[expose] public section

/-! # The tuple step of Proposition 15.1 in the injective model on the inner directions -/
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

/-- The strict and derived fibres and the product of all consecutive hom
objects are complete and truncated in the inner directions. The equivalence
from the strict to the resolved fibre is over the prescribed row. -/
structure TupleComparison : Prop where
  square : IsPullback (includeFibre Y z) (terminal.from (fibre Y z))
    (evaluate Y m) (tuplePoint Y z)
  fibration : letI := model (fibrantDiagrams (product n))
    Fibration (evaluate (I := product n) Y m)
  fixed : iterated n (fibre Y z)
  derived : iterated n (resolvedFibre Y z)
  links : iterated n (homs Y z)
  comparison : ∃ u : fibre Y z ⟶ resolvedFibre Y z,
      u ≫ pullback.fst _ _ = includeFibre Y z ∧
      u ≫ pullback.snd _ _ = terminal.from _ ≫ (resolution Y z).i ∧
      pointwise _ u ∧ ∃ s, Inverse u s
  restriction : pointwise _ (segal Y z) ∧ ∃ s, Inverse (segal Y z) s

theorem tuple_comparison (h : iterated (n+1) Y) : TupleComparison Y z := by
  have k : Fibrant Y := (iterated_description (n+1)).fibrant (F := Y) h
  have g := inherits Y z h
  have t := product_inherits Y z h
  obtain ⟨a,b⟩ := resolved Y z k (truncatedGrid n) g
  have w := from_complete Y z h
  exact ⟨strict Y z,(input Y m k).2.2,g,a,t,b,w,
    (pointwise_iff_inverse ((iterated_description n).fibrant g)
      ((iterated_description n).fibrant t) _).mp w⟩

open WeakUnits.Geometry.Multi (toSites)

theorem proposition_15_1_fibre (X : (WeakUnits.Geometry.Multi.complete (n+1)).Obj)
    (t : Tuple.Points (C := product n) (read ((toSites (n+1)).obj X).obj) m) :
    TupleComparison ((toSites (n+1)).obj X).obj t :=
  tuple_comparison _ _ ((toSites (n+1)).obj X).property

end
end WeakUnits.Geometry.Sites.InnerTuples
