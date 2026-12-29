module
public import Geometry.TruncatedMixedModels
public import Geometry.FibrationsOnLocalObjects
public import Geometry.DerivedTupleTheorem

@[expose] public section

/-! # The vertex fibration and tuple pullback in each complete inner model -/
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

theorem vertex_map (m : ℕ) (h : CSS n (r+1) (read Y)) :
    letI := model (mixed n r)
    IsFibrant (row (I := shape n r) Y m) ∧ IsFibrant (InnerTuples.vertices (I := shape n r) Y m) ∧
      Fibration (InnerTuples.evaluate (I := shape n r) Y m) := by
  let := model (mixed n r)
  have a (i) : (mixed n r).models (row (I := shape n r) Y i) := h.row i
  have b := InnerTuples.product_fibrant (fun _ : Fin (m+1) => row (I := shape n r) Y 0) (mixed n r)
    (fun _ => a 0)
  have d : Fibrant Y := (fibrant_iff Y).mpr h.fibrant
  refine ⟨(Recognition.fibrant _ _).mpr (a m),(Recognition.fibrant _ _).mpr b,?_⟩
  exact (Recognition.fibration _ _).mpr
    ((Recognition.injective_on_models _ (a m) b _).mpr
      ((Recognition.fibration (Presented.fibrantDiagrams _) _).mp
        (InnerTuples.fibration (I := shape n r) Y m d)))

theorem pullback_criterion (h : CSS n (r+1) (read Y)) :
    letI := model (mixed n r)
    IsPullback (includeFibre (I := shape n r) Y z) (terminal.from (fibre (I := shape n r) Y z))
      (InnerTuples.evaluate (I := shape n r) Y m) (tuplePoint (I := shape n r) Y z) ∧
      Fibration (InnerTuples.evaluate (I := shape n r) Y m) ∧
      IsFibrant (fibre (I := shape n r) Y z) ∧ IsFibrant (resolvedFibre (I := shape n r) Y z) := by
  let := model (mixed n r)
  have d : Fibrant Y := (fibrant_iff Y).mpr h.fibrant
  have e : (mixed n r).models (fibre (I := shape n r) Y z) := h.tuple z
  exact ⟨InnerTuples.strict _ _,(vertex_map Y m h).2.2,(Recognition.fibrant _ _).mpr e,
    (Recognition.fibrant _ _).mpr (InnerTuples.resolved (I := shape n r) Y z d (mixed n r) e).1⟩

end
end WeakUnits.Geometry.Sites.Rectangular
