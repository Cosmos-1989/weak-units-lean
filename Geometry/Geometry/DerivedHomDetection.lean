module
public import Geometry.RowEquivalenceTest
public import WeakUnits.FoldedCriterion

@[expose] public section

/-! # Essential surjectivity and the derived fixed-boundary hom tests on a complete grid -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForDerivedHomDetection : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

open Theta.Positive.Rect.Multi (Fold Onto OnHoms recognize)
open Index (onFibre onDerived transport)
variable {n : ℕ} {X Z : Full (product (n+1))} (p : X ⟶ Z)

def Homs : Prop := ∀ z : Tuple.Points (C := product n) (read X) 1,
  pointwise (product n) (onDerived (mapped (I := product n) p z))

theorem on_homs_iff (h : Fibrant X) (k : Fibrant Z) :
    Homs p ↔ OnHoms (n := n) (readMap p) := by
  apply forall_congr'
  intro z
  refine (Index.derived_weak_iff (mapped (I := product n) p z) h k).trans ?_
  have r : onFibre (mapped (I := product n) p z) = transform (Tuple.induced (readMap p) z) :=
    Index.on_input (Index.atTuple _ z) p
  erw [r]
  exact pointwise_fibrant _ (fixed_fibrant X z h) (fixed_fibrant Z _ k)

theorem dk (h : Fold (n+1) (read X)) (k : Fold (n+1) (read Z)) :
    pointwise _ p ↔ Onto (n := n) (readMap p) ∧ Homs p := by
  have hx : Fibrant X := (fibrant_iff _).mpr h.injective
  have kz : Fibrant Z := (fibrant_iff _).mpr k.injective
  constructor
  · intro w
    exact ⟨fun y => ((pointwise_fibrant p hx kz).mp w (0,(product n).pt)).onto y,
      fun z => (Index.weak_along p (u := z) rfl hx kz w).2⟩
  rintro ⟨o,b⟩
  exact (pointwise_fibrant _ hx kz).mpr (recognize _ h k o ((on_homs_iff p hx kz).mp b))

theorem tested (h : Fold (n+1) (read X)) (k : Fold (n+1) (read Z)) :
    pointwise _ p ↔
      pointwise (product n) (transport (I := product n) p 0) ∧ Homs p := by
  have hx : Fibrant X := (fibrant_iff _).mpr h.injective
  have kz : Fibrant Z := (fibrant_iff _).mpr k.injective
  constructor
  · intro w
    exact ⟨(pointwise_fibrant _ (row_fibrant X 0 hx) (row_fibrant Z 0 kz)).mpr
      (fun a => (pointwise_fibrant _ hx kz).mp w (0,a)),((dk p h k).mp w).2⟩
  rintro ⟨e,b⟩
  apply (dk p h k).mpr
  refine ⟨?_,b⟩
  exact fun y => ((pointwise_fibrant _ (row_fibrant X 0 hx) (row_fibrant Z 0 kz)).mp e (product n).pt).onto y

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
