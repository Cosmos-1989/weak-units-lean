module
public import Geometry.MixedSegalProducts
public import Geometry.PresheafComponents

@[expose] public section

/-! # The canonical map from the derived tuple to the product of homs up to a unique homotopy class -/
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

theorem descend_weak {I : Theta.Cat} {A B C : Full I} (u : A ⟶ B) (f : A ⟶ C)
    (h : ∃ v, Inverse u v) (w : pointwise I f) :
    ∃ g : B ⟶ C, component (u ≫ g) = component f ∧ pointwise I g ∧
      ∀ k : B ⟶ C, component (u ≫ k) = component f → component k = component g := by
  obtain ⟨v,b,e⟩ := h
  have r : Inverse v u := ⟨e,b⟩
  refine ⟨v ≫ f,?_,MarkedCompletion.Families.pointwise_comp r.pointwise w,?_⟩
  · rw [← Category.assoc,← component_post,b,component_post,Category.id_comp]
  intro k d
  rw [← component_pre,← d,component_pre,← Category.assoc,← component_post,e,component_post,
    Category.id_comp]

open InnerTuples (row fibre includeFibre resolvedFibre tuplePoint resolution)
open MarkedCompletion
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
variable {m : ℕ} (Y : Full (shape n (r+1))) (z : Tuple.Points (C := shape n r) (read Y) m)

theorem mixed_derived_comparison (h : Mixed.Truncated n (r+1) (read Y)) :
    ∃ u : fixed Y z ⟶ derived Y z, u ≫ pullback.fst _ _ = includeFibre (I := shape n r) Y z ∧
      pointwise (shape n r) u ∧ ∃ g : derived Y z ⟶ factors Y z,
        component (u ≫ g) = component (restrictEdges Y z) ∧ pointwise (shape n r) g ∧
        ∀ v : derived Y z ⟶ factors Y z,
          component (u ≫ v) = component (restrictEdges Y z) → component v = component g := by
  have k : Fibrant Y := (fibrant_iff _).mpr h.1.fibrant
  obtain ⟨_,u,e,_,w,b⟩ := InnerTuples.resolved (I := shape n r) Y z k (bounded n r) (h.tuple z)
  exact ⟨u,e,w,descend_weak u _ b (edge_equivalence Y z h.1)⟩

end
end WeakUnits.Geometry.Sites.Rectangular
