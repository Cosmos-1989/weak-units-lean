module
public import Geometry.DerivedHomDetection
public import Geometry.FunctionComponents
public import WeakUnits.TopCriterion

@[expose] public section

/-! # Testing a map of top fibres by the actual Mathlib functor of connected components -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForTopComponentTest : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

open Pasting (HEquiv)

theorem top {X Z : Pasting.Simp} (q : Pasting.Map X Z) (h : Pasting.Truncated X) (k : Pasting.Truncated Z) :
    HEquiv q ↔ Function.Bijective q.components := by
  have a : HEquiv X.quotient := .of_trivial h
  have b : HEquiv Z.quotient := .of_trivial k
  have c : q.thenMap Z.quotient = X.quotient.thenMap (Pasting.onDiscrete q.components) :=
    Pasting.Map.ext fun x => q.quotient_natural x
  rw [show Function.Bijective q.components ↔ _ from (Pasting.discrete_iff q.components).symm]
  constructor
  · intro e
    apply HEquiv.cancel_left a
    rw [← c]
    exact e.comp b
  intro e
  apply HEquiv.cancel_right b
  rw [c]
  exact a.comp e

theorem zero {X Z : SSet.{0}} (q : X ⟶ Z)
    (h : Pasting.Truncated (fromSet X)) (k : Pasting.Truncated (fromSet Z)) :
    HEquiv (extract q) ↔ Function.Bijective (SSet.mapπ₀ q) := by
  rw [top _ h k,← Small.relabel_map]
  exact ((Equiv.comp_bijective _ (Small.components Z)).trans
    ((Small.components X).symm.bijective_comp (extract q).components)).symm

theorem hits {X Z : SSet.{0}} (q : X ⟶ Z) :
    Function.Surjective (SSet.mapπ₀ q) ↔
      ∀ y : (fromSet Z).obj 0, ∃ x, (fromSet Z).cls ((extract q).app x) = (fromSet Z).cls y := by
  rw [← Small.relabel_map]
  have e : Function.Surjective (Small.relabel X Z (extract q).components) ↔
      Function.Surjective (extract q).components := by
    exact (Equiv.comp_surjective _ (Small.components Z)).trans
      ((Small.components X).symm.surjective_comp (extract q).components)
  rw [e]
  constructor
  · intro l y
    obtain ⟨z,r⟩ := l ((fromSet Z).cls y)
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨x,r⟩
  intro l y
  obtain ⟨z,rfl⟩ := Quotient.exists_rep y
  obtain ⟨x,r⟩ := l z
  exact ⟨(fromSet X).cls x,r⟩

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
