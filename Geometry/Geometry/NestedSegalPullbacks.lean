module
public import Geometry.SpineLimitTransport

@[expose] public section

/-! # The recursive category defined by categorical Segal limits -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace Spine
variable {P : Rows n} (h : Inner A) (L : Strings (series A) m)

theorem rebuild {U : Nested n} (d : Inner ((assemble n).obj U)) :
    nested d = U := by
  apply forget_inj
  exact layers_flatten ((forget n).obj U)

def DiscreteZero (U : Nested n) : Prop :=
  ∃ O : Type, Nonempty ((Functor.const (Axis n)ᵒᵖ).obj O ≅ (U.obj (op ⦋0⦌)).obj)

theorem inner_of {U : Nested n} (z : DiscreteZero U) : Inner ((assemble n).obj U) :=
  ⟨by rw [unfold_level]; exact (constant_iff _).mpr z,admissible_levels U⟩

theorem has_limits {U : Nested n} (z : DiscreteZero U) (m : ℕ) :
    ∃ S : Strings U m, Nonempty (IsLimit S) := by
  rw [← rebuild (inner_of z)]
  exact ⟨_,⟨modelLimit _ m⟩⟩

/-- In particular the Segal targets are computed inside the lower
category, even though it need not admit arbitrary limits. -/
theorem recursive_criterion (U : Nested n) :
    GoodRows n U ↔ DiscreteZero U ∧ Segal U := by
  rw [Iteration.criterion]
  constructor
  · rintro ⟨z,w⟩
    refine ⟨z,?_⟩
    have l := (segal_iff (inner_of (U := U) z)).mpr (w _)
    rwa [rebuild] at l
  rintro ⟨z,w⟩
  exact ⟨z,fun d => (segal_iff d).mp (by rwa [rebuild])⟩

end Spine
end
end WeakUnits.Geometry.Multi.Iteration
