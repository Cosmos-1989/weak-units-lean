module
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
public import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

@[expose] public section

/-! # Reading a model structure through a change of indexing category -/
namespace WeakUnits.Geometry.Transported
open CategoryTheory Limits HomotopicalAlgebra
noncomputable section
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory D] (e : C ≌ D)

@[instance_reducible] def model : ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨(cofibrations D).inverseImage e.functor⟩
  letI : CategoryWithFibrations C := ⟨(fibrations D).inverseImage e.functor⟩
  letI : CategoryWithWeakEquivalences C := ⟨(weakEquivalences D).inverseImage e.functor⟩
  exact ModelCategory.transport e rfl rfl rfl

theorem left {A B : C} (f : A ⟶ B) : letI := model e
    Cofibration f ↔ Cofibration (e.functor.map f) := by
  let := model e
  exact (cofibration_iff _).trans (cofibration_iff (e.functor.map f)).symm

theorem right {A B : C} (f : A ⟶ B) : letI := model e
    Fibration f ↔ Fibration (e.functor.map f) := by
  let := model e
  exact (fibration_iff _).trans (fibration_iff (e.functor.map f)).symm

theorem weak {A B : C} (f : A ⟶ B) : letI := model e
    WeakEquivalence f ↔ WeakEquivalence (e.functor.map f) := by
  let := model e
  exact (weakEquivalence_iff _).trans (weakEquivalence_iff (e.functor.map f)).symm

theorem fibrant (A : C) : letI := model e
    IsFibrant A ↔ IsFibrant (e.functor.obj A) := by
  let := model e
  exact (right e (terminal.from A)).trans (isFibrant_iff_of_isTerminal (e.functor.map (terminal.from A))
    (IsTerminal.isTerminalObj e.functor _ terminalIsTerminal)).symm

theorem cofibrant (A : C) : letI := model e
    IsCofibrant A ↔ IsCofibrant (e.functor.obj A) := by
  let := model e
  exact (left e (initial.to A)).trans (isCofibrant_iff_of_isInitial (e.functor.map (initial.to A))
    (IsInitial.isInitialObj e.functor _ initialIsInitial)).symm

end
end WeakUnits.Geometry.Transported
