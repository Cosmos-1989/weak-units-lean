module
public import Geometry.KanQuillenModel

@[expose] public section

/-! # Kan, horn, boundary and monomorphism tests for the same model -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
noncomputable section
variable {K L A B : SSet.{0}}
local instance : ModelCategory SSet.{0} := model

theorem weak (p : K ⟶ L) : WeakEquivalence p ↔ Small.weak p :=
  weakEquivalence_iff _

theorem cofibration (i : A ⟶ B) : Cofibration i ↔ Mono i :=
  SSet.modelCategoryQuillen.cofibration_iff _

theorem fibrant (K : SSet.{0}) : IsFibrant K ↔ SSet.KanComplex K := Iff.rfl

theorem fibration (p : K ⟶ L) :
    Fibration p ↔ SSet.modelCategoryQuillen.J.rlp p :=
  SSet.modelCategoryQuillen.fibration_iff _

theorem acyclic (i : A ⟶ B) :
    SSet.anodyneExtensions i ↔ Mono i ∧ WeakEquivalence i := by
  rw [anodyne,weak]
  rfl

theorem acyclic_fibration (p : K ⟶ L) :
    (Fibration p ∧ WeakEquivalence p) ↔ SSet.modelCategoryQuillen.I.rlp p := by
  rw [← mem_trivialFibrations_iff,boundary]

theorem acyclic_fibration_iff (p : K ⟶ L) :
    (Fibration p ∧ WeakEquivalence p) ↔ Small.Trivial p := by
  rw [← mem_trivialFibrations_iff,trivial]

theorem realize (p : K ⟶ L) (h : WeakEquivalence p) : Standard.Equivalence p :=
  Small.weak_realization p ((weak p).mp h)

end
end WeakUnits.Geometry.KanQuillen
