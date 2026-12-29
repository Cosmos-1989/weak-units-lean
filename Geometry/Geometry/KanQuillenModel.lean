module
public import Geometry.AllHornFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

@[expose] public section

/-! # Kan–Quillen structure with Mathlib's cofibrations and fibrations -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SingleSite (diagrams)
noncomputable section
variable {K L A B : SSet.{0}}

local instance : ModelCategory (Sites.Full Theta.base) := Sites.Recognition.model SingleSite.P

/-- Here the two lifting classes are the scoped Mathlib instances.
Weak equivalences use the derived mapping test into all Kan complexes. -/
@[instance_reducible] def model : ModelCategory SSet.{0} := by
  letI : CategoryWithWeakEquivalences SSet.{0} := ⟨Small.weak⟩
  refine ModelCategory.transport diagrams ?_ ?_ ?_
  · exact SingleSite.cofibrations_eq.symm
  · ext X Y p
    exact (full_test p).symm
  · exact SingleSite.weak_eq.symm

local instance : ModelCategory SSet.{0} := model

theorem cofibrations : HomotopicalAlgebra.cofibrations SSet.{0} =
    MorphismProperty.monomorphisms SSet.{0} := rfl

theorem fibrations : HomotopicalAlgebra.fibrations SSet.{0} = J.rlp := rfl

theorem equivalences : weakEquivalences SSet.{0} = Small.weak := rfl

theorem anodyne : SSet.anodyneExtensions.{0} = Small.Anodyne :=
  (fibrations_llp (C := SSet.{0})).trans rfl

theorem trivial : trivialFibrations SSet.{0} = Small.Trivial := by
  rw [← cofibrations_rlp]
  rfl

theorem boundary : trivialFibrations SSet.{0} = I.rlp := by
  rw [trivial]
  ext X Y p
  exact (Small.trivial_iff p).trans (Small.boundary_iff p).symm

end
end WeakUnits.Geometry.KanQuillen
