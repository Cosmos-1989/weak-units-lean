module
public import Geometry.SpaceProduct
public import WeakUnits.ArbitraryHornCriterion

@[expose] public section

/-! # The horn characterization of fibrations without a fibrancy hypothesis on the base -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open SingleSite (diagrams)
noncomputable section
variable {K L A B : SSet.{0}}

open SSet.modelCategoryQuillen in
theorem criterion (p : K ⟶ L) : Fibration p ↔ Pasting.KanFibration (extract p) :=
  ⟨fun h => Pasting.Horn.Classifier.arbitrary (SingleSite.read_horn h),Small.fibration_of_read p⟩

open SSet.modelCategoryQuillen in
theorem acyclic_lifting (p : K ⟶ L) : Fibration p ↔ Small.Anodyne.rlp p :=
  (criterion p).trans ⟨SingleSite.lifts,Small.kan_of_lifting p⟩

theorem full_test (p : K ⟶ L) : letI := SingleSite.model
    fibrations SSet.{0} p ↔ SSet.modelCategoryQuillen.J.rlp p := by
  let := SingleSite.model
  exact (HomotopicalAlgebra.fibration_iff p).symm.trans
    ((SingleSite.fibration p).trans ((criterion p).symm.trans
      (SSet.modelCategoryQuillen.fibration_iff p)))

end
end WeakUnits.Geometry.KanQuillen
