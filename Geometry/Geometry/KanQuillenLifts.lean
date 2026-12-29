module
public import Geometry.KanQuillenEnrichment
public import Geometry.SpacesOfLifts

@[expose] public section

/-! # Spaces of continuous lifts for the actual realized simplicial map -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
noncomputable section
variable {K L A B : SSet.{0}}
local instance : ModelCategory SSet.{0} := model

theorem splitting (p : K ⟶ L) (h : Small.Trivial p) :
    Nonempty (Fibrewise.Splitting (SSet.toTop.map p).hom) := by
  obtain ⟨X,rfl⟩ := Small.ranges K
  obtain ⟨Y,rfl⟩ := Small.ranges L
  have e : arrow (extract p) = p := (homEquiv X Y).apply_symm_apply p
  rw [← e]
  exact ⟨Fibrewise.split ((Small.trivial_iff p).mp h)⟩

universe v

structure LiftTest (p : K ⟶ L) : Prop where
  fibration : Fibration p
  weak : WeakEquivalence p
  boundaries : SSet.modelCategoryQuillen.I.rlp p
  split : Nonempty (Fibrewise.Splitting (SSet.toTop.map p).hom)
  families : ∀ (E : Type v) [TopologicalSpace E] (h : C(E,SSet.toTop.obj L)),
    ContractibleSpace (Fibrewise.Lifts (SSet.toTop.map p).hom h)

theorem lift_test (p : K ⟶ L) (h : Small.Trivial p) : LiftTest.{v} p :=
  let k := (acyclic_fibration_iff p).mpr h
  ⟨k.1,k.2,(acyclic_fibration _).mp k,splitting p h,
    fun _ _ a => (splitting p h).some.lifts_contractible a⟩

end
end WeakUnits.Geometry.KanQuillen
