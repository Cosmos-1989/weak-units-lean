module
public import Geometry.ForkSquare

@[expose] public section

/-! # A trivial cofibration followed by the Kan fibration of based paths -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Based
open Pasting
open Pasting.Fillers (between finish head basepoint)
variable {X Y Z : Pasting.Simp}
local instance modelForBasedPoint : ModelCategory SSet.{0} := model
variable (x : X.obj 0)

def stationary : Δ[0] ⟶ diagram (head x) :=
  pointIso.inv ≫ arrow (MappingPath.sectionMap (basepoint x))

theorem stationary_over :
    stationary x ≫ arrow (finish x) = Sections.point x := by
  unfold stationary
  rw [Category.assoc]
  have h : arrow (MappingPath.sectionMap (basepoint x)) ≫ arrow (finish x) =
      arrow (basepoint x) := congrArg arrow (MappingPath.factored (basepoint x))
  rw [h]
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem weak_of_equiv {a : Pasting.Map X Y} (h : HEquiv a) :
    WeakEquivalence (arrow a) :=
  (Sections.weak_arrow _).mpr ((weakMap_iff _).mpr (KanTest.of_equiv h))

theorem stationary_weak (k : KanObject X) : WeakEquivalence (stationary x) := by
  have e : HEquiv (MappingPath.sectionMap (basepoint x)) :=
    HEquiv.cancel_right (.of_trivial (MappingPath.trivial (basepoint x) k))
      (show HEquiv (Pasting.identity (Pasting.discrete Unit)) from
        ⟨Pasting.identity _,.refl _,.refl _⟩)
  have w := weak_of_equiv e
  unfold stationary
  infer_instance

theorem point_factorization (k : KanObject X) :
    Cofibration (stationary x) ∧ WeakEquivalence (stationary x) ∧
    Fibration (arrow (finish x)) ∧ stationary x ≫ arrow (finish x) = Sections.point x :=
  ⟨(cofibration _).mpr ⟨fun _ _ _ => Sections.to_point _ _⟩,stationary_weak x k,
    (criterion _).mpr (Fillers.finish_kan k x),stationary_over x⟩

end Based
end
end WeakUnits.Geometry.KanQuillen
