module
public import Geometry.SpaceCorner

@[expose] public section

/-! # The cartesian pushout product in the simplicial model category -/
namespace WeakUnits.Geometry.SingleSite
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Sites (Shape Full)
noncomputable section
variable {K L A B : SSet.{0}}
open CategoryTheory.MonoidalCategory
open Sites.PushoutProduct (edge side corner push monic)
variable (u : A ⟶ B) (i : K ⟶ L)
local instance : ModelCategory SSet.{0} := model

theorem commutes :
    (u ⊗ₘ 𝟙 K) ≫ (𝟙 B ⊗ₘ i) = (𝟙 A ⊗ₘ i) ≫ (u ⊗ₘ 𝟙 L) := rfl

variable {Z : SSet.{0}} {a : B ⊗ K ⟶ Z} {b : A ⊗ L ⟶ Z}
  (s : IsPushout (u ⊗ₘ 𝟙 K) (𝟙 A ⊗ₘ i) a b)

include s in
theorem formula (h : Mono u) (k : Mono i) :
    s.desc _ _ (commutes u i) =
      (s.isoIsPushout _ _ (product_square u i h k)).hom ≫ joinMap u i := by
  apply s.hom_ext
  · rw [s.inl_desc,← Category.assoc,s.inl_isoIsPushout_hom]
    rfl
  rw [s.inr_desc,← Category.assoc,s.inr_isoIsPushout_hom]
  rfl

include s in
theorem product (h : Cofibration u) (k : Cofibration i) :
    Cofibration (s.desc _ _ (commutes u i)) ∧
      ((WeakEquivalence u ∨ WeakEquivalence i) → WeakEquivalence (s.desc _ _ (commutes u i))) := by
  have m := (left u).mp h
  have n := (left i).mp k
  rw [formula u i s m n]
  have _ := monic_product u i
  refine ⟨(left _).mpr (by infer_instance),fun e => ?_⟩
  have _ := weak_product u i m n e
  infer_instance

end
end WeakUnits.Geometry.SingleSite
