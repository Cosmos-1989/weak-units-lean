module
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.SmallObject.Basic

@[expose] public section

/-! # Small families in a locally presentable category admit functorial factorizations -/
namespace WeakUnits.Geometry.Recognition
open CategoryTheory Limits Opposite MorphismProperty
noncomputable section
variable {C : Type 1} [Category.{0} C] {A B X Y : C}

variable [IsLocallyPresentable.{0} C] {ι : Type} {D E : ι → C}
  (w : (i : ι) → D i ⟶ E i)

theorem permits : HasSmallObjectArgument.{0} (ofHoms w) := by
  have : IsSmall.{0} (ofHoms w) := isSmall_ofHoms w
  obtain ⟨κ,hκ,h⟩ := ObjectProperty.le_isCardinalPresentable.{0} (ObjectProperty.ofObj D)
  have : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero hκ.out
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  refine ⟨κ,hκ,inferInstance,{ preservesColimit := ?_ }⟩
  rintro A B X Y i ⟨j⟩ f hf
  have : IsCardinalPresentable (D j) κ := h _ ⟨j⟩
  have := preservesColimitsOfShape_of_isCardinalPresentable (D j) κ κ.ord.ToType
  infer_instance

theorem factorizations : HasFunctorialFactorization (ofHoms w).rlp.llp (ofHoms w).rlp := by
  have := permits w
  infer_instance

theorem wfs : IsWeakFactorizationSystem (ofHoms w).rlp.llp (ofHoms w).rlp := by
  have := factorizations w
  exact IsWeakFactorizationSystem.mk' _ _ (fun _ p h hp => h p hp)

end
end WeakUnits.Geometry.Recognition
