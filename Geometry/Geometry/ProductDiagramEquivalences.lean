module
public import Geometry.ProductMarkings

@[expose] public section

/-! # Uncurrying a natural equivalence and restricting both variables -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams atBit interval)
variable {X A Y B T : SSet.{u}} {W : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
    {i : X ⟶ A} {j : Y ⟶ B}
theorem transpose_box (f : A ⊗ B ⟶ T) (i : X ⟶ A) (j : Y ⟶ B) :
    transpose ((i ⊗ₘ j) ≫ f) = i ≫ transpose f ≫ (pre j).app T := by
  rw [tensorHom_def,Category.assoc,transpose_pre,transpose_restrict]

theorem untranspose_pre (f : A ⟶ diagrams B T) (i : X ⟶ A) :
    untranspose (i ≫ f) = i ▷ B ≫ untranspose f := by
  apply transpose_injective
  rw [transpose_back,transpose_pre,transpose_back]

theorem at_bit_tensor (X Y : SSet.{u}) (a : Fin 2) :
    atBit (X ⊗ Y) a ≫ (α_ interval X Y).inv = atBit X a ▷ Y := rfl

theorem untranspose_related {f g : X ⟶ diagrams Y T} (h : Related f g) :
    Related (untranspose f) (untranspose g) := by
  obtain ⟨t,rfl,rfl⟩ := h
  refine ⟨(α_ interval X Y).inv ≫ untranspose t,?_,?_⟩ <;>
    rw [← Category.assoc,at_bit_tensor,untranspose_pre]

theorem uncurry_equivalence {f g : X ⊗ Y ⟶ T} (h : Related (transpose f) (transpose g)) :
    Related f g := by
  have k := untranspose_related h
  rwa [untranspose_back,untranspose_back] at k

theorem transpose_related {f g : X ⊗ Y ⟶ T} (h : Related f g) :
    Related (transpose f) (transpose g) := by
  obtain ⟨t,rfl,rfl⟩ := h
  refine ⟨transpose ((α_ interval X Y).hom ≫ t),?_,?_⟩ <;>
    rw [← transpose_pre,← at_bit_tensor,Category.assoc,Iso.inv_hom_id_assoc]

end
end WeakUnits.Geometry.Joyal.Marked
