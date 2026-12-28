module
public import Geometry.PresheafCylinderIso

@[expose] public section

/-! # The marking maps as arrows on the two coproducts of globes -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

abbrev sourceSum := ∐ cells (high A)
abbrev targetSum := ∐ cells (low A)
abbrev sourceIso := bundleIso (high A)
abbrev targetIso := bundleIso (low A)

def chosen : sourceSum A ⟶ simplicial X :=
  (sourceIso A).inv ≫ transform (selected A)

def degenerate : sourceSum A ⟶ targetSum A :=
  (sourceIso A).inv ≫ transform (collapse A) ≫ (targetIso A).hom

theorem selected_at (a : A.Idx) :
    Sigma.ι (cells (high A)) a ≫ chosen A =
      transform (cell (high A) a).const ≫ transform (selected A) := by
  unfold chosen sourceIso
  rw [← injection]
  erw [Category.assoc,Iso.hom_inv_id_assoc]
  rfl

theorem collapsed_at (a : A.Idx) :
    Sigma.ι (cells (high A)) a ≫ degenerate A =
      transform (cell (high A) a).const ≫ transform (collapse A) ≫ (targetIso A).hom := by
  unfold degenerate sourceIso
  rw [← injection]
  erw [Category.assoc,Iso.hom_inv_id_assoc]
  rfl

def cylinderIso : simplicial (tube A) ≅ interval (sourceSum A) :=
  standard (upper A) ≪≫ varying (sourceIso A)

def tipsIso : ends A ≅ sourceSum A ⨿ sourceSum A :=
  coprod.mapIso (sourceIso A) (sourceIso A)

def valuesIso : target A ≅ simplicial X ⨿ targetSum A :=
  coprod.mapIso (Iso.refl _) (targetIso A)

def inclusions (F : Full C) : F ⨿ F ⟶ interval F :=
  coprod.desc (endpoint F 0) (endpoint F 1)

theorem at_ends :
    insert A ≫ (cylinderIso A).hom = (tipsIso A).hom ≫ inclusions (sourceSum A) := by
  change _ ≫ ((standard _).hom ≫ (varying _).hom) =
    coprod.map (sourceIso A).hom (sourceIso A).hom ≫ _
  unfold insert inclusions
  apply coprod.hom_ext
  · rw [coprod.inl_desc_assoc,← Category.assoc,at_end,natural,
      coprod.inl_map_assoc,coprod.inl_desc]
  rw [coprod.inr_desc_assoc,← Category.assoc,at_end,natural,
    coprod.inr_map_assoc,coprod.inr_desc]

theorem at_values :
    evaluate A ≫ (valuesIso A).hom =
      (tipsIso A).hom ≫ coprod.map (chosen A) (degenerate A) := by
  change evaluate A ≫ coprod.map (𝟙 _) (targetIso A).hom =
    coprod.map (sourceIso A).hom (sourceIso A).hom ≫ _
  unfold evaluate chosen degenerate
  apply coprod.hom_ext
  · rw [coprod.inl_desc_assoc,Category.assoc,coprod.inl_map,Category.id_comp,
      coprod.inl_map_assoc,coprod.inl_map,Category.assoc,Iso.hom_inv_id_assoc]
  rw [coprod.inr_desc_assoc,Category.assoc,coprod.inr_map,
    coprod.inr_map_assoc,coprod.inr_map,Category.assoc,Iso.hom_inv_id_assoc,Category.assoc]

end Cylinders
end
end WeakUnits.Geometry.Sites
