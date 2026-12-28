module
public import Geometry.MarkedCoproducts

@[expose] public section

/-! # The double mapping cylinder over the coproduct of all marked cells -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

abbrev endsMap := coprod.map (chosen A) (degenerate A)

def path : interval (sourceSum A) ⟶ simplicial A.attach :=
  (cylinderIso A).inv ≫ transform (segment A)

def values : simplicial X ⨿ targetSum A ⟶ simplicial A.attach :=
  (valuesIso A).inv ≫ legs A

theorem standard_square :
    IsPushout (inclusions (sourceSum A)) (endsMap A) (path A) (values A) := by
  refine (square A).of_iso (tipsIso A) (cylinderIso A) (valuesIso A) (Iso.refl _)
    (at_ends A) (at_values A) ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,path,Iso.hom_inv_id_assoc]
  rw [Iso.refl_hom,Category.comp_id,values,Iso.hom_inv_id_assoc]

theorem ends_mono : CategoryTheory.Mono (inclusions (sourceSum A)) := by
  have := insert_mono A
  rw [show inclusions (sourceSum A) =
    (tipsIso A).inv ≫ (insert A ≫ (cylinderIso A).hom) by
      rw [at_ends,Iso.inv_hom_id_assoc]]
  infer_instance

abbrev colimit := pushout (inclusions (sourceSum A)) (endsMap A)

def identify : colimit A ≅ simplicial A.attach :=
  (standard_square A).isoPushout.symm

theorem identify_cylinder : pushout.inl _ _ ≫ (identify A).hom = path A :=
  (standard_square A).inl_isoPushout_inv

theorem identify_values : pushout.inr _ _ ≫ (identify A).hom = values A :=
  (standard_square A).inr_isoPushout_inv

theorem original : coprod.inl ≫ values A = transform A.inclusion := by
  change coprod.inl ≫ coprod.map (𝟙 _) (targetIso A).inv ≫
    coprod.desc (transform A.inclusion) (transform (bottom A)) = _
  rw [coprod.inl_map_assoc,Category.id_comp,coprod.inl_desc]

theorem other : coprod.inr ≫ values A = (targetIso A).inv ≫ transform (bottom A) := by
  change coprod.inr ≫ coprod.map (𝟙 _) (targetIso A).inv ≫
    coprod.desc (transform A.inclusion) (transform (bottom A)) = _
  rw [coprod.inr_map_assoc,coprod.inr_desc]

theorem standard_mapping {F : Full C} (k : Fibrant F) :
    FibrantSquare (pre (path A) F) (pre (values A) F)
      (pre (inclusions (sourceSum A)) F) (pre (endsMap A) F) :=
  fibrant_square (standard_square A) (ends_mono A) k

end Cylinders
end
end WeakUnits.Geometry.Sites
