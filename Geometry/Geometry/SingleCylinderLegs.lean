module
public import Geometry.CylinderPresentation

@[expose] public section

/-! # The two restrictions to each summand of the attached family -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

def summand (a : A.Idx) : cylinder A a ⟶ simplicial A.attach :=
  Sigma.ι (cylinder A) a ≫ pieces A

def cylinderAction (a : A.Idx) : interval (cells (high A) a) ⟶ simplicial A.attach :=
  Cylinder.alongMap (transform (cell (high A) a).const) ≫
    (standard (upper A)).inv ≫ transform (segment A)

theorem on_side (a : A.Idx) :
    Cylinder.side (individual A a) ≫ summand A a = cylinderAction A a := by
  unfold summand pieces assembled
  change Cylinder.side (individual A a) ≫
    Sigma.ι (fun i => Cylinder.obj (individual A i)) a ≫
      (Cylinder.iso (individual A) (cellwise A)).hom ≫ together A = _
  rw [← Category.assoc (Sigma.ι _ a),Cylinder.leg]
  unfold Cylinder.inclusionsOf
  rw [← Category.assoc,Cylinder.map_side,Category.assoc]
  have e : Cylinder.side (degenerate A) ≫ together A = path A :=
    pushout.inl_desc _ _ _
  rw [e]
  unfold path cylinderIso cylinderAction Cylinder.alongMap
  change _ ≫ ((Cylinder.timesInterval C).map (sourceIso A).inv ≫ (standard (upper A)).inv) ≫ _ = _
  erw [Category.assoc,← Category.assoc,← Functor.map_comp]
  unfold sourceIso
  rw [← injection]
  erw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rfl

theorem on_cap (a : A.Idx) :
    Cylinder.cap (individual A a) ≫ summand A a =
      transform (cell (low A) a).const ≫ transform (bottom A) := by
  unfold summand pieces assembled
  change Cylinder.cap (individual A a) ≫
    Sigma.ι (fun i => Cylinder.obj (individual A i)) a ≫
      (Cylinder.iso (individual A) (cellwise A)).hom ≫ together A = _
  rw [← Category.assoc (Sigma.ι _ a),Cylinder.leg]
  unfold Cylinder.inclusionsOf
  rw [← Category.assoc,Cylinder.map_cap,Category.assoc]
  have e : Cylinder.cap (degenerate A) ≫ together A = coprod.inr ≫ values A :=
    pushout.inr_desc _ _ _
  rw [e,other]
  unfold targetIso
  rw [← injection]
  erw [Category.assoc,Iso.hom_inv_id_assoc]
  rfl

end Cylinders
end
end WeakUnits.Geometry.Sites
