module
public import Geometry.CylinderReindexing

@[expose] public section

/-! # Naturality of the canonical pushout and invariance under equivalences of spans -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Change
variable {A} {D : Marks B Y} (h : Marks.Hom A D)

abbrev source (A : Marks B X) := pushout (chosen A) (starts A)

theorem cube : Cobase.Cube (starts A) (chosen A) (pieces A) (transform A.inclusion)
    (starts D) (chosen D) (pieces D) (transform D.inclusion)
    (upperMap h) (cylinderMap h) (transform h.map) (transform h.push) :=
  ⟨attached A,attached D,starts_mono A,starts_mono D,rim h,chosen_cells h,
    reindex h,read_injective h.natural.symm⟩

theorem objectwise (u : pointwise C (upperMap h)) (v : pointwise C (cylinderMap h))
    (p : pointwise C (transform h.map)) : pointwise C (transform h.push) :=
  Cobase.objectwise (cube h) u v p

theorem local_models (P : Presented C) (u : P.tested (upperMap h))
    (v : P.tested (cylinderMap h)) (p : P.tested (transform h.map)) :
    P.tested (transform h.push) :=
  Cobase.test (cube h) P u v p

def send : source A ⟶ source D :=
  pushout.desc (transform h.map ≫ pushout.inl _ _)
    (cylinderMap h ≫ pushout.inr _ _) (by
      rw [← Category.assoc,← chosen_cells,Category.assoc,pushout.condition,
        ← Category.assoc,rim,Category.assoc])

theorem along_old :
    pushout.inl _ _ ≫ send h = transform h.map ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

theorem along_new :
    pushout.inr _ _ ≫ send h = cylinderMap h ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

theorem natural :
    send h ≫ (presentation D).hom = (presentation A).hom ≫ transform h.push := by
  apply pushout.hom_ext
  · rw [← Category.assoc,along_old,Category.assoc,along_original,
      ← Category.assoc (pushout.inl _ _),along_original]
    exact read_injective h.natural.symm
  rw [← Category.assoc,along_new,Category.assoc,along_pieces,
    ← Category.assoc (pushout.inr _ _),along_pieces,reindex]

theorem identity (A : Marks B X) : send (Marks.Hom.identity A) = 𝟙 _ := by
  apply (cancel_mono (presentation A).hom).mp
  rw [natural,Marks.Hom.unit,Category.id_comp]
  exact read_injective rfl

theorem compose {E : Marks B T} (g : Marks.Hom D E) :
    send (h.seq g) = send h ≫ send g := by
  apply (cancel_mono (presentation E).hom).mp
  rw [natural,Marks.Hom.comp,Category.assoc,natural,← Category.assoc (send h),natural,
    Category.assoc]
  exact read_injective rfl

end Change
end Cylinders
end
end WeakUnits.Geometry.Sites
