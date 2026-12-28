module
public import Geometry.SumOfCylinders

@[expose] public section

/-! # One collapse and one mapping cylinder for each marked vertex -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

def collapseCell (a : A.Idx) : NatMap (yo (high A a)) (yo (low A a)) where
  app f := C.mul f (B.arrow a.1)
  natural f g := C.assoc f g (B.arrow a.1)

def individual (a : A.Idx) : cells (high A) a ⟶ cells (low A) a :=
  transform (collapseCell A a).const

theorem cellwise (a : A.Idx) : Sigma.ι (cells (high A)) a ≫ degenerate A =
    individual A a ≫ Sigma.ι (cells (low A)) a := by
  rw [collapsed_at,← injection]
  erw [← Category.assoc,← Category.assoc]

def cylinder (a : A.Idx) := Cylinder.obj (individual A a)

abbrev all := ∐ cylinder A

def assembled : all A ≅ Cylinder.obj (degenerate A) :=
  Cylinder.iso (individual A) (cellwise A)

abbrev starts : sourceSum A ⟶ all A := Cylinder.bases (individual A)

theorem starts_mono : CategoryTheory.Mono (starts A) :=
  Cylinder.bases_mono (individual A)

def together : Cylinder.obj (degenerate A) ⟶ simplicial A.attach :=
  Cylinder.factor (standard_square A)

theorem iterated : IsPushout (Cylinder.base (degenerate A)) (chosen A)
    (together A) (transform A.inclusion) := by
  rw [← original]
  exact Cylinder.iteration (standard_square A)

def pieces : all A ⟶ simplicial A.attach := (assembled A).hom ≫ together A

theorem attached : IsPushout (starts A) (chosen A) (pieces A) (transform A.inclusion) := by
  refine (iterated A).of_iso' (Iso.refl _) (assembled A) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.id_comp]
    exact (Cylinder.base_eq (individual A) (cellwise A)).symm
  · rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
  · rw [Iso.refl_hom,Category.comp_id]
    rfl
  rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]

theorem gluing {F : Full C} (k : Fibrant F) :
    FibrantSquare (pre (pieces A) F) (pre (transform A.inclusion) F)
      (pre (starts A) F) (pre (chosen A) F) :=
  fibrant_square (attached A) (starts_mono A) k

end Cylinders
end
end WeakUnits.Geometry.Sites
