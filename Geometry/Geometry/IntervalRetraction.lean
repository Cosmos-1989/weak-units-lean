module
public import Geometry.CylinderMonomorphism

@[expose] public section

/-! # The projection away from the standard interval is an objectwise equivalence -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Cylinder
variable {F G H : Full C} (f : F ⟶ G)

open MonoidalCategory
open Pasting.Track (maximum max_zero max_one)

def forget (F : Full C) : interval F ⟶ F where
  app _ :=
    { app _ := ↾fun u => u.1
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem round (F : Full C) (i : Fin 2) : endpoint F i ≫ forget F = 𝟙 F :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def slide (F : Full C) (x : (Shape C)ᵒᵖ) :
    Pasting.Homotopy (Pasting.identity _) ((extract ((forget F).app x)).thenMap
      (extract ((endpoint F 1).app x))) where
  run {n} u t := (u.1,Small.encode (maximum (Small.decode (n := 1) (k := n) u.2) t))
  natural _ _ _ := rfl
  start := by
    intro n u
    refine Prod.ext rfl ?_
    exact (congrArg Small.encode (max_zero (Small.decode (n := 1) (k := n) u.2))).trans
      (Small.encode_decode _)
  finish := by
    intro n u
    exact Prod.ext rfl (congrArg Small.encode (max_one (Small.decode (n := 1) (k := n) u.2)))

theorem projects (F : Full C) : pointwise C (forget F) := by
  intro x
  apply (Small.weak_iff _).mpr
  exact Pasting.KanTest.of_equiv
    ⟨extract ((endpoint F 1).app x),.symm (.step (slide F x)),.refl _⟩

theorem trivial (F : Full C) : pointwise C (𝟙 F) := by
  intro x
  exact (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv ⟨Pasting.identity _,.refl _,.refl _⟩)

end Cylinder
end Cylinders
end
end WeakUnits.Geometry.Sites
