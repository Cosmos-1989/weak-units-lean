module
public import Geometry.CylinderProjection
public import Geometry.CylinderIteration
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

@[expose] public section

/-! # Functoriality of the cylinder of a presheaf map -/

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
variable {F' G' : Full C} {f} {g : F' ⟶ G'} {i : F ⟶ F'} {j : G ⟶ G'}
    (p : i ≫ g = f ≫ j)

def timesInterval (C : Theta.Cat) : Full C ⥤ Full C :=
  (Functor.whiskeringRight (Shape C)ᵒᵖ SSet.{0} SSet.{0}).obj (tensorRight Δ[1])

abbrev alongMap (i : F ⟶ F') : interval F ⟶ interval F' := (timesInterval C).map i

theorem endpoint_natural (i : F ⟶ F') (a : Fin 2) :
    endpoint F a ≫ alongMap i = i ≫ endpoint F' a :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem forget_natural (i : F ⟶ F') :
    alongMap i ≫ forget F' = forget F ≫ i :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def map (p : i ≫ g = f ≫ j) : obj f ⟶ obj g :=
  (square f).desc (alongMap i ≫ side g) (j ≫ cap g) (by
    rw [← Category.assoc,endpoint_natural,Category.assoc,(square g).w,
      ← Category.assoc,p,Category.assoc])

theorem map_side : side f ≫ map p = alongMap i ≫ side g :=
  (square f).inl_desc _ _ _

theorem map_cap : cap f ≫ map p = j ≫ cap g :=
  (square f).inr_desc _ _ _

theorem map_base : base f ≫ map p = i ≫ base g := by
  unfold base
  rw [Category.assoc,map_side,← Category.assoc,endpoint_natural,Category.assoc]

theorem map_project : map p ≫ project g = project f ≫ j := by
  apply (square f).hom_ext
  · rw [← Category.assoc,map_side,Category.assoc,along,← Category.assoc,
      forget_natural,Category.assoc,p,← Category.assoc,← along,Category.assoc]
  rw [← Category.assoc,map_cap,Category.assoc,section_cap,← Category.assoc,section_cap,
    Category.comp_id,Category.id_comp]

end Cylinder
end Cylinders
end
end WeakUnits.Geometry.Sites
