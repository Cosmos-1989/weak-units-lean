module
public import Geometry.MappingCylinderMaps
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section

/-! # The product with the interval commutes with indexed coproducts -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Cylinder

variable {I : Type} {F G : I → Full C} {H : Full C}
    (f : ∀ i, F i ⟶ G i) {g : ∐ F ⟶ ∐ G}
    (p : ∀ i, Sigma.ι F i ≫ g = f i ≫ Sigma.ι G i)

open MonoidalCategory

def intervals (F : I → Full C) : Cofan (fun i => interval (F i)) :=
  Cofan.mk (interval (∐ F)) (fun i => alongMap (Sigma.ι F i))

def intervalSum (F : I → Full C) : IsColimit (intervals F) := by
  let P := timesInterval C
  have : PreservesColimit (Discrete.functor F) P := by
    unfold P timesInterval
    infer_instance
  exact isColimitCofanMkObjOfIsColimit P F (Sigma.ι F) (coproductIsCoproduct F)

theorem interval_ext {u v : interval (∐ F) ⟶ H}
    (h : ∀ i, alongMap (Sigma.ι F i) ≫ u = alongMap (Sigma.ι F i) ≫ v) :
    u = v := Cofan.IsColimit.hom_ext (intervalSum F) _ _ h

def intervalDesc (u : ∀ i, interval (F i) ⟶ H) : interval (∐ F) ⟶ H :=
  Cofan.IsColimit.desc (intervalSum F) u

theorem interval_fac (u : ∀ i, interval (F i) ⟶ H) (i : I) :
    alongMap (Sigma.ι F i) ≫ intervalDesc u = u i :=
  Cofan.IsColimit.fac (intervalSum F) u i

def inclusionsOf (i : I) : obj (f i) ⟶ obj g := map (p i)

def onParts (u : ∀ i, obj (f i) ⟶ H) : interval (∐ F) ⟶ H :=
  intervalDesc (fun i => side (f i) ≫ u i)

def onCaps (u : ∀ i, obj (f i) ⟶ H) : ∐ G ⟶ H :=
  Sigma.desc (fun i => cap (f i) ≫ u i)

variable (u : ∀ i, obj (f i) ⟶ H)

include p in
theorem junction : endpoint (∐ F) 1 ≫ onParts f u = g ≫ onCaps f u := by
  apply Sigma.hom_ext
  intro i
  unfold onParts onCaps
  rw [← Category.assoc,← endpoint_natural,Category.assoc,interval_fac,← Category.assoc,
    (square (f i)).w,Category.assoc,← Category.assoc (Sigma.ι F i),p,Category.assoc,
    Sigma.ι_comp_desc]

end Cylinder
end Cylinders
end
end WeakUnits.Geometry.Sites
