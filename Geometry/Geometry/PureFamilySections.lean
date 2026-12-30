module
public import Geometry.PureFamilyCylinders

@[expose] public section

/-! # Both natural sections and the cylinder retraction -/
namespace WeakUnits.Geometry.Sites.PureAmbient.Families
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {J : Type} [Category.{0} J]
    {A B Z : J ⥤ PositiveDiagram W}
theorem saturated (J : Type) [Category.{0} J] (W : Wide I) :
    Relative.Saturated (family J W) :=
  fun _ h x => PureAmbient.saturated W _ (h.map (point W x))

def front (f : A ⟶ B) : A ⟶ cylinder f where
  app x := positiveSource _ _ (readPositiveMap (f.app x)).front
  naturality _ _ _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def back (f : A ⟶ B) : B ⟶ cylinder f where
  app x := positiveSource _ _ (readPositiveMap (f.app x)).back
  naturality _ _ _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def retract (f : A ⟶ B) : cylinder f ⟶ B where
  app x := positiveMap (readPositiveMap (f.app x)).retract ≫ (recoverPositive _).hom
  naturality _ _ a := (positiveHom _ _).symm.injective (Mor.tube_project _ _ (square f a))

theorem front_retract (f : A ⟶ B) : front f ≫ retract f = f :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

theorem back_retract (f : A ⟶ B) : back f ≫ retract f = 𝟙 B :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

theorem mono_front (f : A ⟶ B) : Mono (front f) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro x
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro t
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  exact (mono_iff_injective _).mpr ((readPositiveMap (f.app x)).front_mono t.unop n.unop.len)

end
end WeakUnits.Geometry.Sites.PureAmbient.Families
