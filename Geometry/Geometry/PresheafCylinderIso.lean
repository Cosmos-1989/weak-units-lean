module
public import Geometry.MarkedPushoutSquare

@[expose] public section

/-! # The standard simplicial interval in the marking construction -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

open MonoidalCategory
variable (F : Full C)

abbrev interval (G : Full C) := tensor G Δ[1]

def endpoint (i : Fin 2) : F ⟶ interval F where
  app x :=
    { app _ := ↾fun u => (u,Small.encode (const i _))
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro
        rfl }
  naturality := by
    intro x y f
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

def standard (P : Pre C) :
    simplicial (P.tensor (Pasting.simplex 1)) ≅ interval (simplicial P) where
  hom := {
    app x := {
      app _ := ↾fun u => (u.1,Small.encode u.2)
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
    naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  inv := {
    app x := {
      app _ := ↾fun u => (u.1,Small.decode u.2)
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
    naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  inv_hom_id := by
    apply NatTrans.ext
    funext x
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro u
    exact Prod.ext rfl (Small.encode_decode (n := 1) (k := k.unop.len) u.2)

theorem at_end (i : Fin 2) :
    transform (endMap A i) ≫ (standard (upper A)).hom = endpoint (simplicial (upper A)) i :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def varying {F G : Full C} (e : F ≅ G) : interval F ≅ interval G where
  hom := tensorMap e.hom (𝟙 _)
  inv := tensorMap e.inv (𝟙 _)
  hom_inv_id := by
    ext x : 2
    change (e.hom.app x ⊗ₘ 𝟙 _) ≫ (e.inv.app x ⊗ₘ 𝟙 _) = 𝟙 _
    rw [tensorHom_comp_tensorHom,← NatTrans.comp_app,e.hom_inv_id,
      NatTrans.id_app,Category.id_comp,tensorHom_id,id_whiskerRight]
  inv_hom_id := by
    ext x : 2
    change (e.inv.app x ⊗ₘ 𝟙 _) ≫ (e.hom.app x ⊗ₘ 𝟙 _) = 𝟙 _
    rw [tensorHom_comp_tensorHom,← NatTrans.comp_app,e.inv_hom_id,
      NatTrans.id_app,Category.id_comp,tensorHom_id,id_whiskerRight]

theorem natural {F G : Full C} (e : F ≅ G) (i : Fin 2) :
    endpoint F i ≫ (varying e).hom = e.hom ≫ endpoint G i :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Cylinders
end
end WeakUnits.Geometry.Sites
