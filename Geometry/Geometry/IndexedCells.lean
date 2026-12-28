module
public import Geometry.PushoutPresheaves
public import WeakUnits.MarkingPushout

@[expose] public section

/-! # A coproduct of representable presheaves with varying shapes -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

variable {I : Type} (z : I → C.Obj) {F : Full C}

def bundle : SetPre C where
  obj x := Σ i, C.hom x (z i)
  res f u := ⟨u.1,C.mul f u.2⟩
  ident u := congrArg (Sigma.mk u.1) (C.left _)
  comp f g u := congrArg (Sigma.mk u.1) (C.assoc f g u.2).symm

def cell (i : I) : NatMap (yo (z i)) (bundle z) :=
  ⟨fun f => ⟨i,f⟩,fun _ _ => rfl⟩

def cells (i : I) : Full C := simplicial (yo (z i)).const

def bundleCofan : Cofan (cells z) :=
  Cofan.mk (simplicial (bundle z).const) (fun i => transform (cell z i).const)

def extend (u : ∀ i, Transform (yo (z i)).const T) :
    Transform (bundle z).const T where
  val x := ⟨fun f => ((u f.1).val x).app f.2,fun g f => ((u f.1).val x).natural g f.2⟩
  natural g f := (u f.1).natural g f.2

def desc (u : ∀ i, cells z i ⟶ F) : simplicial (bundle z).const ⟶ F :=
  maps _ F (extend z (T := read F) (fun i => readMap (u i)))

theorem project (u : ∀ i, cells z i ⟶ F) (i : I) :
    (bundleCofan z).inj i ≫ desc z u = u i := by
  apply read_injective
  exact Transform.ext fun _ _ _ => rfl

theorem unique (u : ∀ i, cells z i ⟶ F) (l : simplicial (bundle z).const ⟶ F)
    (p : ∀ i, (bundleCofan z).inj i ≫ l = u i) : l = desc z u := by
  apply read_injective
  exact Transform.ext fun x m t => congrArg (fun q : cells z t.1 ⟶ F =>
    ((readMap q).val x).app (m := m) t.2) (p t.1)

def coproduct : IsColimit (bundleCofan z) :=
  Cofan.IsColimit.mk _ (fun t => desc z t.inj) (fun t => project z t.inj)
    (fun t => unique z t.inj)

def bundleIso : simplicial (bundle z).const ≅ ∐ cells z :=
  (coproduct z).coconePointUniqueUpToIso (coproductIsCoproduct _)

theorem injection (i : I) :
    transform (cell z i).const ≫ (bundleIso z).hom = Sigma.ι (cells z) i :=
  (coproduct z).comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) ⟨i⟩

end Cylinders
end
end WeakUnits.Geometry.Sites
