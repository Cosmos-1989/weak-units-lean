module
public import Geometry.IteratedClassFunctor

@[expose] public section

/-! # Morphisms in the ordinary truncation are precisely the classes of objects of the hom pullback -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
def arrows (X : L.Stage) (x y : L.ordinary X) :
    L.classes.obj (L.hom X x y) ≃ (x ⟶ y) :=
  (L.classIso.app (OrdinaryShadow.hom (L.encode.obj X) x y)).toEquiv.trans
    (OrdinaryShadow.identify (L.encode.obj X) x y)

theorem on_arrows (f : X ⟶ Y) (x y : L.ordinary X) (a : L.classes.obj (L.hom X x y)) :
    L.arrows Y _ _ (L.classes.map (L.homMap f x y) a) =
      (L.truncation f).map (L.arrows X x y a) := by
  have h := L.classIso.hom.naturality (OrdinaryShadow.onHom (L.encode.map f) x y)
  have k := ConcreteCategory.congr_hom h a
  exact (congrArg (OrdinaryShadow.identify (L.encode.obj Y) _ _) k).trans
    (OrdinaryShadow.naturality (L.encode.map f) x y _)

theorem equivalence (f : X ⟶ Y) (w : L.equivalent f) :
    (L.truncation f).IsEquivalence :=
  OrdinaryShadow.equivalence_on_classes (L.encode.map f) ((L.detection f).mpr w)

theorem all_classes (f : X ⟶ Y) (w : L.equivalent f) (x y : L.ordinary X) :
    Function.Bijective (L.classes.map (L.homMap f x y)) :=
  (isIso_iff_bijective _).mp (L.inverts _ (w.2 x y))

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
