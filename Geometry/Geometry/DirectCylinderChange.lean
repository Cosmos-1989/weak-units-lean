module
public import Geometry.DirectCylinderFunctor
public import WeakUnits.LabelledChange

@[expose] public section

/-! # A strict natural change of labelled realization -/

namespace WeakUnits.Geometry.Localization.Wreath.Cylinders
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Change)
open Theta Theta.Site Theta.Positive
open Theta.Direct (spaces space_laws space_ids backward)
open WeakUnits.Cells WeakUnits.Cells.Algebraic WeakUnits.Cells.Native
open Sites.MarkedCompletion
open scoped WeakUnits.Geometry.Strings

private theorem flip {C : Type*} [Category C] {a b c d : C}
    (x : a ≅ b) (y : c ≅ d) (u : a ⟶ c) (v : b ⟶ d)
    (h : u ≫ y.hom = x.hom ≫ v) : v ≫ y.inv = x.inv ≫ u := by
  apply (cancel_mono y.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- Invert the cylinder comparison before reading the presheaf.
This fixes the action on every marked nerve and every strict map. -/
theorem invert_natural {A B : source.Obj} (f : source.Hom A B) :
    Sites.transform (FourNerve.action f.property) ≫ (iso (FourNerve.marks B.val)).inv =
      (iso (FourNerve.marks A.val)).inv ≫ send (FourNerve.marked f.property) :=
  flip _ _ _ _ (Sites.MarkedCompletion.natural (FourNerve.marked f.property))

def toCylinders : Change Direct.forward functor where
  val A := Sites.readMap (iso (FourNerve.marks A.val)).inv
  weak A := (Direct.weak_iff (X := Direct.forward.obj A) (Y := functor.obj A) _).mpr
    (point_iso (iso (FourNerve.marks A.val)).symm)
  natural f := congrArg Sites.readMap (invert_natural f)

def fromCylinders : Change functor Direct.forward where
  val A := Sites.readMap (iso (FourNerve.marks A.val)).hom
  weak A := (Direct.weak_iff (X := functor.obj A) (Y := Direct.forward.obj A) _).mpr
    (point_iso (iso (FourNerve.marks A.val)))
  natural f := congrArg Sites.readMap (Sites.MarkedCompletion.natural (FourNerve.marked f.property))

theorem left (A : source.Obj) :
    (toCylinders.val A).thenMap (fromCylinders.val A) = Transform.id _ :=
  congrArg Sites.readMap (iso (FourNerve.marks A.val)).inv_hom_id

theorem right (A : source.Obj) :
    (fromCylinders.val A).thenMap (toCylinders.val A) = Transform.id _ :=
  congrArg Sites.readMap (iso (FourNerve.marks A.val)).hom_inv_id

end
end WeakUnits.Geometry.Localization.Wreath.Cylinders
