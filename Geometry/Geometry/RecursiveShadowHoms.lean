module
public import Geometry.RecursiveObjectClasses

@[expose] public section

/-! # Ordinary arrows are classes of objects of the categorical hom pullback -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace OrdinaryShadow
open Spine Ends
variable {X Y : Models (n+1)} (f : X ⟶ Y)

def hom (X : Models (n+1)) (x y : shadow X) : Models n :=
  piece (inner X.property) (pair (expand X.obj) x.val y.val)

def identify (X : Models (n+1)) (x y : shadow X) :
    (classes n).obj (hom X x y) ≃ (x ⟶ y) :=
  let t := pair (expand X.obj) x.val y.val
  (recoverClasses _ ((inner X.property).atTuple t)).trans
    (Equiv.ofBijective _ (homClass_bijective (inner X.property).planar x.val y.val))

def inclusion (X : Models (n+1)) (x y : shadow X) :
    hom X x y ⟶ Ends.row (inner X.property) 1 :=
  includePiece (inner X.property) _

theorem at_image (x y : shadow X) :
    piece (inner Y.property) (image f.hom (pair (expand X.obj) x.val y.val)) =
      hom Y ((action f).obj x) ((action f).obj y) :=
  congrArg (piece (inner Y.property)) (pair_nat (expandMap f.hom) x.val y.val)

theorem square (x y : shadow X) :
    (inclusion X x y ≫ (transform (inner X.property) (inner Y.property) f.hom).app
      (op ⦋1⦌)) ≫ endpoints (inner Y.property) 1 =
    erase (hom X x y) ≫ named (inner Y.property)
      (pair (expand Y.obj) ((action f).obj x).val ((action f).obj y).val) := by
  have e := compatible (inner X.property) (pair (expand X.obj) x.val y.val)
    (inner Y.property) f.hom
  exact e.trans (congrArg (fun t => erase (hom X x y) ≫ named (inner Y.property) t)
    (pair_nat (expandMap f.hom) x.val y.val))

def onHom (x y : shadow X) :
    hom X x y ⟶ hom Y ((action f).obj x) ((action f).obj y) :=
  (Ends.pullback (inner Y.property) (pair (expand Y.obj)
    ((action f).obj x).val ((action f).obj y).val)).lift _ _ (square f x y)

theorem onHom_fst (x y : shadow X) :
    onHom f x y ≫ inclusion Y ((action f).obj x) ((action f).obj y) =
      inclusion X x y ≫ (transform (inner X.property) (inner Y.property) f.hom).app
        (op ⦋1⦌) := (Ends.pullback _ _).lift_fst _ _ _

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
