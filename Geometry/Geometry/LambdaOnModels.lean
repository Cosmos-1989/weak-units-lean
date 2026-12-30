module
public import Geometry.LabelSquares
public import Geometry.CylinderAsFunctor

@[expose] public section

/-! # Marking all equivalences as a relative endofunctor of truncated theta models -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
open Ordinary (Relative RelFun Zigzag)
open ObjectProperty (homMk)
open GlobularCylinder (forward)
variable {n : ℕ} {X Y : (thetaModels n).Obj}

def model (X : (thetaModels n).Obj) : (thetaModels n).Obj :=
  ⟨obj X.obj, full (allMarks X.obj), (preserves_top X.property.1).mpr X.property.2⟩

theorem detects (f : (thetaModels n).Hom X Y) :
    pointwise _ f.hom ↔ pointwise _ (onMap f.hom) :=
  Labels.square X.property.1.1 Y.property.1.1
    (model X).property.1.1 (model Y).property.1.1
    (local_unit _ X.property.1) (local_unit _ Y.property.1) (natural f.hom).symm

def relativeFunctor (n : ℕ) : RelFun (thetaModels n) (thetaModels n) where
  obj := model
  map f := homMk (onMap f.hom)
  one X := congrArg homMk ((lambda n).map_id X.obj)
  mul f g := congrArg homMk ((lambda n).map_comp f.hom g.hom)
  weak f h := (detects f).mp h

def comparison (n : ℕ) :
    Ordinary.Change (RelFun.identity (thetaModels n)) (relativeFunctor n) where
  val X := homMk (unit X.obj)
  weak X := local_unit _ X.property.1
  natural f := congrArg homMk (natural f.hom).symm

theorem reflects (n : ℕ) : Tamsamani.DetectsWeak (relativeFunctor n) :=
  fun f => (detects f).symm

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
