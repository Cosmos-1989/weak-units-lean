module
public import Geometry.LambdaOnModels

@[expose] public section

/-! # Relative diagrams with objectwise comparison maps admit a strict common target -/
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
open Cells.Native
universe u v
variable {I : Ordinary.Relative.{u,v}} (A : RelFun I (Globular.source n))
  (B : RelFun I (thetaModels n))

abbrev positiveDiagram :=
  Categories.functor A.toFun ⋙ GlobularCylinder.nerve n

def presheaves : Categories.Base I ⥤ Full (theta n) where
  obj i := (B.obj i.val).obj
  map f := (B.map f).hom
  map_id i := congrArg (fun p => p.hom) (B.one i.val)
  map_comp f g := congrArg (fun p => p.hom) (B.mul f g)

abbrev Labelling := Labels (positiveDiagram A) (presheaves B)

def targetLeg : Ordinary.Change B (B.follow (relativeFunctor n)) where
  val i := (comparison n).val (B.obj i)
  weak i := (comparison n).weak (B.obj i)
  natural f := (comparison n).natural (B.map f)

variable {A B} (p : Labelling A B)

def sourceLeg (w : p.Universal) :
    Ordinary.Change (A.follow (GlobularCylinder.forward n)) (B.follow (relativeFunctor n)) where
  val i := homMk (p.induced.app ⟨i⟩)
  weak i := p.test.mp w ⟨i⟩
  natural {i j} f := congrArg homMk (p.induced.naturality (X := ⟨i⟩) (Y := ⟨j⟩) f)

theorem relative_zigzag (w : p.Universal) : Ordinary.Zigzag (A.follow (GlobularCylinder.forward n)) B :=
  .join (.step (sourceLeg p w)) (.rev (.step (targetLeg B)))

theorem weak_iff (w : p.Universal) {i j : I.Obj} (f : I.Hom i j) :
    (Globular.source n).weak (A.map f) ↔ (thetaModels n).weak (B.map f) :=
  ((GlobularCylinder.detects n) (A.map f)).symm.trans
    (p.detects w (i := ⟨i⟩) (j := ⟨j⟩) f)

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
