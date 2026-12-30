module
public import Geometry.CylinderDetection
public import WeakUnits.LambdaNaturality

@[expose] public section

/-! # Completing the chosen mapping-cylinder pushout on full marked presheaves -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
variable {n : ℕ} {X Y Z : Pre (theta n)} {A : Marks (globes n) X}
    {D : Marks (globes n) Y} {E : Marks (globes n) Z}

abbrev resolve (A : Marks (globes n) X) :=
  (Presented.completeTheta n).replacement.obj (Change.source A)

def display (A : Marks (globes n) X) :
    resolve A ≅ simplicial (Realization.Completion.obj A.attach) :=
  (Presented.completeTheta n).replacement.mapIso (presentation A)

def arrow (f : Marks.Hom A D) : resolve A ⟶ resolve D :=
  (Presented.completeTheta n).replacement.map (Change.send f)

def enter (A : Marks (globes n) X) : simplicial X ⟶ resolve A :=
  pushout.inl _ _ ≫ (Presented.completeTheta n).unit.app (Change.source A)

theorem full (A : Marks (globes n) X) : Complete (resolve A) :=
  (Presented.completeTheta n).replaced _

theorem inserted (A : Marks (globes n) X) :
    enter A ≫ (display A).hom =
      transform A.inclusion ≫ transform (Realization.Completion.unit A.attach) := by
  have t := ((Presented.completeTheta n).unit.naturality (presentation A).hom).symm
  unfold enter display
  erw [Category.assoc,Functor.mapIso_hom,t,Functor.id_map]
  erw [← Category.assoc,along_original]
  rfl

theorem on_arrow (f : Marks.Hom A D) :
    arrow f ≫ (display D).hom =
      (display A).hom ≫ transform (Realization.Completion.map f.push) := by
  let L := (Presented.completeTheta n).replacement
  have h := congrArg L.map (Change.natural f)
  erw [Functor.map_comp,Functor.map_comp] at h
  exact h

theorem along (f : Marks.Hom A D) :
    enter A ≫ arrow f = transform f.map ≫ enter D := by
  let U := (Presented.completeTheta n).unit
  have h : Change.send f ≫ U.app (Change.source D) =
      U.app (Change.source A) ≫ arrow f := U.naturality (Change.send f)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun g => pushout.inl (chosen A) (starts A) ≫ g) h.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ U.app (Change.source D)) (Change.along_old f)).trans
          (Category.assoc _ _ _))))

theorem identity (A : Marks (globes n) X) : arrow (Marks.Hom.identity A) = 𝟙 _ := by
  unfold arrow
  rw [Change.identity]
  exact (Presented.completeTheta n).replacement.map_id _

theorem compose (f : Marks.Hom A D) (g : Marks.Hom D E) : arrow (f.seq g) = arrow f ≫ arrow g := by
  rw [arrow,Change.compose,Functor.map_comp]
  rfl

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
