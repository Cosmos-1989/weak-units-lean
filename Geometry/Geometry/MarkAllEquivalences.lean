module
public import Geometry.CompleteFullMarks

@[expose] public section

/-! # The endofunctor marking all equivalences and the unit to its completed cylinder -/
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

abbrev allMarks (X : Full (theta n)) := Outer.GlobeInverse.marks (read X)
abbrev obj (X : Full (theta n)) := resolve (allMarks X)

def onMap {X Y : Full (theta n)} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  arrow (Outer.GlobeInverse.lift (readMap f))

def lambda (n : ℕ) : Full (theta n) ⥤ Full (theta n) where
  obj X := obj X
  map f := onMap f
  map_id X := identity (allMarks X)
  map_comp f g :=
    compose (Outer.GlobeInverse.lift (readMap f)) (Outer.GlobeInverse.lift (readMap g))

def unit (X : Full (theta n)) : X ⟶ obj X :=
  (recover X).inv ≫ enter (allMarks X)

theorem natural {X Y : Full (theta n)} (f : X ⟶ Y) :
    unit X ≫ onMap f = f ≫ unit Y := by
  have e : (recover X).inv ≫ transform (readMap f) = f ≫ (recover Y).inv :=
    read_injective rfl
  have t : enter (allMarks X) ≫ onMap f = transform (readMap f) ≫ enter (allMarks Y) :=
    along (Outer.GlobeInverse.lift (readMap f))
  rw [unit,Category.assoc,t,← Category.assoc,e,Category.assoc]
  rfl

def eta (n : ℕ) : 𝟭 (Full (theta n)) ⟶ lambda n where
  app X := unit X
  naturality _ _ f := (natural f).symm

theorem read_unit (X : Full (theta n)) :
    (readMap (unit X)).thenMap (readMap (display (allMarks X)).hom) =
      Realization.Lambda.unit (read X) := by
  have t := congrArg readMap (inserted (allMarks X))
  exact t

theorem local_unit (X : Full (theta n)) (k : Complete X) : pointwise _ (unit X) := by
  apply (pointwise_fibrant _ k.1 (full (allMarks X)).1).mpr
  intro x
  apply Pasting.HEquiv.cancel_right (point_iso (display (allMarks X)) x)
  have t := congrArg (fun f => (Transform.val f x)) (read_unit X)
  exact (congrArg Pasting.HEquiv t).mpr (Realization.Lambda.pointwise ((complete_iff X).mp k) x)

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
