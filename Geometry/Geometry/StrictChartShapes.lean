module
public import Geometry.StrictChartRestriction
public import WeakUnits.StrictBaseShapes

@[expose] public section

/-! # Dimensions two and three in the common category of strict charts -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

namespace PlaneCuts
variable (a : (Globes.cells 3 2).obj P.H)

def charts : IsoCat (All P (P.planeArrow a)) (Planes.All P.partitions (P.box a)) :=
  over P (P.planeArrow a) (P.enter_plane a) (Planes.includeAll P.partitions (P.box a))

theorem shape (p : All P (P.planeArrow a)) :
    p.shape = (Ambient.inc 2).obj ((charts P a).functor.obj p).data.shape := by
  apply Ambient.injective 3
  exact (over_shape P (P.planeArrow a) (P.enter_plane a) (Planes.includeAll P.partitions (P.box a)) p).symm.trans
    (P.plane_shape _ _)

def base : ObjectProperty (All P (P.planeArrow a)) :=
  fun p => Globes.Internal.Computad.PlaneBase p.shape

def puncturedBase : ObjectProperty (All P (P.planeArrow a)) :=
  fun p => base P a p ∧ ¬ (Support.thetaSystem 3).globe p.shape

theorem isBase (p : All P (P.planeArrow a)) :
    base P a p ↔ ((charts P a).functor.obj p).data.IsBase := by
  change Globes.Internal.Computad.PlaneBase p.shape ↔ _
  rw [shape P a p]
  exact Globes.Internal.Computad.plane_base _

theorem proper (p : All P (P.planeArrow a)) :
    ¬ (Support.thetaSystem 3).globe p.shape ↔ ((charts P a).functor.obj p).data.Proper := by
  rw [shape P a p]
  exact not_congr (Reduction.included_globe 2 _)

abbrev Base := (base P a).FullSubcategory
abbrev PuncturedBase := (puncturedBase P a).FullSubcategory

def identify : IsoCat (Base P a) (Planes.Base P.partitions (P.box a)) :=
  selected (charts P a) _ _ (isBase P a)

def identifyProper : IsoCat (PuncturedBase P a) (Planes.PuncturedBase P.partitions (P.box a)) :=
  selected (charts P a) _ _ (fun p => and_congr (isBase P a p) (proper P a p))

def properCharts : IsoCat (Proper P (P.planeArrow a)) (Planes.Proper P.partitions (P.box a)) :=
  selected (charts P a) _ _ (proper P a)

end PlaneCuts

namespace VolumeCuts
variable (a : (Globes.cells 3 3).obj P.T)

def charts : IsoCat (All P (P.volume a)) (Volumes.All P.partitions (P.cube a)) :=
  over P (P.volume a) (P.enter_volume a) (Volumes.includeAll P.partitions (P.cube a))

theorem shape (p : All P (P.volume a)) :
    p.shape = ((charts P a).functor.obj p).data.shape := by
  apply Ambient.injective 3
  exact (over_shape P (P.volume a) (P.enter_volume a) (Volumes.includeAll P.partitions (P.cube a)) p).symm.trans
    (P.volume_shape _ _)

def base : ObjectProperty (All P (P.volume a)) :=
  fun p => Globes.Internal.Computad.VolumeBase p.shape

def puncturedBase : ObjectProperty (All P (P.volume a)) :=
  fun p => base P a p ∧ ¬ (Support.thetaSystem 3).globe p.shape

theorem isBase (p : All P (P.volume a)) :
    base P a p ↔ ((charts P a).functor.obj p).data.IsBase := by
  change Globes.Internal.Computad.VolumeBase p.shape ↔ _
  rw [shape P a p]
  exact Globes.Internal.Computad.volume_base _

theorem proper (p : All P (P.volume a)) :
    ¬ (Support.thetaSystem 3).globe p.shape ↔ ((charts P a).functor.obj p).data.Proper := by
  rw [shape P a p]
  rfl

abbrev Base := (base P a).FullSubcategory
abbrev PuncturedBase := (puncturedBase P a).FullSubcategory

def identify : IsoCat (Base P a) (Volumes.Base P.partitions (P.cube a)) :=
  selected (charts P a) _ _ (isBase P a)

def identifyProper : IsoCat (PuncturedBase P a) (Volumes.PuncturedBase P.partitions (P.cube a)) :=
  selected (charts P a) _ _ (fun p => and_congr (isBase P a p) (proper P a p))

def properCharts : IsoCat (Proper P (P.volume a)) (Volumes.Proper P.partitions (P.cube a)) :=
  selected (charts P a) _ _ (proper P a)

end VolumeCuts

end
end WeakUnits.Geometry.Subdivision.StrictComputad
