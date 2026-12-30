module
public import Geometry.FreeWeightFiltrations
public import Geometry.StrictChartShapes

@[expose] public section

/-! # Strict functors as coordinates for all three ordinary pairs -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal Sites.PresentationColimits.Weighted
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

def pathCharts (a : (Globes.cells 3 1).obj P.L) :
    IsoCat (All P (P.path a)) (Paths.All P.partitions (P.edge a)) :=
  over P (P.path a) (P.enter_path a) (Paths.includeAll P.partitions (P.edge a))

theorem path_shape (a : (Globes.cells 3 1).obj P.L) (p : All P (P.path a)) :
    p.shape = (Ambient.inc 2).obj ((Ambient.inc 1).obj ((pathCharts P a).functor.obj p).data.shape) := by
  apply Ambient.injective 3
  exact (over_shape P (P.path a) (P.enter_path a) (Paths.includeAll P.partitions (P.edge a)) p).symm

def wordIndex (a : (Globes.cells 3 1).obj P.L) :=
  (pathCharts P a).trans (pathCoordinates P.partitions (P.edge a))

def planeIndex (a : (Globes.cells 3 2).obj P.H) :=
  (PlaneCuts.charts P a).trans (planeCoordinates P.partitions (P.box a))

def volumeIndex (a : (Globes.cells 3 3).obj P.T) :=
  (VolumeCuts.charts P a).trans (volumeCoordinates P.partitions (P.cube a))

theorem word_source (a : (Globes.cells 3 1).obj P.L) (p : All P (P.path a)) :
    p.shape = (Ambient.inc 2).obj ((Ambient.inc 1).obj ((domains (wordIndex P a)).obj p)) :=
  path_shape P a p

theorem plane_source (a : (Globes.cells 3 2).obj P.H) (p : All P (P.planeArrow a)) :
    p.shape = (Ambient.inc 2).obj ((domains (planeIndex P a)).obj p) := PlaneCuts.shape P a p

theorem volume_source (a : (Globes.cells 3 3).obj P.T) (p : All P (P.volume a)) :
    p.shape = (domains (volumeIndex P a)).obj p := VolumeCuts.shape P a p

end
end WeakUnits.Geometry.Subdivision.StrictComputad
