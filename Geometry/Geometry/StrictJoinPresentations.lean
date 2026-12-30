module
public import Geometry.JoinedPresentations

@[expose] public section

/-! # The punctured total category and the join functors of Lemma 4.2 -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal
noncomputable section
variable (P : Globes.Internal.Computad)

namespace PlaneCuts
variable (a : (Globes.cells 3 2).obj P.H)

theorem presented (h : ¬ Globes.Internal.Old 2 P.m a) : PresentedJoin (toJoin P a h) :=
  present_join (properCharts P a)
    (Planes.join_form P.partitions (P.box a) ((P.genuine_plane a).mpr h))
    (Planes.identifyProper P.partitions (P.box a) ((P.genuine_plane a).mpr h)).symm
    (identifyProper P a).symm

end PlaneCuts

namespace VolumeCuts
variable (a : (Globes.cells 3 3).obj P.T)

theorem presented (h : ¬ Globes.Internal.Old 3 P.k a) : PresentedJoin (toJoin P a h) :=
  present_join (properCharts P a)
    (Volumes.join_form P.partitions (P.cube a) ((P.genuine_volume a).mpr h))
    (Volumes.identifyProper P.partitions (P.cube a) ((P.genuine_volume a).mpr h)).symm
    (identifyProper P a).symm

end VolumeCuts

end
end WeakUnits.Geometry.Subdivision.StrictComputad
