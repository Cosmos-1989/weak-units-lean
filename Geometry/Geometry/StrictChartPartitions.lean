module
public import Geometry.StrictChartShapes

@[expose] public section

/-! # The slot partitions and the punctured join for internal two- and three-cells -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

namespace PlaneCuts
variable (a : (Globes.cells 3 2).obj P.H)

abbrev chains : Base P a ⥤ CategoryTheory.Cat.{0,0} :=
  (identify P a).functor ⋙ Planes.chains P.partitions (P.box a)

def forgetCuts : All P (P.planeArrow a) ⥤ Base P a :=
  (charts P a).functor ⋙ Planes.forgetCuts P.partitions (P.box a) ⋙ (identify P a).inverse

def lemma_4_1 : IsoCat (All P (P.planeArrow a)) (Grothendieck (chains P a)) :=
  reindex _ (identify P a) ((charts P a).trans (Planes.intrinsic P.partitions (P.box a)))

theorem projection :
    (lemma_4_1 P a).functor ⋙ Grothendieck.forget (chains P a) = forgetCuts P a := by
  apply over_actual
  change ((charts P a).functor ⋙ (Planes.intrinsic P.partitions (P.box a)).functor) ⋙ _ = _
  unfold forgetCuts
  rw [CategoryTheory.Functor.assoc,Planes.intrinsic_projection,
    CategoryTheory.Functor.assoc,CategoryTheory.Functor.assoc,
    (identify P a).counit_eq,CategoryTheory.Functor.comp_id]

abbrev Flags := Planes.Flags P.partitions (P.box a)

def toJoin (h : ¬ Globes.Internal.Old 2 P.m a) :
    Proper P (P.planeArrow a) ⥤ CategoryTheory.Join (Flags P a) (PuncturedBase P a) :=
  ((properCharts P a).functor ⋙ Planes.collapseToJoin P.partitions (P.box a) ((P.genuine_plane a).mpr h)) ⋙
    (joinOfIso (IsoCat.refl (Flags P a)) (identifyProper P a).symm).functor

theorem lemma_4_2 (h : ¬ Globes.Internal.Old 2 P.m a) :
    RealizesEquivalence (toJoin P a h) :=
  ((Planes.intrinsic_join P.partitions (P.box a) ((P.genuine_plane a).mpr h)).source
    (properCharts P a)).target (joinOfIso (IsoCat.refl (Flags P a)) (identifyProper P a).symm)

end PlaneCuts

namespace VolumeCuts
variable (a : (Globes.cells 3 3).obj P.T)

abbrev chains : Base P a ⥤ CategoryTheory.Cat.{0,0} :=
  (identify P a).functor ⋙ Volumes.chains P.partitions (P.cube a)

def forgetCuts : All P (P.volume a) ⥤ Base P a :=
  (charts P a).functor ⋙ Volumes.forgetCuts P.partitions (P.cube a) ⋙ (identify P a).inverse

def lemma_4_1 : IsoCat (All P (P.volume a)) (Grothendieck (chains P a)) :=
  reindex _ (identify P a) ((charts P a).trans (Volumes.intrinsic P.partitions (P.cube a)))

theorem projection :
    (lemma_4_1 P a).functor ⋙ Grothendieck.forget (chains P a) = forgetCuts P a := by
  apply over_actual
  change ((charts P a).functor ⋙ (Volumes.intrinsic P.partitions (P.cube a)).functor) ⋙ _ = _
  unfold forgetCuts
  rw [CategoryTheory.Functor.assoc,Volumes.intrinsic_projection,
    CategoryTheory.Functor.assoc,CategoryTheory.Functor.assoc,
    (identify P a).counit_eq,CategoryTheory.Functor.comp_id]

abbrev Flags := Volumes.Flags P.partitions (P.cube a)

def toJoin (h : ¬ Globes.Internal.Old 3 P.k a) :
    Proper P (P.volume a) ⥤ CategoryTheory.Join (Flags P a) (PuncturedBase P a) :=
  ((properCharts P a).functor ⋙ Volumes.collapseToJoin P.partitions (P.cube a) ((P.genuine_volume a).mpr h)) ⋙
    (joinOfIso (IsoCat.refl (Flags P a)) (identifyProper P a).symm).functor

theorem lemma_4_2 (h : ¬ Globes.Internal.Old 3 P.k a) :
    RealizesEquivalence (toJoin P a h) :=
  ((Volumes.intrinsic_join P.partitions (P.cube a) ((P.genuine_volume a).mpr h)).source
    (properCharts P a)).target (joinOfIso (IsoCat.refl (Flags P a)) (identifyProper P a).symm)

end VolumeCuts

end
end WeakUnits.Geometry.Subdivision.StrictComputad
