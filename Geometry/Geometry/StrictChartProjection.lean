module
public import Geometry.StrictChartPartitions

@[expose] public section

/-! # Collapsing top strings is right adjoint to inclusion of the base charts -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

section
variable {A B C D : Type} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] [SmallCategory D]
    (e : IsoCat A B) (i : IsoCat C D) (u : C ⥤ A) (v : D ⥤ B) (F : B ⥤ D)

def transferRight (compat : i.functor ⋙ v = u ⋙ e.functor) (a : v ⊣ F) :
    u ⊣ e.functor ⋙ F ⋙ i.inverse := by
  have k : (i.functor ⋙ v) ⋙ e.inverse = u := by
    rw [compat,CategoryTheory.Functor.assoc,← e.unit_eq,CategoryTheory.Functor.comp_id]
  rw [← k]
  exact (i.toEquivalence.toAdjunction.comp a).comp e.symm.toEquivalence.toAdjunction

theorem transferRetract (compat : i.functor ⋙ v = u ⋙ e.functor) (a : v ⋙ F = 𝟭 D) :
    u ⋙ e.functor ⋙ F ⋙ i.inverse = 𝟭 C := by
  rw [← CategoryTheory.Functor.assoc,← compat,CategoryTheory.Functor.assoc,
    ← CategoryTheory.Functor.assoc v,a,CategoryTheory.Functor.id_comp,← i.unit_eq]

end

namespace PlaneCuts
variable (a : (Globes.cells 3 2).obj P.H)

def collapseAdjunction : (base P a).ι ⊣ forgetCuts P a :=
  transferRight (charts P a) (identify P a) _ _ _ rfl (Planes.collapseAdjunction P.partitions (P.box a))

theorem retract : (base P a).ι ⋙ forgetCuts P a = 𝟭 (Base P a) :=
  transferRetract (charts P a) (identify P a) _ (Labelled.forgetBase _ (P.box a))
    (Planes.forgetCuts P.partitions (P.box a)) rfl
    (Labelled.retract (P.partitions.rigid₂ _) (P.partitions.projection₂ _))

end PlaneCuts

namespace VolumeCuts
variable (a : (Globes.cells 3 3).obj P.T)

def collapseAdjunction : (base P a).ι ⊣ forgetCuts P a :=
  transferRight (charts P a) (identify P a) _ _ _ rfl (Volumes.collapseAdjunction P.partitions (P.cube a))

theorem retract : (base P a).ι ⋙ forgetCuts P a = 𝟭 (Base P a) :=
  transferRetract (charts P a) (identify P a) _ (Labelled.forgetBase _ (P.cube a))
    (Volumes.forgetCuts P.partitions (P.cube a)) rfl
    (Labelled.retract (P.partitions.rigid₃ _) (P.partitions.projection₃ _))

end VolumeCuts

end
end WeakUnits.Geometry.Subdivision.StrictComputad
