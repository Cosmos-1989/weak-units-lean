module
public import Geometry.CutOrderCategories

@[expose] public section

/-! # The punctured comparison with the top cuts of the very same strict cell -/
namespace WeakUnits.Geometry.Subdivision.CutOrder
open CategoryTheory
open WeakUnits.CutMaps (Thin Face flags face_eq)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels)
open Words Cutting Orders Factorizations
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
open StrictTower StrictComputad
open Rewriting (planeBook spaceBook)
variable (P : Globes.Internal.Computad)

abbrev BoxCuts (x : (Globes.cells 3 2).obj P.H) :=
  Nontrivial (planeBook P.syntax₂) (P.planar x).principal.val

def planar (x : (Globes.cells 3 2).obj P.H) (h : ¬ Globes.Internal.Old 2 P.m x) :
    Proper P (P.planeArrow x) ⥤ CategoryTheory.Join (BoxCuts P x) (PlaneCuts.PuncturedBase P x) :=
  PlaneCuts.toJoin P x h ⋙
    (joinOfIso (ofOrder (flagOrder _ _)).symm (IsoCat.refl (PlaneCuts.PuncturedBase P x))).functor

theorem planar_join (x : (Globes.cells 3 2).obj P.H) (h : ¬ Globes.Internal.Old 2 P.m x) :
    RealizesEquivalence (planar P x h) :=
  (PlaneCuts.lemma_4_2 P x h).target
    (joinOfIso (ofOrder (flagOrder _ _)).symm (IsoCat.refl (PlaneCuts.PuncturedBase P x)))

variable (x : (Globes.cells 3 3).obj P.T)

abbrev EventCuts := Nontrivial (spaceBook P.syntax₃) (P.top x).val

def spatial (h : ¬ Globes.Internal.Old 3 P.k x) :
    Proper P (P.volume x) ⥤ CategoryTheory.Join (EventCuts P x) (VolumeCuts.PuncturedBase P x) :=
  VolumeCuts.toJoin P x h ⋙
    (joinOfIso (ofOrder (flagOrder _ _)).symm (IsoCat.refl (VolumeCuts.PuncturedBase P x))).functor

theorem spatial_join (h : ¬ Globes.Internal.Old 3 P.k x) :
    RealizesEquivalence (spatial P x h) :=
  (VolumeCuts.lemma_4_2 P x h).target
    (joinOfIso (ofOrder (flagOrder _ _)).symm (IsoCat.refl (VolumeCuts.PuncturedBase P x)))

def factored (h : ¬ Globes.Internal.Old 3 P.k x) :
    Proper P (P.volume x) ⥤ CategoryTheory.Join (Longer P x) (VolumeCuts.PuncturedBase P x) :=
  spatial P x h ⋙
    (joinOfIso (ofOrder (factorOrder P x h)).symm (IsoCat.refl (VolumeCuts.PuncturedBase P x))).functor

theorem factored_join (h : ¬ Globes.Internal.Old 3 P.k x) :
    RealizesEquivalence (factored P x h) :=
  (spatial_join P x h).target
    (joinOfIso (ofOrder (factorOrder P x h)).symm (IsoCat.refl (VolumeCuts.PuncturedBase P x)))

end
end WeakUnits.Geometry.Subdivision.CutOrder
