module
public import Geometry.StrictCharts
public import Geometry.AmbientPartitions
public import WeakUnits.PrincipalStrata

@[expose] public section

/-! # All strict charts in the three-category on a free computad -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

abbrev All := StrictChart (description 3) (A := P.T) r
abbrev Proper := StrictChart.Proper (description 3) (A := P.T) r

abbrev sectionOf : P.nerve.obj (topGlobe 3).obj := r

def coordinate : IsoCat (All P r) (Labelled P.nerve (sectionOf P r)) :=
  StrictChart.comparison (D := description 3) (A := P.T) P.effective r

def properCoordinate : IsoCat (Proper P r) (Labelled.Punctured P.nerve (sectionOf P r)) :=
  StrictChart.properComparison (D := description 3) (A := P.T) P.effective r

def restrictAll : IsoCat (All P r) (Volumes.All P.partitions (P.lower r)) :=
  (coordinate P r).trans
    (Labelled.changeIso P.restriction rfl (P.partitions.rigid₃ (P.lower r)))

def restrictProper : IsoCat (Proper P r) (Volumes.Proper P.partitions (P.lower r)) :=
  (properCoordinate P r).trans
    ((Labelled.relabelProper P.restriction rfl (P.partitions.rigid₃ (P.lower r))).trans
      (Labelled.puncturedIso (P.partitions.rigid₃ (P.lower r))).symm)

def inFour : IsoCat (All P r) (Four.All P.partitions (P.partitions.ambient₃ (P.lower r))) :=
  (restrictAll P r).trans (Volumes.includeAll P.partitions (P.lower r))

theorem operator {p q : All P r} (f : p ⟶ q) :
    ((inFour P r).functor.map f).val = (Ambient.inc 3).map ((description 3).decode f.val) :=
  raising P.partitions.effective₃_four (P.partitions.rigid₃ (P.lower r))
    ((restrictAll P r).functor.map f)

def ambient : IsoCat (All P r) (Four.All P.partitions (P.enter r)) := by
  rw [← P.raised]
  exact inFour P r

def ambientProper : IsoCat (Proper P r) (Four.Proper P.partitions (P.enter r)) := by
  rw [← P.raised]
  exact (restrictProper P r).trans (Volumes.includeProper P.partitions (P.lower r))

theorem thin {p q : All P r} (f g : p ⟶ q) : f = g :=
  (coordinate P r).functor.map_injective (Labelled.unique (P.rigid r) _ _)

theorem finite : Finite (All P r) := by
  let := Four.finite P.partitions (P.enter r)
  exact Finite.of_injective _ (ambient P r).isIso_functor.bijective_obj.1

end
end WeakUnits.Geometry.Subdivision.StrictComputad
