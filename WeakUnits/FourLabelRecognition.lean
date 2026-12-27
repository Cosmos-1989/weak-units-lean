module
public import WeakUnits.FourTowerEquivalence
public import WeakUnits.RecognizedEquivalences
public import WeakUnits.GlobularRecognition

@[expose] public section

/-! # Recognition on the explicit four-dimensional nerve with its intrinsic cell markings -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

namespace Rectangular
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Recognition.Rectangular (Covered single maps CoherentLabel)
variable {X Y : Pre (theta 4)}

abbrev Label (U : Four.{0}) (X : Pre (theta 4)) := (maps (nerve U) X).obj 0

def Tests (U : Four.{0}) (u : Label U X) := Covered (single (T := tower U) u)

def Presents (u : Label U X) (M : Marking (globes 4) (nerve U)) :=
  ∃ j : Transform (Realization.realize M) X,
    (maps (nerve U) X).cls
      ((Ran.coherent (Rect.rho 4) (nerve U) (restrict (site 4) X)).app
        ((Realization.insert M).seq (arrow (site 4) j)).plain) =
      (maps (nerve U) X).cls u ∧ Realization.Pointwise j

theorem recognition (k : CompleteSegal X) (t : Top X) {u : Label U X} (s : Tests U u) :
    Recursive U ∧ Presents u (marks U) := by
  obtain ⟨r,j,e,f,_⟩ := Recognition.Rectangular.lemma_8_1 (tower U) k t u s
  have a := admissibility.mp r
  refine ⟨a,?_⟩
  rw [← a.marks]
  exact ⟨j,e,f⟩

theorem characterization (U : Four.{0}) : Recursive U ↔
    ∃ X : Pre (theta 4), CompleteSegal X ∧ Top X ∧ ∃ u : Label U X, Tests U u := by
  constructor
  · intro r
    let l := Recognition.Rectangular.own (tower U)
    refine ⟨(tower U).real .unit,(tower U).complete _,Recognition.truncated r.tower _,
      l .unit,?_⟩
    apply (Recognition.Rectangular.invariant (U := tower U)
      (Y := (tower U).real) (tower U).complete
      (u := l) (v := single (T := tower U) (l .unit)) ?_).mp
    · exact Recognition.Rectangular.self r.tower
    intro a
    cases a
    rfl
  rintro ⟨X,k,t,u,h⟩
  exact (recognition k t h).1

end Rectangular
end
end WeakUnits.Cells.Native.FourNerve
