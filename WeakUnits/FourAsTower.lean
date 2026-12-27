module
public import WeakUnits.IntrinsicTowerMarks
public import WeakUnits.RecursiveSource

@[expose] public section

/-! # The four explicit layers and their strict positive nerve as a finite tower -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

def stage₄ (U : Four.{0}) : Tower 4 U.three.next 0 := .last U.four
def stage₃ (U : Four.{0}) : Tower 4 U.two.next 1 := .step (by decide) U.three (stage₄ U)
def stage₂ (U : Four.{0}) : Tower 4 U.one.next 2 := .step (by decide) U.two (stage₃ U)
def stage₁ (U : Four.{0}) : Tower 4 (objects U.O).next 3 := .step (by decide) U.one (stage₂ U)
def tower (U : Four.{0}) : Globular 4 := .step (by decide) (objects U.O) (stage₁ U)

def strict (p : StrictMap U V) :
    Tower.Strict (FaceMap.ident initial) (tower U) (tower V) :=
  .step (onObjects p.obj) (.step p.one (.step p.two (.step p.three (.last p.four))))

theorem nerve_tower (U : Four.{0}) : (tower U).nerve .unit = nerve U := rfl
theorem on_tower (p : StrictMap U V) : (strict p).onNerve.mor .unit = onNerve p := rfl

theorem strict_id : strict (StrictMap.ident U) = Tower.Strict.ident (tower U) := rfl

theorem strict_seq (p : StrictMap U V) (q : StrictMap V W) :
    strict (p.seq q) = (strict p).seq (strict q) := rfl

theorem intrinsic₄ (U : Four.{0}) : (stage₄ U).marks = D₄ U :=
  Tower.zero_marks U.four (D₄ U)

theorem intrinsic₃ (U : Four.{0}) : (stage₃ U).marks = D₃ U :=
  Tower.determine (U := stage₄ U) (F := D₃ U) (h := by decide)
    (intrinsic₄ U) (HomComparison.mark₃ U)

end
end WeakUnits.Cells.Native.FourNerve
