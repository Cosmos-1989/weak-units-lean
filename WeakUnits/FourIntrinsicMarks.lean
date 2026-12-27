module
public import WeakUnits.FourAsTower

@[expose] public section

/-! # Intrinsic markings of the four-dimensional tower agree with the adjacent-cell tests -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

theorem relation₃ (r : (stage₃ U).Recursive) :
    Related (n := 0) (N := last U) (h := by decide) (D₃ U) = U.rel3 :=
  Labels.adjacent_last (L := U.four) (h := by decide) (D₃ U)
    (Tower.transfer_correct (U := stage₄ U) (h := by decide) r (intrinsic₃ U))

theorem intrinsic₂ (r : (stage₃ U).Recursive) : (stage₂ U).marks = D₂ U :=
  Tower.determine (U := stage₃ U) (F := D₂ U) (h := by decide) (intrinsic₃ U)
    (point_marks (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
      (F := D₂ U) (relation₃ r) (marks₂ U))

theorem relation₂ (r : (stage₂ U).Recursive) :
    Related (n := 1) (N := third U) (h := by decide) (D₂ U) = U.rel2 :=
  (Labels.adjacent_next (L := U.three) (n := 0) (K := last U) (j' := by decide)
    (h := by decide) (D₂ U)
    (Tower.transfer_correct (U := stage₃ U) (h := by decide) r (intrinsic₂ r.tail))).trans
      (congrArg (Adjacent U.three 2 rfl) (relation₃ r.tail))

theorem intrinsic₁ (r : (stage₂ U).Recursive) : (stage₁ U).marks = D₁ U :=
  Tower.determine (U := stage₂ U) (F := D₁ U) (h := by decide) (intrinsic₂ r.tail)
    (point_marks (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
      (F := D₁ U) (relation₂ r) (marks₁ U))

theorem relation₁ (r : (stage₁ U).Recursive) :
    Related (n := 2) (N := second U) (h := by decide) (D₁ U) = U.rel1 :=
  (Labels.adjacent_next (L := U.two) (n := 1) (K := third U) (j' := by decide)
    (h := by decide) (D₁ U)
    (Tower.transfer_correct (U := stage₂ U) (h := by decide) r (intrinsic₁ r.tail))).trans
      (congrArg (Adjacent U.two 1 rfl) (relation₂ r.tail))

theorem intrinsic₀ (r : (stage₁ U).Recursive) : (tower U).marks = D₀ U :=
  Tower.determine (U := stage₁ U) (F := D₀ U) (h := by decide) (intrinsic₁ r.tail)
    (point_marks (n := 2) (L := U.one) (K := second U) (j' := by decide) (h := by decide)
      (F := D₀ U) (relation₁ r) (marks₀ U))

end
end WeakUnits.Cells.Native.FourNerve
