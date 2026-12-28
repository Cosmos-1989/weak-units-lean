module
public import Geometry.AllCellComponents
public import Geometry.CylinderRealization

@[expose] public section

/-! # Exact components and fixed top labels for the cylinder realization -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open RecognitionTest (ExactCells exact_cells)
open Recognition (Covers)
open Cylinders
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
namespace CellLabels
variable (U : Tower w S n)

/-- Complete the positive nerves of all members of the family with
the prescribed mapping cylinders at every marked cell. -/
abbrev target (a : B) := read (completed (U.marks a))

def names : Recognition.Family U (target U) := fun a => label (U.marks a)

theorem segal (a : B) : Outer.CompleteSegal (target U a) :=
  (complete_iff _).mp (complete _)

theorem top (r : U.Recursive) (a : B) : Rect.Multi.Top (target U a) :=
  (truncated_iff _).mp ((truncated _).mpr (Recognition.truncated r a))

theorem covered (r : U.Recursive) : Covers U (names U) := by
  exact (Recognition.covers_equiv U.label (names U)
    (fun a => readMap (iso (U.marks a)).inv) (fun _ => rfl)
    U.complete (segal U) (fun a => point_iso (iso (U.marks a)).symm)).mp
    (Recognition.canonical r)

theorem exact (r : U.Recursive) : ExactCells U (names U) :=
  exact_cells (names U) (segal U) (top U r) (covered U r)

theorem original (r : U.Recursive) : ExactCells U U.label :=
  exact_cells U.label U.complete (Recognition.truncated r) (Recognition.canonical r)

theorem from_unit (a : B) :
    ((Forms.thetaForms n).eta (U.nerve a)).seq
      (Positive.arrow (site n) (readMap (unit (U.marks a)))) = names U a :=
  unit_label _

end CellLabels
end
end WeakUnits.Geometry.Sites.MarkedCompletion
