module
public import WeakUnits.WalkingPoint
public import WeakUnits.TowerCoordinates

@[expose] public section

variable {width : Nat}

/-! # Canonical markings on the point resolutions agree with the loop markings -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

theorem one_marks (A : Layer S) (h : d < width) (e : d+1 ≤ width) :
    (above A 0 e).marks = one A h :=
  lift_marks h (ground A.next)

theorem two_marks (A : Layer S) (h : d < width) (j : d+1 < width) (e : d+2 ≤ width) :
    (above A 1 e).marks = two A h j := by
  have r := above_resolution (level A) (fun b => ⟨gen A b⟩) 0 (by omega)
  exact (lift_marks h r).trans (congrArg (PointModel.lift h) (one_marks (level A) j _))

theorem three_marks (A : Layer S) (h : d < width) (j : d+1 < width) (l : d+2 < width)
    (e : d+3 ≤ width) : (above A 2 e).marks = three A h j l := by
  have r := above_resolution (level A) (fun b => ⟨gen A b⟩) 1 (by omega)
  exact (lift_marks h r).trans (congrArg (PointModel.lift h) (two_marks (level A) j l _))

/-- An actual strict marked map over the constant boundary map. -/
structure Selector (e : d+n ≤ width) (U : Tower width S n) {a : B} (x : U.layer.X a) where
  map : Strict (Slice.atWall S a) (point d n e) U
  marked : map.Marked
  picks : ∀ b : (point d n e).layer.X (), (head map).val () b = x

end
end WeakUnits.Cells.Native.J
