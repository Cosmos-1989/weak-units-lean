module
public import WeakUnits.StrictPointSelection
public import WeakUnits.MixedPointResolutions

@[expose] public section

variable {width : Nat}

/-! # Object coordinates and product comparisons for arbitrary four-direction towers -/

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

open Labels

variable {U : Tower width S n}

theorem ready (r : U.Recursive) :
    ∀ a : B, Mixed.Ready width d n (Mixed.factor (U.marks a)) := by
  induction U with
  | last => exact Mixed.ground _
  | step h A U ih => exact Mixed.extend_ready r.test (ih r.tail)

def star (e : d+n ≤ width) : Obj (point d n e) () :=
  name _ (point_object d n e).choose

theorem star_unique (e : d+n ≤ width) (y : Obj (point d n e) ()) : star e = y :=
  (congrArg (fun x => name (point d n e) (a := ()) x)
    ((point_object d n e).choose_spec (read _ y))).trans (name_read y)

end
end WeakUnits.Cells.Native.J
