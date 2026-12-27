module
public import WeakUnits.StrictReplacements

@[expose] public section

/-! # The word labellings agree with the strict comparison on generating globes -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison

open AtThree (truncate)
open Native.String (bead point)
open Thicken (front raise)
variable {R : Pre (siteCat 4)} {G : U.Ends → Type}

namespace StrictSide
variable (f : StrictSide U R)

variable (w : U.Ends) (x : f.letters w) (y : Terms f.letters w)

theorem disk_value : f.images.val (disk ⟨w,y⟩) trivial =
    AtThree.plane f.label₃ (f.meaning w y) := by
  apply congrArg (@f.label₃.app (Fold.small Fold.Top.three))
  refine (f.rows.bead_eq (x := (topGlobe 1).obj) (b := w.wall)
    (lineOf (G := f.letters) ⟨w,y⟩).val).trans ?_
  apply congrArg (bead (N := AtThree.first f.target) (x := (Disks.start 1).high)
    (b := (onObjects f.obj).next.map w.wall))
  exact f.baseMap.bead_eq (p := f.wire) (x := (theta 0).pt) (b := w) y

theorem letter_value : f.images.val ((letters₂ f.letters).letter ⟨w,x⟩) trivial =
    AtThree.plane f.label₃ x :=
  (f.images.congr trivial trivial (show (letters₂ f.letters).letter ⟨w,x⟩ =
    disk (Tile.symbol x) from read_inj rfl)).trans (f.disk_value w (includeGen U.next x))

theorem change_value (t : f.types w x y) :
    f.replacements.value w x y t = AtThree.cube f.label₃ t := by
  let k : f.changes w := ⟨x,y,t⟩
  let a := Tile.symbol k
  have h : (letters₂ f.changes).letter ⟨w,k⟩ = disk a := read_inj rfl
  refine (congrArg (@f.ordinary.app (peak 2)) h).trans ?_
  apply congrArg (@f.label₃.app (Fold.large Fold.Top.three))
  refine (f.raisedRows.bead_eq (x := (topGlobe 1).obj) (b := w.wall) (lineOf a).val).trans ?_
  apply congrArg (bead (N := AtThree.first f.target) (x := (topGlobe 2).obj)
    (b := (onObjects f.obj).next.map w.wall))
  exact f.raisedBase.bead_eq (p := f.wire) (x := (theta 0).pt) (b := w) a.val

end StrictSide

end Comparison

end
end WeakUnits.Cells.Plane
