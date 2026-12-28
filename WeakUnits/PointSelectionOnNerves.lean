module
public import WeakUnits.TowerVertices
public import WeakUnits.NativeSelector

@[expose] public section

variable {width : Nat}

/-! # A strict selector induces a marked nerve map selecting the given vertex -/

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

variable {R : Tower width S n} {e : d+n ≤ width} {p : R.layer.X a}

def Selector.markedMap (t : Selector e R p) :
    Marking.Hom ((point d n e).marks ()) (R.marks a) :=
  Labels.arrowAt t.marked ()

theorem Selector.vertex (t : Selector e R p) (v : Obj (point d n e) ()) :
    (t.markedMap.map.val (theta n).pt).app (m := 0) v = name R p := by
  let y := read (point d n e) v
  have h : name (point d n e) y = v := name_read v
  rw [← h]
  exact (natural t.map y).trans (congrArg (fun x => name R (a := a) x) (t.picks y))

variable {U : Tower width A.next n} {h : d < width} {x : A.X a}
    {q : U.layer.X (bd x x)} {g : d+1+n ≤ width}

theorem picks (t : Selector g U q) :
    Picks (N := U.system) (h := h) (Tower.step h A U).marks
      (name U q) (star g) t.markedMap :=
  t.vertex _

theorem good (r : U.Recursive) (g : d+1+n ≤ width) :
    GoodPoint (N := U.system) (h := h) (Tower.step h A U).marks x ((point (d+1) n g).marks ()) :=
  good_point g (ready r) ((resolution _ _ g).resolved.point ())
    (ready (resolution _ _ g).recursive ())

end
end WeakUnits.Cells.Native.J
