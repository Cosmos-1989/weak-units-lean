module
public import WeakUnits.PointTowerMarkings
public import WeakUnits.EndFrameChoice

@[expose] public section

variable {width : Nat}

/-! # Strict marked selectors on towers through dimension three -/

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

variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next}
    {h : d < width} {j : d+1 < width} {l : d+2 < width}

def zero (e : d+0 ≤ width) (x : A.X a) : Selector e (Tower.last A) (a := a) x where
  map := .last (selectObj x)
  marked _ i := Fin.elim0 i
  picks _ := rfl

abbrev firstLayer (h : d < width) (L : Layer A.next) := Tower.step h A (.last L)

abbrev secondLayer (h : d < width) (j : d+1 < width) (K : Layer L.next) :=
  Tower.step h A (firstLayer j K)

abbrev thirdLayer (h : d < width) (j : d+1 < width) (l : d+2 < width) (Y : Layer K.next) :=
  Tower.step h A (secondLayer j l Y)

def select1 (e : d+1 ≤ width) (r : (firstLayer h L).Recursive) (x : A.X a) :
    Selector e (firstLayer h L) (a := a) x := by
  let c := r.test
  let p : Strict (Slice.atWall S a) (point d 1 e) (firstLayer h L) :=
    .step (selectObj x) (.last (oneArrow (c.unit x) (idempotent (c.unit_acts x))))
  refine ⟨p,?_,fun _ => rfl⟩
  unfold Strict.Marked
  erw [one_marks (vertex d width) h e]
  exact one_preserves c.marks (c.unit_acts x)

def select2 (e : d+2 ≤ width) (r : (secondLayer h j K).Recursive) (x : A.X a) :
    Selector e (secondLayer h j K) (a := a) x := by
  let c := choose2 (F := (secondLayer h j K).marks) (h := h) (j := j) (L := L) (K := K)
    r.tail.test r.test x
  let p : Strict (Slice.atWall S a) (point d 2 e) (secondLayer h j K) :=
    .step (selectObj x) (.step c.arrows (.last c.cells))
  refine ⟨p,?_,fun _ => rfl⟩
  unfold Strict.Marked
  erw [two_marks (vertex d width) h j e]
  exact c.preserves (F := (secondLayer h j K).marks) r.tail.test r.test

def select3 (e : d+3 ≤ width) (r : (thirdLayer h j l Y).Recursive) (x : A.X a) :
    Selector e (thirdLayer h j l Y) (a := a) x := by
  let c := choose3 (F := (thirdLayer h j l Y).marks) (h := h) (j := j) (l := l) (Y := Y)
    r.tail.tail.test r.tail.test r.test x
  let p : Strict (Slice.atWall S a) (point d 3 e) (thirdLayer h j l Y) :=
    .step (selectObj x) (.step c.arrows (.step c.faces (.last c.cells)))
  refine ⟨p,?_,fun _ => rfl⟩
  unfold Strict.Marked
  erw [three_marks (vertex d width) h j l e]
  exact c.preserves (F := (thirdLayer h j l Y).marks) r.tail.tail.test r.tail.test r.test

end
end WeakUnits.Cells.Native.J
