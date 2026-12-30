module
public import WeakUnits.AutomaticUnitPreservation
public import WeakUnits.TowerLabelSquare

@[expose] public section

/-! # Reflection on the original cells at each fixed boundary -/
namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Positive
open Tensor Coord
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}
    (r : X.Recursive) (s : Y.Recursive) {p : Strict f X Y}

theorem realization_cell (e : p.Marked) (a : B) (x : X.layer.X a) :
    ((e.action a).val (theta n).pt).app (vertex X x) =
      vertex Y ((head p).val a x) := by
  let b : Recognition.LabelSquare p X.label Y.label := ⟨e.action,e.natural⟩
  exact b.cells a x

include r s in
theorem detects_pair (t : p.cellDK) (a : B) (x y : X.layer.X a) :
    equivalent X a x y ↔ equivalent Y (f.map a) ((head p).val a x) ((head p).val a y) := by
  obtain ⟨e,k⟩ := (cells_iff_realized r s).mp t
  rw [← classes r,← classes s]
  change (X.real a |>.obj (theta n).pt).cls (vertex X x) =
    (X.real a |>.obj (theta n).pt).cls (vertex X y) ↔
    (Y.real (f.map a) |>.obj (theta n).pt).cls (vertex Y ((head p).val a x)) =
    (Y.real (f.map a) |>.obj (theta n).pt).cls (vertex Y ((head p).val a y))
  rw [← realization_cell e,← realization_cell e]
  exact ⟨congrArg ((e.action a).val (theta n).pt).components,(k a _).one⟩

theorem covers_classes (t : p.cellDK) (a : B) (v : Y.layer.X (f.map a)) :
    ∃ u : X.layer.X a, equivalent Y (f.map a) ((head p).val a u) v := by
  cases p with
  | last b => exact (t a).2 v
  | step b q => exact t.1 a v

end
end WeakUnits.Cells.Native.Tower.Strict
