module
public import WeakUnits.StringRefinementPaths

@[expose] public section

/-! # An explicit bound on the number of common refinements -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open Stage Interval
variable (s : Slide f x)

def centre (d : Division x) := line (d.cuts.cone s).realize

theorem order_centre (d : Division x) : Ordered (fun _ : StringOf x => centre s d) :=
  fun {_ _} _ => (line_refines _ _).mpr (Division.refl _)

theorem last_window (d : Division x) (a : StringOf x) :
    ColumnRefines (centre s d) (windowMap s (.both 0) a) :=
  (line_refines _ _).mpr ((d.end_change s).val (asDivision a)).down

theorem descend (d : Division x) (i : Nat) :
    Steps x (f.act x) (i+1) (windowMap s (.point i)) (fun _ => centre s d) := by
  induction i with
  | zero =>
    exact .via _ (ordered_window s _) (ordered_window s (.both 0))
      (window_change s (Window.to_both 0)) (last_window s d) (.same _ (order_centre s d))
  | succ i ih =>
    exact .via _ (ordered_window s _) (ordered_window s (.both (i+1)))
      (window_change s (Window.to_both (i+1))) (window_change s (Window.next i)) ih

theorem bounded (d : Division x) :
    Steps x (f.act x) (area x + 1) (replace f) (fun _ => centre s d) := by
  rw [← window_start s]
  exact descend s d _

end
end WeakUnits.Cells.Plane.Tiling
