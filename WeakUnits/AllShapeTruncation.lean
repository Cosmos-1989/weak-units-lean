module
public import WeakUnits.AllShapeLifting
public import WeakUnits.PureLevels
public import WeakUnits.FibreBoundaries
public import WeakUnits.MovingZeroPaths

@[expose] public section

/-! # Top truncation over every pure shape and rigidity of paths over a moving rim -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
open Pasting (Truncated Skeleta.zero_fibres)
open Pasting.Arc (fibre atEnd)
open Pasting.Fillers (Acyclic)

theorem Target.zero_on_shapes (h : Target 0 Y) (r : c ≠ (siteCat n).pt) :
    ∀ t, Truncated (fibre (evaluate Y ((bound n).sk c)) t).toSimp := by
  have z : ∀ t, Truncated (fibre (evaluate Y ((bound n).sk (peak n))) t).toSimp := by
    rw [top_boundary n]
    exact h.cells
  have l := (Pasting.Skeleta.zero_fibres (evaluate_fib h.fibrant.injective _)).mpr z
  apply (Pasting.Skeleta.zero_fibres (evaluate_fib h.fibrant.injective _)).mp
  exact fun m p => TopInputs.lifts r h.fibrant (l m p)

theorem Target.fixed_paths (h : Target 0 Y) (r : c ≠ (siteCat n).pt)
    (e : Fin 2 → (Y.obj c).obj 0) (v : (space ((bound n).sk c) Y).obj 1)
    (s : ∀ j, (evaluate Y ((bound n).sk c)).app (e j) = atEnd v j)
    (a : Nonempty ((Indexed.Extensions (evaluate Y ((bound n).sk c)) e v).obj 0)) :
    Acyclic (Indexed.Extensions (evaluate Y ((bound n).sk c)) e v) :=
  Pasting.Fillers.zero_paths (evaluate_fib h.fibrant.injective _) e v s (h.zero_on_shapes r _) a

end
end WeakUnits.Theta.Positive.PureSite
