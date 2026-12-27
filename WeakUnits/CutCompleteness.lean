module
public import WeakUnits.LowerEdgeBoundary

@[expose] public section

/-! # The top three-globe test follows from completeness in dimension four -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
namespace Top
open Collapse.Wreath
open Pasting (Over KanFibration)

open Outer.UnitPaths.Globe (cutLast segal rise)

theorem lifted_down :
    (Reduction.top 3).i.map three.down = (Disks.pair 4 2).down := by
  change rise (rise ((Reduction.top 1).i.map ((Disks.pair 1 0).down))) =
    rise (rise (Disks.pair 2 0).down)
  exact congrArg rise (congrArg rise ((theta 2).unique _))

variable {T : Pre (theta 4)} (k : Outer.CompleteSegal T)
include k

theorem cut_complete : Complete three (cutLast T) := by
  unfold Complete
  change Vertical.Anodyne (Pasting.inside
    (T.act ((Reduction.top 3).i.map three.down)).range
    (T.act ((Reduction.top 3).i.map three.down)).saturation)
  rw [lifted_down]
  exact k.complete.tests 2

theorem cut_fibrant : InjectiveFibrant (cutLast T) :=
  (segal k.fibrant).injective

end Top

end Fold

end
end WeakUnits.Theta.Positive.PureSite
