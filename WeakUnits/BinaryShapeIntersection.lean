module
public import WeakUnits.BinaryShapePushout
public import WeakUnits.SuspendedIntersection
public import WeakUnits.PositiveCancellation

@[expose] public section

/-! # Every common input section factors through the specified lower globe -/

namespace WeakUnits.Theta.Positive.PureSite.Binary
open Site Strings Collapse Collapse.Wreath Rect Joining
noncomputable section
variable {n : Nat}

theorem intersection (n : Nat) (i : Fin n) :
    Meets (C := theta n) (rim n i true) (rim n i false) (input n i 0) (input n i 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact meet_zero (topGlobe n).obj
    rw [input_succ,input_succ]
    exact meet_succ (ih j)

theorem pure_intersection (i : Fin n) :
    Meets (C := cat n) (leg i true) (leg i false) (sideMap i 0) (sideMap i 1) :=
  fun f g e => intersection n i f g e

theorem leg_mem (i : Fin n) (b) : (arrows n).has (leg i b) :=
  inert_mem n _ (rim_inert n i b)

theorem input_mem (i : Fin n) (k) : (arrows n).has (sideMap i k) :=
  inert_mem n _ (input_inert n i k)

theorem pure_monic (n : Nat) : Positive.Monic (arrows n) :=
  by
    intro a b c q h f g e
    exact Positive.monic n h e

theorem pure_hereditary (n : Nat) : Positive.Hereditary (arrows n) :=
  fun h t => Positive.hereditary n h t

end
end WeakUnits.Theta.Positive.PureSite.Binary
