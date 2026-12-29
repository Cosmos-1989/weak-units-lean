module
public import WeakUnits.ChosenChainLifts

@[expose] public section

/-! # Contraction over a fixed strict string by simultaneous deformation of its edges -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

open MG (Chain)
variable (R : Choice n)

def run (x : Chain (arrows R k) m) (t : Pasting.Arrow k 1) : Chain (arrows R k) m :=
  Chain.join (A := arrows R k) x.point (fun i => (contraction R _ _).run (x.edges i) t)

theorem run_edge (x : Chain (arrows R k) m) (t : Pasting.Arrow k 1) (i : Fin m) :
    (run R x t).edges i = (contraction R _ _).run (x.edges i) t :=
  Chain.adjacent _ _ _

theorem run_natural (s : Delta k l) (x : Chain (arrows R l) m) (t : Pasting.Arrow l 1) :
    run R (Chain.map (operator R s) x) ((Coordinates.ordinal s).comp t) =
      Chain.map (operator R s) (run R x t) := by
  apply Chain.by_edges
  · rfl
  intro i
  exact heq_of_eq (((run_edge R _ _ i).trans
    ((contraction R _ _).natural (Coordinates.ordinal s) (x.edges i) t)).trans
      (congrArg (operator R s).map (run_edge R x t i)).symm)

theorem run_start (x : Chain (arrows R k) m) :
    run R x (Pasting.Cylinder.const 0 k) = lift R k (Chain.map (drop R k) x) := by
  apply Chain.by_edges
  · rfl
  intro i
  exact heq_of_eq (((run_edge R x _ i).trans ((contraction R _ _).start (x.edges i))).trans
    (lift_edge R k (Chain.map (drop R k) x) i).symm)

theorem run_finish (x : Chain (arrows R k) m) :
    run R x (Pasting.Cylinder.const 1 k) = x := by
  apply Chain.by_edges
  · rfl
  intro i
  exact heq_of_eq ((run_edge R x _ i).trans ((contraction R _ _).finish (x.edges i)))

theorem run_over (x : Chain (arrows R k) m) (t : Pasting.Arrow k 1) :
    Chain.map (drop R k) (run R x t) = Chain.map (drop R k) x := by
  apply Chain.by_edges
  · rfl
  intro i
  exact heq_of_eq ((congrArg (drop R k).map (run_edge R x t i)).trans
    ((contraction R _ _).over (x.edges i) t))

theorem run_fixed (x : Chain (source n) m) (t : Pasting.Arrow k 1) :
    run R (lift R k x) t = lift R k x := by
  apply Chain.by_edges
  · rfl
  intro i
  exact heq_of_eq ((run_edge R _ t i).trans
    (((congrArg (fun u => (contraction R _ _).run u t) (lift_edge R k x i)).trans
     ((contraction R _ _).fixed (x.edges i) t)).trans (lift_edge R k x i).symm))

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
