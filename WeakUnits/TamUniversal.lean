module
public import WeakUnits.UniversalCoordinates

@[expose] public section

/-! # The mapping-space universal property of recursive n-fold completion -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive.Essential (layerMap)
open Theta.Positive.Row (fibrantModel fibrantMap replace replace_fibrant replace_equiv)
open Theta.Positive.Rect.Multi

namespace Completion
open Theta.SmallObject (Mono)

theorem universal_step {R : Completion n} (h : UniversalUnit R) : UniversalUnit R.step := by
  intro A S c
  have l : Universal (c.realize (R.levelUnit A)) := by
    apply universal_rows
    intro m
    rw [lane_unit]
    exact (h (c.height m)).comp (Universal.insertion R A m)
  have u : Universal (c.realize (R.toRows A)) := by
    rw [toRows,post]
    exact l.comp (universal_replace _)
  change Universal (c.realize ((R.toRows A).comp (readMap (OuterStep.η _))))
  rw [post]
  exact u.comp (universal_outer _)

theorem universal_unit (n : Nat) : UniversalUnit (resolve n) := by
  induction n with
  | zero => exact universal_base
  | succ n ih => exact universal_step ih

theorem universal_into (U : Pre (grid n)) : Universal (into U) := by
  rw [← unique (into_square U)]
  exact universal_unit n (standard U)

theorem mono (U : Pre (grid n)) : Mono (into U) := (universal_into U).mono

theorem universal (U : Pre (grid n)) (k : Fold n V) :
    TrivialFibration ((into U).into V) := (universal_into U).restrict k

abbrev completed (U : Pre (grid n)) := (resolve n).obj (view U)
abbrev applyMap (a : Transform U V) := (resolve n).map (readMap a)

def Local (a : Transform U V) : Prop :=
  ∀ {W : Pre (grid n)}, Fold n W → HEquiv (a.into W)

theorem into_local (U : Pre (grid n)) : Local (into U) :=
  fun {_} k => HEquiv.of_trivial (universal _ k)

theorem local_iff (a : Transform U V) : Local a ↔ Local (applyMap a) := by
  have e (W : Pre (grid n)) :
      ((into V).into W).thenMap (a.into W) =
      ((applyMap a).into W).thenMap ((into U).into W) :=
    congrArg (fun v => v.into W) (into_natural a)
  constructor
  · intro h W k
    apply HEquiv.cancel_right (into_local U k)
    rw [← e]
    exact (into_local V k).comp (h k)
  intro h W k
  apply HEquiv.cancel_left (into_local V k)
  rw [e]
  exact (h k).comp (into_local U k)

end Completion
end
end WeakUnits.Tamsamani.Coordinates
