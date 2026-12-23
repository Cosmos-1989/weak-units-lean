module
public import WeakUnits.TamCompletionBase

@[expose] public section

/-! # The comparison preserves complete diagrams in every dimension -/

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

theorem push_fold (h : Fold n U) (k : InjectiveFibrant V)
    (q : Transform U V) (w : ∀ t, HEquiv (q.val t)) : Fold n V :=
  Theta.Positive.Rect.Multi.forward h.extend k ((evaluation U).thenMap q)
    (fun t => (h.counit t).comp (w t))

theorem push_top (h : Fold n U) (k : InjectiveFibrant V)
    (q : Transform U V) (w : ∀ t, HEquiv (q.val t)) : TopHoms U ↔ TopHoms V :=
  (top_comparison h.extend h.injective (evaluation U) h.counit).symm.trans
    (top_comparison h.extend k ((evaluation U).thenMap q) (fun t => (h.counit t).comp (w t)))

theorem read_axis (q : Transform U V) (w : ∀ t, HEquiv (q.val t)) (p : Shape n) :
    HEquiv (onAxis (readMap q) p) :=
  Square.axis (c := standard U) (d := standard V) (q := q) (fun _ => rfl) p (w _)

theorem stable_step {R : Completion n} (e : Stable R) : Stable R.step := by
  intro A S c h p
  have a (z : Shape (n+1)) : HEquiv (onAxis (R.levelUnit A) z) := by
    have v := e (c.height z.1) (h.row z.1) z.2
    exact HEquiv.cancel_right (HEquiv.of_iso (verticalIso (R.levels A) z))
      (v.comp (HEquiv.of_iso (verticalIso _ z.2)))
  have b (z : Shape (n+1)) : HEquiv (onAxis (R.toRows A) z) :=
    (a z).comp (read_axis (replace _) (replace_equiv _) z)
  have l := push_fold h (R.rows_injective A) (c.realize (R.toRows A))
    (Square.pointwise (c.square (R.toRows A)) b)
  exact (b p).comp (read_axis (OuterStep.η _) (OuterStep.stable l) p)

theorem stable (n) : Stable (resolve n) := by
  induction n with
  | zero => exact stable_base
  | succ n ih => exact stable_step ih

end Completion
end
end WeakUnits.Tamsamani.Coordinates
