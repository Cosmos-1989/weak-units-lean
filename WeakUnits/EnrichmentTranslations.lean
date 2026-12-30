module
public import WeakUnits.EnrichmentWeakUnit

@[expose] public section

/-! # Both translations are detected and reflected by the triangle comparison -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
open Disks (globes)
open Labels.Arrays (Closed table)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test)
open Tower.Tensor.Coherent (duplicate combine)
open Pasting.Translation (test_iff)
open Labels.Arrays (liftEntry WeakAt)
theorem left_iff (p : Vertex (H x x)) (y : O) (t : (theta n).Obj) :
    HEquiv (left D p y t) ↔
      Test (((spanTable D).fst x x y).val t) (((spanTable D).snd x x y).val t)
        (((spanTable D).out x x y).val t) (lifted D p t) := by
  refine (test_iff (product_equiv (H x x) (H x y) t) ((D.mul x x y).send.val t) (visit p t)).symm.trans ?_
  refine (Test.targets (from_equiv D x x t) (from_equiv D x y t)).trans ?_
  have d : ((send (fromHom D x x)).val t).app (visit p t) = lifted D p t :=
    map_visit D p t
  rw [d]
  exact Test.transfer (bridge_equiv D x x y t)
    (congrArg (fun m => Transform.val m t) (bridge_fst D x x y))
    (congrArg (fun m => Transform.val m t) (bridge_snd D x x y))
    (congrArg (fun m => Transform.val m t) (bridge_out D x x y))

theorem right_iff (p : Vertex (H x x)) (y : O) (t : (theta n).Obj) :
    HEquiv (right D p y t) ↔
      Test (((spanTable D).snd y x x).val t) (((spanTable D).fst y x x).val t)
        (((spanTable D).out y x x).val t) (lifted D p t) := by
  refine (test_iff (Pasting.Translation.flip (product_equiv (H y x) (H x x) t)) ((D.mul y x x).send.val t) (visit p t)).symm.trans ?_
  refine (Test.targets (from_equiv D x x t) (from_equiv D y x t)).trans ?_
  have d : ((send (fromHom D x x)).val t).app (visit p t) = lifted D p t :=
    map_visit D p t
  rw [d]
  exact Test.transfer (bridge_equiv D y x x t)
    (congrArg (fun m => Transform.val m t) (bridge_snd D y x x))
    (congrArg (fun m => Transform.val m t) (bridge_fst D y x x))
    (congrArg (fun m => Transform.val m t) (bridge_out D y x x))

end
end WeakUnits.Cells.Native.Enrichment
