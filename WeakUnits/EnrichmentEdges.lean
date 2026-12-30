module
public import WeakUnits.EnrichmentLegs

@[expose] public section

/-! # The three projections of the comparison to the realized triangle object -/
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
variable (x y z : O)
theorem bridge_fst : (bridge D x y z).thenMap ((spanTable D).fst x y z) =
    (first (H x y) (H y z)).send.thenMap (send (fromHom D x y)) := by
  refine (diag_fst (U := baseModel D) (i := x) (j := y) (k := z) (closed D PUnit.unit)
    (legOne D x y z) (legTwo D x y z)).trans ?_
  exact Realization.send_comp (Decoding.marked (first (H x y) (H y z))) (fromHom D x y)

theorem bridge_snd : (bridge D x y z).thenMap ((spanTable D).snd x y z) =
    (second (H x y) (H y z)).send.thenMap (send (fromHom D y z)) := by
  refine (diag_snd (U := baseModel D) (i := x) (j := y) (k := z) (closed D PUnit.unit)
    (legOne D x y z) (legTwo D x y z)).trans ?_
  exact Realization.send_comp (Decoding.marked (second (H x y) (H y z))) (fromHom D y z)

theorem bridge_out : (bridge D x y z).thenMap ((spanTable D).out x y z) =
    (D.mul x y z).send.thenMap (send (fromHom D x z)) := by
  refine (diag_out (U := baseModel D) (i := x) (j := y) (k := z) (closed D PUnit.unit)
    (legOne D x y z) (legTwo D x y z)).trans ?_
  exact (congrArg send (combined D x y z)).trans
    (Realization.send_comp (Decoding.marked (D.mul x y z)) (fromHom D x z))

end
end WeakUnits.Cells.Native.Enrichment
