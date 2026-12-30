module
public import WeakUnits.EnrichmentEdges
public import WeakUnits.StrictSourceComparison

@[expose] public section

/-! # The comparison with two-column arrays is a pointwise homotopy equivalence -/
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
theorem from_to : (send (fromHom D x y)).thenMap (send (toHom D x y)) =
    Transform.id ((H x y).val.real .unit) :=
  (Realization.send_comp _ _).symm.trans ((congrArg send (from_into D x y)).trans
    (Realization.send_unit _))

theorem to_from : (send (toHom D x y)).thenMap (send (fromHom D x y)) =
    Transform.id ((baseModel D).real (bounds n x y)) :=
  (Realization.send_comp _ _).symm.trans ((congrArg send (into_from D x y)).trans
    (Realization.send_unit _))

theorem from_equiv : Pointwise (send (fromHom D x y)) := by
  intro t
  refine HEquiv.of_iso ⟨(send (fromHom D x y)).val t,(send (toHom D x y)).val t,?_,?_⟩
  · intro k v
    exact congrArg (fun m => (Transform.val m t).app (m := k) v) (from_to D x y)
  · intro k v
    exact congrArg (fun m => (Transform.val m t).app (m := k) v) (to_from D x y)

theorem bridge_equiv : Pointwise (bridge D x y z) := by
  intro t
  apply HEquiv.cancel_right ((spanTable D).binary (admissible D).products x y z t)
  have p := congrArg (fun v => Transform.val v t) (bridge_fst D x y z)
  have q := congrArg (fun v => Transform.val v t) (bridge_snd D x y z)
  exact (congrArg (fun v => HEquiv v) (congr (congrArg Pasting.Coordinates.joint p) q)).mpr
    ((Globular.Products.pointwise (H x y) (H y z) t).comp
      (Globular.Products.cross_equiv (from_equiv D x y t) (from_equiv D y z t)))

end
end WeakUnits.Cells.Native.Enrichment
