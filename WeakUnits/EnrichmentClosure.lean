module
public import WeakUnits.EnrichmentLabels
public import WeakUnits.FibreComposition

@[expose] public section

/-! # Hom objects of the assembled tower recover the prescribed marked models -/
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
theorem value_marked (i : Fin n) (p : Edge D x y ((globes n).upper i)) :
    (markedAt D x y).has i p ↔ (Decoding.weakUnits (H x y)).has i (value D p) :=
  Pack.marks (assemble D).val (assemble D).property (fun a => (hom H a).property) (bounds n x y) i p

theorem closed (a : PUnit) :
    Closed (A := front O n) (Nat.zero_lt_succ n) (baseModel D).marks a := by
  cases a
  intro i x y z p q hp hq
  have f := marked D (x := x) (y := y) (z := z) (value D p) (value D q)
    ((toHom D x y).keep i p hp) ((toHom D y z).keep i q hq)
  apply (value_marked D (x := x) (y := z) i _).mpr
  exact (congrArg ((Decoding.weakUnits (H x z)).has i)
    (product D (x := x) (y := y) (z := z) p q)).mpr f

def tower := Tower.step (Nat.zero_lt_succ n) (front O n) (baseModel D)

abbrev present (x y : O) : ModelFor (Decoding.weakUnits (H x y)) :=
  Pack.modelFor (assemble D).val (bounds n x y) (levelBound n) (assemble D).property
    (fun a => (hom H a).property)

def comparison (x y : O) : Arrow (present D x y).obj (H x y) :=
  ModelFor.map (present D x y) (ModelFor.own _) (Marking.Hom.unit _)

end
end WeakUnits.Cells.Native.Enrichment
