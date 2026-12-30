module
public import WeakUnits.EnrichmentClosure

@[expose] public section

/-! # Fibre isomorphisms intertwine composition on all parameter models -/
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
theorem evaluate (p : Arrow M (present D x y).obj) (u : At M t) :
    app (p.seq (comparison D x y)) u =
      value D (x := x) (y := y) (((Shift.view (V := baseModel D) (r := admissible D)
        (b := levelBound n) (a := bounds n x y) p).map.val t).app (m := 0) u) := by
  have h := ModelFor.map_square (present D x y) (ModelFor.own _) (Marking.Hom.unit _)
  rw [app_comp]
  exact congrArg (fun f => (Marking.Hom.map f |>.val t).app (m := 0) (app p u)) h

theorem square (r : (tower D).Recursive) (p : Arrow M (present D x y).obj)
    (q : Arrow M (present D y z).obj) :
    (Shift.Homs.compose (V := baseModel D) (L := front O n) (j := Nat.zero_lt_succ n)
      (X := M) r (levelBound n) (a := PUnit.unit) (x := x) (y := y) (z := z) p q).seq (comparison D x z) =
      (pair (p.seq (comparison D x y)) (q.seq (comparison D y z))).seq (D.mul x y z) := by
  apply ModelFor.marked_inj
  apply Marking.Hom.ext
  refine Mor.ext fun t k u => ?_
  change app ((Shift.Homs.compose (V := baseModel D) (L := front O n) (j := Nat.zero_lt_succ n)
      (X := M) r (levelBound n) (a := PUnit.unit) (x := x) (y := y) (z := z) p q).seq (comparison D x z)) (t := t) u =
    app ((pair (p.seq (comparison D x y)) (q.seq (comparison D y z))).seq (D.mul x y z)) u
  erw [evaluate D (x := x) (y := z),app_comp,app_pair,evaluate,evaluate,
    Shift.Homs.value (L := front O n) (V := baseModel D) (j := Nat.zero_lt_succ n) r
      (levelBound n) (a := PUnit.unit) (x := x) (y := y) (z := z) (X := M) p q]
  exact product D (x := x) (y := y) (z := z) _ _

end
end WeakUnits.Cells.Native.Enrichment
