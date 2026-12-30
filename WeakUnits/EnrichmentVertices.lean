module
public import WeakUnits.EnrichmentEquivalence

@[expose] public section

/-! # The comparison preserves vertex classes, idempotence and evaluation at each shape -/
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
abbrev Vertex (X : Model n) := At X (theta n).pt
abbrev point (p : Vertex X) := Labels.entry X.val.marks (a := PUnit.unit) p
abbrev origin (p : Edge D x y (theta n).pt) :=
  Labels.entry (baseModel D).marks (a := bounds n x y) p

def visit (p : Vertex X) (t : (theta n).Obj) :=
  ((X.val.real PUnit.unit).act ((theta n).last t)).app (point p)

theorem map_point (p : Vertex (H x y)) :
    ((send (fromHom D x y)).val (theta n).pt).app (point p) = origin D (read D p) :=
  congrArg (fun m : Mor ((H x y).val.system.space PUnit.unit)
      (restrict (site n) ((baseModel D).real (bounds n x y))) =>
    (Mor.val m (theta n).pt).app (m := 0) p)
    (Realization.natural (fromHom D x y))

theorem classes (p q : Vertex (H x y)) :
    Labels.ClassOf (H x y).val.marks .unit p q ↔
    Labels.ClassOf (baseModel D).marks (bounds n x y) (read D p) (read D q) := by
  have a := map_point D p
  have b := map_point D q
  let Y := ((baseModel D).real (bounds n x y)).obj (theta n).pt
  change _ ↔ Y.cls (origin D (read D p)) = Y.cls (origin D (read D q))
  rw [← a,← b]
  exact ⟨fun e => congrArg ((send (fromHom D x y)).val (theta n).pt).components e,
    fun e => (from_equiv D x y (theta n).pt).one e⟩

theorem read_product (p : At (H x y) t) (q : At (H y z) t) :
    read D (times D p q) = ((baseModel D).system.atShape t).op
      (axis (n := n) x y z) (read D p) (read D q) := by
  refine Eq.trans ?_ (read_value D _)
  rw [product,value_read,value_read]

theorem map_visit (p : Vertex (H x x)) (t : (theta n).Obj) :
    ((send (fromHom D x x)).val t).app (visit p t) =
      Labels.Arrays.liftEntry (A := front O n) (N := (baseModel D).system)
        (h := Nat.zero_lt_succ n) (a := PUnit.unit) (x := x) (tower D).marks (read D p) t :=
  ((send (fromHom D x x)).natural ((theta n).last t) (point p)).trans
    (congrArg (((baseModel D).real (bounds n x x)).act ((theta n).last t)).app (map_point D p))

end
end WeakUnits.Cells.Native.Enrichment
