module
public import WeakUnits.EnrichmentVertices

@[expose] public section

/-! # Weak units tested directly on the input hom models and composition arrows -/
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
theorem product_equiv (X Y : Model n) (t : (theta n).Obj) :
    HEquiv (Pasting.Coordinates.joint ((first X Y).send.val t) ((second X Y).send.val t)) :=
  Globular.Products.pointwise X Y t

def left (p : Vertex (H x x)) (y : O) (t : (theta n).Obj) :=
  (Pasting.Translation.evaluate (product_equiv (H x x) (H x y) t) (visit p t)).thenMap
    ((D.mul x x y).send.val t)

def right (p : Vertex (H x x)) (y : O) (t : (theta n).Obj) :=
  (Pasting.Translation.evaluate (Pasting.Translation.flip (product_equiv (H y x) (H x x) t)) (visit p t)).thenMap
    ((D.mul y x x).send.val t)

/-- No chosen identity or reference to the reconstructed tower enters the definition. -/
structure Weak {x : O} (p : Vertex (H x x)) : Prop where
  idem : Labels.ClassOf (H x x).val.marks .unit (times D p p) p
  left : ∀ (y : O) (t : (theta n).Obj), HEquiv (Enrichment.left D p y t)
  right : ∀ (y : O) (t : (theta n).Obj), HEquiv (Enrichment.right D p y t)

def Unital : Prop := ∀ x, ∃ p : Vertex (H x x), Weak D p

abbrev lifted (p : Vertex (H x x)) (t : (theta n).Obj) :=
  liftEntry (A := front O n) (N := (baseModel D).system) (h := Nat.zero_lt_succ n)
    (a := PUnit.unit) (x := x) (tower D).marks (read D p) t

abbrev Outer (p : Edge D x x (theta n).pt) :=
  WeakAt (U := (tower D).marks) (x := x) (closed D PUnit.unit) p

end
end WeakUnits.Cells.Native.Enrichment
