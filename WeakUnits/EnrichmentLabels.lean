module
public import WeakUnits.EnrichmentAssembly

@[expose] public section

/-! # The marked comparisons with the original hom objects carry the new products to composition -/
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
theorem levelBound (m : Nat) : 0+1+m ≤ m+1 := Nat.le_of_eq (Nat.add_comm 1 m)
abbrev markedAt (x y : O) := (baseModel D).marks (bounds n x y)

def toHom (x y : O) : Marking.Hom (markedAt D x y) (Decoding.weakUnits (H x y)) :=
  Pack.into (assemble D).val (bounds n x y) (assemble D).property (fun a => (hom H a).property)

def fromHom (x y : O) : Marking.Hom (Decoding.weakUnits (H x y)) (markedAt D x y) :=
  Pack.back (assemble D).val (bounds n x y) (assemble D).property (fun a => (hom H a).property)

theorem into_from (x y : O) :
    (toHom D x y).seq (fromHom D x y) = Marking.Hom.unit _ :=
  Pack.into_back (assemble D).val (assemble D).property (fun a => (hom H a).property) _

theorem from_into (x y : O) :
    (fromHom D x y).seq (toHom D x y) = Marking.Hom.unit _ :=
  Pack.back_into (assemble D).val (assemble D).property (fun a => (hom H a).property) _

abbrev Edge (x y : O) (t : (theta n).Obj) :=
  ((baseModel D).system.atShape t).X (bounds n x y)

def value (p : Edge D x y t) : At (H x y) t :=
  ((toHom D x y).map.val t).app (m := 0) p

def read (p : At (H x y) t) : Edge D x y t :=
  ((fromHom D x y).map.val t).app (m := 0) p

theorem value_read (p : At (H x y) t) : value D (read D p) = p :=
  (assemble D).val.iso.right t (bounds n x y) p

theorem read_value (p : Edge D x y t) : read D (value D p) = p :=
  (assemble D).val.iso.left t (bounds n x y) p

theorem axis {n : Nat} (x y z : O) :
    (front O n).next.P ⟨0,Nat.zero_lt_succ n⟩ (bounds n x y) (bounds n y z) (bounds n x z) :=
  high (A := front O n) (a := PUnit.unit) (Nat.zero_lt_succ n) x y z

theorem product (p : Edge D x y t) (q : Edge D y z t) :
    value D (x := x) (y := z) (((baseModel D).system.atShape t).op (axis (n := n) x y z) p q) =
      times D (value D p) (value D q) :=
  (assemble D).val.iso.mult (x := t) (axis (n := n) x y z) p q

end
end WeakUnits.Cells.Native.Enrichment
