module
public import WeakUnits.EnrichedMultiplicationSquare

@[expose] public section

/-! # The two natural translations on the enriched homs and their comparison squares -/
namespace WeakUnits.Cells.Native.Enrichment.Actions
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
variable (p : Vertex (H x x)) (y : O)

abbrev native : (baseModel D).layer.X (bounds n x x) :=
  Tower.Coord.read (baseModel D) (a := bounds n x x) (read D p)

theorem at_point :
    ((intoHom D x x).val (theta n).pt).app (point p) =
    origin D (Tower.Coord.name (baseModel D) (a := bounds n x x) (native D p)) := by
  unfold native
  rw [Tower.Coord.name_read]
  exact map_point D p

theorem native_test :
    Weak D p ↔ Tower.Tensor.WeakUnit (system D) (x := x) (native D p) := by
  rw [unit_test (A := front O n) (a := PUnit.unit)
        (U := baseModel D) (h := Nat.zero_lt_succ n) (x := x)
    (admissible D) (closed D PUnit.unit)
    (system D) (native D p)]
  unfold native
  rw [Tower.Coord.name_read]
  exact weak_iff D p

def precompose : Transform (valueAt (H x y)) (valueAt (H x y)) :=
  RealizedProduct.left (inverse (H x x) (H x y)) (D.mul x x y).send (point p)

def postcompose : Transform (valueAt (H y x)) (valueAt (H y x)) :=
  RealizedProduct.right (inverse (H y x) (H x x)) (D.mul y x x).send (point p)

theorem left_square :
    Same ((precompose D p y).thenMap (intoHom D x y))
      ((intoHom D x y).thenMap (Coherent.left (A := front O n) (a := PUnit.unit)
        (U := baseModel D) (h := Nat.zero_lt_succ n) (x := x)
        (system D) (native D p) y)) :=
  RealizedProduct.restrict_left (intertwines D x x y) (at_point D p)

theorem right_square :
    Same ((postcompose D p y).thenMap (intoHom D y x))
      ((intoHom D y x).thenMap (Coherent.right (A := front O n) (a := PUnit.unit)
        (U := baseModel D) (h := Nat.zero_lt_succ n) (x := x)
        (system D) (native D p) y)) :=
  RealizedProduct.restrict_right (intertwines D y x x) (at_point D p)

theorem left_at (t : (theta n).Obj) :
    Pasting.Homotopic ((precompose D p y).val t) (Enrichment.left D p y t) :=
  RealizedProduct.agrees_left (inverse (H x x) (H x y)) (D.mul x x y).send (point p) t
    (product_equiv _ _ t)

theorem right_at (t : (theta n).Obj) :
    Pasting.Homotopic ((postcompose D p y).val t) (Enrichment.right D p y t) :=
  RealizedProduct.agrees_right (inverse (H y x) (H x x)) (D.mul y x x).send (point p) t
    (product_equiv _ _ t)

end
end WeakUnits.Cells.Native.Enrichment.Actions
