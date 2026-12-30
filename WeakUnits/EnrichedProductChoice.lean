module
public import WeakUnits.EnrichedHomAssociativity

@[expose] public section

/-! # The homotopy class of the product is forced by its value on the strict product -/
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
theorem unique (x y z : O) (m : Transform ((valueAt (H x y)).prod (valueAt (H y z))) (valueAt (H x z))) :
    Same ((projections (H x y) (H y z)).thenMap m) (D.mul x y z).send ↔ Same m (multiply D x y z) := by
  constructor
  · intro e
    exact (Entire.into_equiv (f := projections (H x y) (H y z)) (product_equiv _ _)
      (Realization.complete (Decoding.weakUnits (H x z))).fibrant.injective).one
        (e.trans (recovers D x y z).symm)
  exact fun e => (e.pre (projections (H x y) (H y z))).trans (recovers D x y z)

theorem independent (x y z : O) (s : Inverse (projections (H x y) (H y z))) :
    Theta.Direct.Interval (s.map.thenMap (D.mul x y z).send) (multiply D x y z) :=
  Theta.Direct.Interval.of_related (Realization.complete _).fibrant.injective
    ((unique D x y z _).mp (RealizedProduct.recovers s (D.mul x y z).send))

theorem homotopy {K : Pre (theta n)} (a : Transform K (valueAt (H x y)))
    (b : Transform K (valueAt (H y z))) (c : Transform K (valueAt (H z w))) :
    Theta.Direct.Interval (product D (product D a b) c) (product D a (product D b c)) :=
  Theta.Direct.Interval.of_related (Realization.complete _).fibrant.injective (associative D a b c)

end
end WeakUnits.Cells.Native.Enrichment.Actions
