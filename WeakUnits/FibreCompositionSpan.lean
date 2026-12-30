module
public import WeakUnits.FibreCompositionClass

@[expose] public section

/-! # The strict product maps by an equivalence to the product of the original realized hom objects -/
namespace WeakUnits.Cells.Native.Shift.Homs
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (first second binary)
open Tower.Tensor (Binary)
open Tower.Tensor.Coherent (combine computes)
open Realization (send Pointwise)
open RealizedProduct (Same)
noncomputable section
variable {C : Type} {n e v : Nat} {T : Signature C e v} {L : Layer T}
    {V : Tower v L.next n} {j : e < v} {a : C} {x y z l : L.X a}
    (r : (Tower.step j L V).Recursive) (b : e+1+n ≤ v) {X Y : Model n}
    (D : Binary j V a) (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z))
open Tower.Tensor.Coherent (Choices)
open RealizedProduct (underlying)

def comparePair (x y z : L.X a) :=
  (evaluated r b (first (H r b x y) (H r b y z))).pair
    (evaluated r b (second (H r b x y) (H r b y z)))

theorem pair_comparison (x y z : L.X a) : Pointwise (comparePair r b x y z) :=
  fun t => (Globular.Products.pointwise (H r b x y) (H r b y z) t).comp
    (Globular.Products.cross_equiv (comparison r.tail b (bd x y) t)
      (comparison r.tail b (bd y z) t))

theorem realized_mul (x y z : L.X a) :
    Same ((comparePair r b x y z).thenMap (Tower.Tensor.Coherent.multiply D x y z))
      ((multiply r b x y z).send.thenMap (compare b (bd x z) r.tail)) :=
  realized_pair r b D (first (H r b x y) (H r b y z)) (second (H r b x y) (H r b y z))

theorem any_choice (c : (Choices D x y z).obj 0) :
    Same ((comparePair r b x y z).thenMap (underlying c))
      ((multiply r b x y z).send.thenMap (compare b (bd x z) r.tail)) :=
  Same.trans (Tower.Tensor.Coherent.restricts D x y z c (comparePair r b x y z))
    (realized_mul r b D x y z)

end
end WeakUnits.Cells.Native.Shift.Homs
