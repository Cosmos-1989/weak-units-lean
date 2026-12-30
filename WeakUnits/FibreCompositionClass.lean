module
public import WeakUnits.FibreMultiplication
public import WeakUnits.FibreEquivalences
public import WeakUnits.MarkedCompositionClass
public import WeakUnits.StrictSourceComparison

@[expose] public section

/-! # The inner operation on marked families realizes the composition on hom models -/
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
def evaluated (p : Arrow X (H r b x y)) :=
  p.send.thenMap (compare b (bd x y) r.tail)

theorem realized_view :
    send (view p) = evaluated r b p :=
  Realization.send_comp (Decoding.marked p) (includeAt r.tail b (bd x y))

theorem as_marked (w : Labels.Arrays.Closed j V.marks a) :
    view (compose r b p q) = combine w (view p) (view q) := by
  rw [value]
  apply Marking.Hom.ext
  exact Mor.ext fun t _ u => (Labels.Arrays.strict_value
    (t := t) (x := x) (y := y) (z := z) w (view p) (view q) u u).symm

theorem realized_pair :
    Same (((evaluated r b p).pair (evaluated r b q)).thenMap
      (Tower.Tensor.Coherent.multiply D x y z)) (evaluated r b (compose r b p q)) := by
  rw [← realized_view,← realized_view,← realized_view]
  exact Same.trans (computes D r.tail (view p) (view q))
    (by rw [as_marked r b p q (Tower.Tensor.Coherent.closed r.tail D)]; exact Same.refl _)

end
end WeakUnits.Cells.Native.Shift.Homs
