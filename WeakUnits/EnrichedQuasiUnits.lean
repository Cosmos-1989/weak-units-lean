module
public import WeakUnits.EnrichedNaturalActions
public import WeakUnits.PresheafIntervals

@[expose] public section

/-! # Weak units are precisely the loops acting by simultaneous natural identity homotopies -/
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
open Theta.Direct (Interval)
variable (p : Vertex (H x x))

theorem identity_iff :
    Weak D p ↔
      (∀ y, Same (precompose D p y) (Transform.id _)) ∧
        ∀ y, Same (postcompose D p y) (Transform.id _) := by
  have e := (native_test D p).trans
    (Coherent.identity_iff (A := front O n) (a := PUnit.unit) (U := baseModel D)
      (h := Nat.zero_lt_succ n) (x := x) (system D) (admissible D) (native D p))
  refine e.trans ?_
  exact and_congr (forall_congr' fun y =>
    (Coherent.identity_square (intoInverse D x y) (left_square D p y)).symm)
    (forall_congr' fun y =>
      (Coherent.identity_square (intoInverse D y x) (right_square D p y)).symm)

theorem single {X : Model n} {u v : Transform (valueAt X) (valueAt X)} :
    Same u v ↔ Interval u v :=
  (Theta.Direct.Interval.iff_related (Realization.complete _).fibrant.injective).symm

theorem quasi_unit :
    Weak D p ↔
      (∀ y, Interval (precompose D p y) (Transform.id _)) ∧
        ∀ y, Interval (postcompose D p y) (Transform.id _) :=
  (identity_iff D p).trans (and_congr (forall_congr' fun y => single (X := H x y))
    (forall_congr' fun y => single (X := H y x)))

end
end WeakUnits.Cells.Native.Enrichment.Actions
