module
public import WeakUnits.EnrichmentRecognition
public import WeakUnits.ConjugateActions
public import WeakUnits.ActionSquares

@[expose] public section

/-! # Composition of the realized input homs with one natural inverse of the product map -/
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
abbrev valueAt (X : Model n) := X.val.real .unit
abbrev projections (X Y : Model n) := (first X Y).send.pair (second X Y).send

def inverse (X Y : Model n) : Inverse (projections X Y) :=
  RealizedProduct.inverse (Realization.complete _).fibrant.injective
    (Assembly.binary_complete (Realization.complete _) (Realization.complete _)).fibrant.injective
    (product_equiv X Y)

def multiply (x y z : O) :
    Transform ((valueAt (H x y)).prod (valueAt (H y z))) (valueAt (H x z)) :=
  RealizedProduct.multiplication (inverse (H x y) (H y z)) (D.mul x y z).send

theorem recovers (x y z : O) :
    Same ((projections (H x y) (H y z)).thenMap (multiply D x y z)) (D.mul x y z).send :=
  RealizedProduct.recovers (inverse (H x y) (H y z)) (D.mul x y z).send

theorem system : Tower.Tensor.Binary (A := front O n)
    (Nat.zero_lt_succ n) (baseModel D) PUnit.unit :=
  Tower.Tensor.realized (admissible D) (closed D PUnit.unit)

abbrev intoHom (x y : O) := send (fromHom D x y)

def intoInverse (x y : O) : Inverse (intoHom D x y) :=
  ⟨send (toHom D x y), by unfold intoHom; rw [from_to]; rfl,
    by unfold intoHom; rw [to_from]; rfl⟩

end
end WeakUnits.Cells.Native.Enrichment.Actions
