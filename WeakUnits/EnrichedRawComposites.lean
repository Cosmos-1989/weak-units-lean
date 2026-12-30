module
public import WeakUnits.EnrichedMultiplicative

@[expose] public section

/-! # Effect on the strict product of homs and on its realization -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
open Selection (on_point)
variable {A B C : Category n} {x y z : A.O}
open Actions (Class rep mult identity valueAt)
variable {M : Model n}
namespace Multiplicative
open Globular.Products (onArrows)
open Actions (multiply)
variable (F : Multiplicative A B)
theorem pair_identity (X Y : Model n) :
    pair (first X Y) (second X Y) = Globular.Arrow.id (binary X Y) := by
  have d := Globular.Products.eta (Globular.Arrow.id (binary X Y))
  rw [Enrichment.left_id,Enrichment.left_id] at d
  exact d

theorem multiplication (x y z : A.O) :
    (A.op.mul x y z).seq (F.arr x z) =
      (onArrows (F.arr x y) (F.arr y z)).seq (B.op.mul (F.obj x) (F.obj y) (F.obj z)) := by
  have e := F.mult (x := x) (y := y) (z := z)
    (first (A.hom x y) (A.hom y z)) (second _ _)
  rw [pair_identity,Enrichment.left_id] at e
  exact e

theorem square (x y z : A.O) :
    (A.op.mul x y z).send.thenMap (F.arr x z).send =
      (onArrows (F.arr x y) (F.arr y z)).send.thenMap
        (B.op.mul (F.obj x) (F.obj y) (F.obj z)).send :=
  (Globular.Arrow.compose _ _).symm.trans ((congrArg Globular.Arrow.send (F.multiplication x y z)).trans
    (Globular.Arrow.compose _ _))

theorem pullback {X Y Z W : Model n} (f : Arrow X Z) (g : Arrow Y W) :
    (Actions.projections X Y).thenMap (together f.send g.send) =
      (onArrows f g).send.thenMap (Actions.projections Z W) :=
  (Globular.Products.natural f g).symm

end Multiplicative
end
end WeakUnits.Cells.Native.Enrichment
