module
public import WeakUnits.EnrichedMultiplicationNaturality

@[expose] public section

/-! # The image of any weak unit gives a well-defined idempotent endomorphism -/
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
def onArrows₀ (a : Class (A.hom x y)) : Class (B.hom (F.obj x) (F.obj y)) :=
  ((F.arr x y).send.val (theta n).pt).components a

theorem image_rep (p : Vertex (A.hom x y)) :
    F.onArrows₀ (rep p) = rep (app (F.arr x y) p) :=
  congrArg (Actions.obj (B.hom (F.obj x) (F.obj y))).cls (on_point (F.arr x y) p)

theorem on_mult (p : Class (A.hom x y)) (q : Class (A.hom y z)) :
    F.onArrows₀ (Actions.mult A.op p q) = Actions.mult B.op (F.onArrows₀ p) (F.onArrows₀ q) := by
  refine Quotient.inductionOn p fun s => Quotient.inductionOn q fun t => ?_
  exact (Theta.Direct.Interval.component (F.natural x y z) (theta n).pt).vertices (s,t)

def image (x : A.O) := F.onArrows₀ (identity A x)

theorem idempotent (x : A.O) :
    Actions.mult B.op (F.image x) (F.image x) = F.image x :=
  (F.on_mult (identity A x) (identity A x)).symm.trans
    (congrArg (F.onArrows₀ (x := x) (y := x)) (Actions.left_id A.op (A.units x).choose_spec (identity A x)))

theorem candidate (p : Vertex (A.hom x x)) (e : Weak A.op p) :
    F.image x = rep (app (F.arr x x) p) :=
  (congrArg (F.onArrows₀ (x := x) (y := x)) ((Actions.is_identity (A := A) (x := x) p).mpr e).symm).trans
    (F.image_rep p)

end Multiplicative
end
end WeakUnits.Cells.Native.Enrichment
