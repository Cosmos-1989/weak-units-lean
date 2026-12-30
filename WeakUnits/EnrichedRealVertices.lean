module
public import WeakUnits.EnrichedQuasiUnits
public import WeakUnits.EnrichedSelection

@[expose] public section

/-! # Composition on the realized vertices coincides on components with the original multiplication -/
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
open Selection (on_point)
abbrev obj (M : Model n) := (valueAt M).obj (theta n).pt

abbrev compose (p : (obj (H x y)).obj 0) (q : (obj (H y z)).obj 0) :
    (obj (H x z)).obj 0 :=
  ((multiply D x y z).val (theta n).pt).app (p,q)

theorem projections_on_pair (p : Vertex X) (q : Vertex Y) :
    ((projections X Y).val (theta n).pt).app (point (join p q)) = (point p,point q) := by
  change (((first X Y).send.val _).app _,((second X Y).send.val _).app _) = _
  rw [on_point,on_point,Enrichment.fst,Enrichment.snd]
  rfl

theorem compose_points (p : Vertex (H x y)) (q : Vertex (H y z)) :
    (obj (H x z)).cls (compose D (point p) (point q)) =
      (obj (H x z)).cls (point (times D p q)) := by
  have e := (Rect.Direct.component
    (p := (projections (H x y) (H y z)).thenMap (multiply D x y z))
    (q := (D.mul x y z).send) (recovers D x y z) (theta n).pt).vertices (point (join p q))
  change _ = (obj (H x z)).cls (((D.mul x y z).send.val _).app _) at e
  rw [on_point] at e
  unfold compose
  exact (congrArg (fun v => (obj (H x z)).cls (((multiply D x y z).val (theta n).pt).app v))
    (projections_on_pair p q).symm).trans e

end
end WeakUnits.Cells.Native.Enrichment.Actions
