module
public import WeakUnits.EnrichedClassOperations

@[expose] public section

/-! # A weak unit represents an identity on all classes, and this class characterizes weak units -/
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
variable {p q : Vertex (H x x)}

theorem left_id (u : Weak D p) (b : Class (H x y)) : mult D (rep p) b = b := by
  refine Quotient.inductionOn b fun v => ?_
  have e := (Rect.Direct.component (p := precompose D p y) (q := Transform.id _)
    (((identity_iff D p).mp u).1 y) (theta n).pt).vertices v
  exact (congrArg (fun a => (obj (H x y)).cls (compose D a v))
    (fixed_at (N := valueAt (H x y)) (M := valueAt (H x x)) (point p) v).symm).trans e

theorem right_id (u : Weak D p) (b : Class (H y x)) : mult D b (rep p) = b := by
  refine Quotient.inductionOn b fun v => ?_
  have e := (Rect.Direct.component (p := postcompose D p y) (q := Transform.id _)
    (((identity_iff D p).mp u).2 y) (theta n).pt).vertices v
  exact (congrArg (fun a => (obj (H y x)).cls (compose D v a))
    (fixed_at (N := valueAt (H y x)) (M := valueAt (H x x)) (point p) v).symm).trans e

theorem same_unit (u : Weak D p) (v : Weak D q) : rep q = rep p :=
  (left_id D u (rep q)).symm.trans (right_id D v (rep p))

theorem unit_iff (u : Weak D p) : Weak D q ↔ rep q = rep p := by
  refine ⟨same_unit D u,fun e => (identity_iff D q).mpr ?_⟩
  obtain ⟨l,r⟩ := (identity_iff D p).mp u
  exact ⟨fun y => (((RealizedProduct.fixed_class (valueAt (H x y))
    (X := valueAt (H x x)) e).fst (Transform.id _)).post (multiply D x x y)).trans (l y),
    fun y => (((RealizedProduct.fixed_class (valueAt (H y x))
      (X := valueAt (H x x)) e).snd (Transform.id _)).post (multiply D y x x)).trans (r y)⟩

end
end WeakUnits.Cells.Native.Enrichment.Actions
