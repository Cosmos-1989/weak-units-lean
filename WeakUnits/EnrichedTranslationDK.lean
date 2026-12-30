module
public import WeakUnits.SelectorProductLegs

@[expose] public section

/-! # Strict selector composites test each realized translation -/
namespace WeakUnits.Cells.Native.Enrichment.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open J (walking)
open Pasting (HEquiv)
open Pasting.Translation (Test IsPoint product_test test_iff)
open Globular.Products (onArrows projections)
variable {X Y : Model n} {t : (theta n).Obj}
variable {O : Type} {F : O → O → Model n} (D : Operation F) {x : O}
    {p : Vertex (F x x)} {f : Arrow (walking n) (F x x)} (h : Hits f p)
include h in
theorem left_test (y : O) (t : (theta n).Obj) :
    HEquiv (left D p y t) ↔
      HEquiv (((bindLeft f (F x y)).seq (D.mul x x y)).send.val t) := by
  rw [Globular.Arrow.compose]
  have k := product_equiv (F x x) (F x y) t
  refine (test_iff k ((D.mul x x y).send.val t) (visit p t)).symm.trans ?_
  refine product_test k ((bindLeft f (F x y)).send.val t) ((first (walking n) (F x y)).send.val t)
    (f.send.val t) (visit (baseVertex n) t) (pointlike n t)
    (congrArg _ (on_visit h t)) ?_ ?_
  · exact congrArg (fun m => Transform.val m t) (left_fixed f (F x y))
  · have v := congrArg (fun m => Transform.val m t) (left_free f (F x y))
    exact (congrArg (fun u => HEquiv (Pasting.Coordinates.joint
      ((first (walking n) (F x y)).send.val t) u)) v).mpr
        (product_equiv (walking n) (F x y) t)

include h in
theorem right_test (y : O) (t : (theta n).Obj) :
    HEquiv (right D p y t) ↔
      HEquiv (((bindRight f (F y x)).seq (D.mul y x x)).send.val t) := by
  rw [Globular.Arrow.compose]
  have k := Pasting.Translation.flip (product_equiv (F y x) (F x x) t)
  refine (test_iff k ((D.mul y x x).send.val t) (visit p t)).symm.trans ?_
  refine product_test k ((bindRight f (F y x)).send.val t) ((second (F y x) (walking n)).send.val t)
    (f.send.val t) (visit (baseVertex n) t) (pointlike n t)
    (congrArg _ (on_visit h t)) ?_ ?_
  · exact congrArg (fun m => Transform.val m t) (right_fixed f (F y x))
  · have v := congrArg (fun m => Transform.val m t) (right_free f (F y x))
    exact (congrArg (fun u => HEquiv (Pasting.Coordinates.joint
      ((second (F y x) (walking n)).send.val t) u)) v).mpr
        (Pasting.Translation.flip (product_equiv (F y x) (walking n) t))

end
end WeakUnits.Cells.Native.Enrichment.Selection
