module
public import WeakUnits.SuccessiveAssociativity

@[expose] public section

/-! # Translations on the actual recursive targets of the hom objects -/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Products (binary first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same Inverse together)
open Pasting (HEquiv)
noncomputable section
variable {n : Nat} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {X Y Z : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
abbrev obj (P : Chosen n) (X : Model n) := (P X).obj.obj (theta n).pt
abbrev name (P : Chosen n) (p : Vertex X) : (obj P X).obj 0 :=
  ((P X).compare.val (theta n).pt).app (point p)

variable (p : Vertex (H x x)) (y : O)

def precompose : Transform (P (H x y)).obj (P (H x y)).obj :=
  RealizedProduct.left (inverse h (H x x) (H x y)) (entry M (D.mul x x y)) (name P p)

def postcompose : Transform (P (H y x)).obj (P (H y x)).obj :=
  RealizedProduct.right (inverse h (H y x) (H x x)) (entry M (D.mul y x x)) (name P p)

theorem left_square :
    Same ((Actions.precompose D p y).thenMap (P (H x y)).compare)
      ((P (H x y)).compare.thenMap (precompose h D p y)) :=
  RealizedProduct.restrict_left (intertwines h D x x y) (x := point p) rfl

theorem right_square :
    Same ((Actions.postcompose D p y).thenMap (P (H y x)).compare)
      ((P (H y x)).compare.thenMap (postcompose h D p y)) :=
  RealizedProduct.restrict_right (intertwines h D y x x) (y := point p) rfl

theorem left_iff :
    (∀ t, HEquiv (left D p y t)) ↔ Pointwise (precompose h D p y) :=
  (Iff.intro (fun e t => HEquiv.transport (Actions.left_at D p y t).symm (e t))
    (fun e t => HEquiv.transport (Actions.left_at D p y t) (e t))).trans
      (test_square (P (H x y)).weak (P (H x y)).weak (left_square h D p y))

theorem right_iff :
    (∀ t, HEquiv (right D p y t)) ↔ Pointwise (postcompose h D p y) :=
  (Iff.intro (fun e t => HEquiv.transport (Actions.right_at D p y t).symm (e t))
    (fun e t => HEquiv.transport (Actions.right_at D p y t) (e t))).trans
      (test_square (P (H y x)).weak (P (H y x)).weak (right_square h D p y))

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
