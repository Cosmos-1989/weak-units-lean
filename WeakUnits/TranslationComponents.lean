module
public import WeakUnits.TranslationHomotopies

@[expose] public section

/-! # Values of the two actual translations on endomorphism classes -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Pasting.Translation (Test)
open Labels.Arrays (WeakAt)
variable {x : A.X a} {p : U.layer.X (bd x x)}

open Pasting (HEquiv)
open Pasting.Translation (evaluate test_iff flip)
open Pasting.Coordinates (joint)

open Pasting (Homotopic)
open Labels (entry ClassOf)
open Labels.Arrays (left_value right_value)
variable {y : A.X a} (r : U.Recursive) (D : Binary h U a)

abbrev vertex {S : Signature B d w} (X : Tower w S n) {i : B} (z : X.layer.X i) :=
  entry X.marks (name X z)

abbrev spaceAt (U : Tower w A.next n) (x y : A.X a) :=
  (U.real (bd x y)).obj (theta n).pt

include r in
theorem lambda_class (p : U.layer.X (bd x x)) (v : U.layer.X (bd x y)) :
    (spaceAt U x y).cls ((lambda D p y (theta n).pt).app (vertex U v)) =
      (spaceAt U x y).cls (vertex U (U.layer.op (high h x x y) p v)) := by
  have c := (diagram_iff r).mp D.toDiagram
  refine ((lambda_comparison r D c p y (theta n).pt).vertices _).trans ?_
  refine (left_value h c r.products (x := x) (y := y) (name U p) (name U v)).trans ?_
  exact congrArg (fun z => (spaceAt U x y).cls (entry U.marks (a := bd x y) z))
    (named_product (R := U) (high h x x y) p v)

include r in
theorem rho_class (p : U.layer.X (bd x x)) (v : U.layer.X (bd y x)) :
    (spaceAt U y x).cls ((rho D p y (theta n).pt).app (vertex U v)) =
      (spaceAt U y x).cls (vertex U (U.layer.op (high h y x x) v p)) := by
  have c := (diagram_iff r).mp D.toDiagram
  refine ((rho_comparison r D c p y (theta n).pt).vertices _).trans ?_
  refine (right_value h c r.products (x := y) (y := x) (name U v) (name U p)).trans ?_
  exact congrArg (fun z => (spaceAt U y x).cls (entry U.marks (a := bd y x) z))
    (named_product (R := U) (high h y x x) v p)

theorem injective_of_equiv {X Y : Pasting.Simp} {f : Pasting.Map X Y} (k : HEquiv f) :
    Function.Injective f.components := by
  intro s t
  exact Quotient.inductionOn₂ s t fun x y => k.one (x := x) (y := y)

end
end WeakUnits.Cells.Native.Tower.Tensor
