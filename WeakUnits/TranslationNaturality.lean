module
public import WeakUnits.ImageOfCandidates
public import WeakUnits.ActionSquares

@[expose] public section

/-! # Squares for both actions along a strict map preserving inner markings -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {q : FaceMap S T} {F : Step q A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : p.Marked) (s : V.Recursive) (E : Binary h V (q.map a))
    {i j k : A.X a}
open Labels (arrowAt)

variable (u : U.layer.X (bd x x)) (y : A.X a)

include r s

theorem left_natural :
    Same ((left D u y).thenMap (e.action (bd x y)))
      ((e.action (bd x y)).thenMap (left E (image p u) (F.val a y))) :=
  RealizedProduct.restrict_left
    (a := e.action (bd x x)) (b := e.action (bd x y)) (c := e.action (bd x y))
    (m := multiply D x x y) (m' := multiply E (F.val a x) (F.val a x) (F.val a y))
    (multiplication_natural D r e s E x x y) (image_vertex e u)

theorem right_natural :
    Same ((right D u y).thenMap (e.action (bd y x)))
      ((e.action (bd y x)).thenMap (right E (image p u) (F.val a y))) :=
  RealizedProduct.restrict_right
    (a := e.action (bd y x)) (b := e.action (bd x x)) (c := e.action (bd y x))
    (m := multiply D y x x) (m' := multiply E (F.val a y) (F.val a x) (F.val a x))
    (multiplication_natural D r e s E y x x) (image_vertex e u)

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
