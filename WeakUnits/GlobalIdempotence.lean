module
public import WeakUnits.ConstantFamilies
public import WeakUnits.CancellationByUnits

@[expose] public section

/-! # Idempotence of each natural translation in the mapping space -/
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

open RealizedProduct (fixed fixed_class fixed_post)
variable (p : U.layer.X (bd x x))

include r

theorem idempotence_iff :
    (spaceAt U x x).cls (((left D p x).val (theta n).pt).app (vertex U p)) =
      (spaceAt U x x).cls (vertex U p) ↔ Idempotent (U := U) h p := by
  have c := ((compares_left D p x (theta n).pt).vertices (vertex U p)).trans
    (lambda_class r D p p)
  rw [c]
  exact classes r _ _ _

theorem constant_square (e : Idempotent (U := U) h p) (Y : Pre (theta n)) :
    let f := fixed Y (X := H U x x) (vertex U p)
    Same ((f.pair f).thenMap (multiply D x x x)) f := by
  intro f
  change Same (f.thenMap (left D p x)) f
  unfold f
  erw [fixed_post Y (X := H U x x) (vertex U p) (left D p x)]
  exact fixed_class Y ((idempotence_iff D r p).mpr e)

theorem left_square (e : Idempotent (U := U) h p) (y : A.X a) :
    Same ((left D p y).thenMap (left D p y)) (left D p y) := by
  let f := fixed (H U x y) (X := H U x x) (vertex U p)
  let g := Transform.id (H U x y)
  exact ((associative D r x x x y).symm.pre ((f.pair f).pair g)).trans
    (((constant_square D r p e _).fst g).post (multiply D x x y))

theorem right_square (e : Idempotent (U := U) h p) (y : A.X a) :
    Same ((right D p y).thenMap (right D p y)) (right D p y) := by
  let f := fixed (H U y x) (X := H U x x) (vertex U p)
  let g := Transform.id (H U y x)
  exact ((associative D r y x x x).pre ((g.pair f).pair f)).trans
    (((constant_square D r p e _).snd g).post (multiply D y x x))

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
