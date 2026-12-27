module
public import WeakUnits.ThreeLayerNerve

@[expose] public section

/-! # Reading the strict cells of a comparison at three consecutive globes -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Diagram PureSite Thicken
namespace AtThree
open Native.String (point bead)
variable (D : Four.{0})

open Fold.Top (three short two)
variable {D} {Y : Pre (siteCat 3)} (b : Labels D Y)

def edge {w} (x : D.one.X w) : (Y.obj (Fold.small short)).obj 0 :=
  b.app (x := Fold.small short)
    (bead (N := first D) (x := (theta 2).pt) (point (middle D) x))

def plane {w} (x : D.two.X w) : (Y.obj (Fold.small three)).obj 0 :=
  b.app (x := Fold.small three)
    (bead (N := first D) (bead (N := middle D) (x := (theta 1).pt) (point (last D) x)))

def cube {w} (x : D.three.X w) : (Y.obj (Fold.large three)).obj 0 :=
  b.app (x := Fold.large three)
    (bead (N := first D) (bead (N := middle D)
      (bead (N := last D) (b := w) (x := (theta 0).pt) x)))

variable {R : Pre (siteCat 4)} (z : FullLabels D R)

private abbrev single (n : Nat) : (theta (n+1)).Obj := susp (C := theta n) (theta n).pt
private abbrev double (n : Nat) : (theta (n+2)).Obj := susp (C := theta (n+1)) (single n)

theorem read_edge {w} (x : D.one.X w) : edge (truncate z) x =
    z.app (x := Fold.small (Disks.pair 4 1)) (FourNerve.j₁ D x) := by
  apply congrArg (@z.app (Fold.small (Disks.pair 4 1)))
  exact ((include₁ D).bead_eq (x := (theta 2).pt) (point (middle D) x)).trans
    (congrArg (bead (N := FourNerve.first D) (x := (theta 3).pt) (b := w))
      (String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)))

theorem read_plane {w} (x : D.two.X w) : plane (truncate z) x =
    z.app (x := Fold.small (Disks.pair 4 2)) (FourNerve.j₂ D x) := by
  apply congrArg (@z.app (Fold.small (Disks.pair 4 2)))
  refine ((include₁ D).bead_eq (x := single 1) (b := w.wall)
    (bead (N := middle D) (x := (theta 1).pt) (point (last D) x))).trans ?_
  apply congrArg (bead (N := FourNerve.first D) (x := single 2) (b := w.wall))
  exact ((include₂ D).bead_eq (x := (theta 1).pt) (point (last D) x)).trans
    (congrArg (bead (N := FourNerve.second D) (x := (theta 2).pt) (b := w))
      (String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)))

theorem read_cube {w} (x : D.three.X w) : cube (truncate z) x =
    z.app (x := Fold.small (Disks.pair 4 3)) (FourNerve.j₃ D x) := by
  apply congrArg (@z.app (Fold.small (Disks.pair 4 3)))
  let t := bead (N := last D) (x := (theta 0).pt) (b := w) x
  refine ((include₁ D).bead_eq (x := double 0) (b := w.wall.wall)
    (bead (N := middle D) (x := single 0) (b := w.wall) t)).trans ?_
  apply congrArg (bead (N := FourNerve.first D) (x := double 1) (b := w.wall.wall))
  refine ((include₂ D).bead_eq (x := single 0) (b := w.wall) t).trans ?_
  apply congrArg (bead (N := FourNerve.second D) (x := single 1) (b := w.wall))
  exact (Moving.pin (A := D.three) (by decide) (FourNerve.last D)).bead_eq
    (p := Step.ident D.two) (x := (theta 0).pt) (b := w) x

end AtThree

end Native
end
end WeakUnits.Cells
