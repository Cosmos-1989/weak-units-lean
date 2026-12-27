module
public import WeakUnits.NativeFunctor
public import WeakUnits.GlobeCollapses

@[expose] public section

/-! # Suspending globes and computing the positive maps on cells -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

namespace String
variable {l m u : Nat}

variable {p : Step f A A'} (q : Map p.next N M)

def point (N : System A.next W) (t : A.X a) : String N a (pt J) where
  node _ _ := t
  cell j := Fin.elim0 j

def bead {b : A.Ends} (v : (N.atShape x).X b) : String N b.wall (susp x) where
  node k _ := match k with
    | 0 => b.src
    | _+1 => b.tgt
  cell j := by
    obtain rfl : j = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    exact v

theorem point_map (t : A.X a) : map q (point N t) = point M (p.val a t) :=
  ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

theorem bead_map {b : A.Ends} (v : (N.atShape x).X b) :
    map q (bead v) = bead (N := M) (x := x) ((q.atShape x).val b v) := by
  refine ext ?_ ?_
  · intro k hk
    cases k <;> rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    rfl

end String

namespace FourNerve
open Native.String (bead point)
open Disks (globes)
variable {U V : Four.{0}} (u : StrictMap U V)

abbrev onDisk (U : Four.{0}) (i : Fin 4) := ((nerve U).obj ((globes 4).upper i)).obj 0

variable (U) in
def j₁ {b} (t : U.one.X b) : onDisk U 0 :=
  bead (N := first U) (x := (theta 3).pt) (point (second U) t)

variable (U) in
def j₂ {b} (t : U.two.X b) : onDisk U 1 :=
  bead (N := first U) (bead (N := second U) (x := (theta 2).pt) (point (third U) t))

variable (U) in
def j₃ {b} (t : U.three.X b) : onDisk U 2 :=
  bead (N := first U) (bead (N := second U)
    (bead (N := third U) (x := (theta 1).pt) (point (last U) t)))

variable (U) in
def j₄ {b} (t : U.four.X b) : onDisk U 3 :=
  bead (N := first U) (bead (N := second U) (bead (N := third U)
    (bead (N := last U) (x := (theta 0).pt) t)))

end FourNerve
end Native
end
end WeakUnits.Cells
