module
public import WeakUnits.RealizedTriple

@[expose] public section

/-! # Associativity in the entire mapping space of three composable homs -/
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

variable (i j k l : A.X a)

def leftAssociated : Transform (triple U i j k l) (H U i l) :=
  let L := (H U i j).prod (H U j k)
  (((L.fst (H U k l)).thenMap (multiply D i j k)).pair
    (L.snd (H U k l))).thenMap (multiply D i k l)

def rightAssociated : Transform (triple U i j k l) (H U i l) :=
  let L := (H U i j).prod (H U j k)
  let e := L.fst (H U k l)
  let p := e.thenMap ((H U i j).fst (H U j k))
  let q := e.thenMap ((H U i j).snd (H U j k))
  (p.pair ((q.pair (L.snd (H U k l))).thenMap (multiply D j k l))).thenMap (multiply D i j l)

include r in
/-- One homotopy class on the triple product, with all shapes
and simplicial parameters simultaneous. -/
theorem associative :
    Same (leftAssociated D i j k l) (rightAssociated D i j k l) := by
  apply (Entire.into_equiv (f := assemble U i j k l) (triple_equivalence U i j k l r)
    (Realization.complete (U.marks (bd i l))).fibrant.injective).one
  exact assoc_on_images D r (i := i) (j := j) (k := k) (l := l)
    (leg U i j k l 0) (leg U i j k l 1) (leg U i j k l 2)

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
