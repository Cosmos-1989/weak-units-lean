module
public import WeakUnits.OneActionIdentity

@[expose] public section

/-! # Transport of identity classes along natural homotopy equivalences -/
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

open RealizedProduct (Inverse)

theorem identity_square {C : Cat} {M N : Pre C} {f : Transform M N}
    {u : Transform M M} {v : Transform N N}
    (b : Inverse f) (c : Same (u.thenMap f) (f.thenMap v)) :
    Same u (Transform.id _) ↔ Same v (Transform.id _) := by
  have l : Same (f.thenMap b.map) (Transform.id M) := b.left
  have d : Same (b.map.thenMap f) (Transform.id N) := b.right
  constructor
  · intro h
    have g := (c.symm.trans (h.post f)).pre b.map
    exact (d.post v).symm.trans (g.trans d)
  intro h
  have g := (c.trans (h.pre f)).post b.map
  exact (l.pre u).symm.trans (g.trans l)

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
