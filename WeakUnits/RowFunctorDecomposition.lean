module
public import WeakUnits.RowFunctorFaces
public import WeakUnits.FibreDKCriterion

@[expose] public section

/-! # Every strict arrow between positive-dimensional towers has its actual object and hom action -/
namespace WeakUnits.Cells.Native.ModelFor.RowNaturality
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
open ModelFor.Endpoints (hom inc)
open ModelFor.Horizontal (action pull)
open Tower (Strict)
variable {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
    {F : Step (FaceMap.ident (initial (n+1))) A B}
    {q : Strict F.next W V} (e : (Strict.step (h := h) F q).Marked)
abbrev Underlying (A B : Layer (initial (n+1))) (W : Tower (n+1) A.next n)
    (V : Tower (n+1) B.next n) (h : 0 < n+1) :=
  Strict (FaceMap.ident (initial (n+1))) (Tower.step h A W) (Tower.step h B V)

def tail (u : Underlying A B W V h) : Strict (Tower.Coord.head u).next W V := by
  cases u with
  | step F q => exact q

theorem parts (u : Underlying A B W V h) :
    Strict.step (h := h) (Tower.Coord.head u) (tail u) = u := by
  cases u
  rfl

variable (u : Arrow (root r) (root s))

abbrev objects (u : Arrow (root r) (root s)) : A.X .unit → B.X .unit :=
  (Tower.Coord.head u.read).val .unit

theorem marked :
    (Strict.step (h := h) (Tower.Coord.head u.read) (tail u.read)).Marked :=
  (parts (h := h) u.read).symm ▸ (show u.read.Marked from u.marked)

theorem reconstruct : total r s (marked r s u) = u := by
  apply Globular.Arrow.ext
  unfold total
  erw [Globular.Arrow.read_pack]
  exact parts u.read

def homMap (x y : A.X PUnit.unit) : Arrow (hom r x y) (hom s (objects r s u x) (objects r s u y)) :=
  inner r s (marked r s u) x y

end
end WeakUnits.Cells.Native.ModelFor.RowNaturality
