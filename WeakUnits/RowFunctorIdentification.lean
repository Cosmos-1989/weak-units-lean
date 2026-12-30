module
public import WeakUnits.RowFunctorDecomposition

@[expose] public section

/-! # Geometric and algebraic descriptions of the functor on each hom object agree -/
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
variable (u : Arrow (root r) (root s))

theorem names (x : A.X PUnit.unit) :
    (Endpoints.name r U x).seq (action u 0) = Endpoints.name s U (objects r s u x) :=
  (congrArg (fun b => (Endpoints.name r U x).seq (action b 0)) (reconstruct r s u)).symm.trans
    (vertices r s (marked r s u) U x)

theorem square (p : Arrow U (hom r x y)) :
    (p.seq (inc r x y)).seq (action u 1) =
      (p.seq (homMap r s u x y)).seq (inc s (objects r s u x) (objects r s u y)) :=
  (congrArg (fun b => (p.seq (inc r x y)).seq (action b 1)) (reconstruct r s u)).symm.trans
    (edges r s (marked r s u) p)

theorem left_unit {X Y : Model n} (p : Arrow X Y) : (Globular.Arrow.id _).seq p = p := by
  apply Globular.Arrow.ext
  rw [Globular.Arrow.read_seq,Globular.Arrow.read_id]
  exact Strict.left p.read

theorem map_inc (x y : A.X PUnit.unit) :
    (inc r x y).seq (action u 1) =
      (homMap r s u x y).seq (inc s (objects r s u x) (objects r s u y)) := by
  have w := square r s u (x := x) (y := y) (Globular.Arrow.id _)
  rw [left_unit,left_unit] at w
  exact w

theorem unique (p : Arrow U (hom r x y))
    (v : Arrow U (hom s (objects r s u x) (objects r s u y)))
    (w : v.seq (inc s (objects r s u x) (objects r s u y)) =
      (p.seq (inc r x y)).seq (action u 1)) : v = p.seq (homMap r s u x y) :=
  Endpoints.cancel s (w.trans (square r s u p))

end
end WeakUnits.Cells.Native.ModelFor.RowNaturality
