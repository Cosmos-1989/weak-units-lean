module
public import WeakUnits.RowFunctorBeads

@[expose] public section

/-! # The map on the strict fibres is the functor induced by the first row -/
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
def inner (x y : A.X PUnit.unit) :
    Arrow (hom r x y) (hom s (F.val .unit x) (F.val .unit y)) :=
  Shift.Homs.action r (Nat.le_of_eq (Nat.add_comm 1 n)) s (Strict.inner e) x y

theorem post {m : Nat} (u : Arrow U (atLevel (root r) m)) :
    asLeg (u.seq (action (total r s e) m)) =
      (asLeg u).seq (pull (Decoding.marked (total r s e)) m) :=
  (read_comp (own U) (diagram (root r) m) (diagram (root s) m) u _).trans
    (congrArg (Marking.Hom.seq (asLeg u)) (read_map (diagram (root r) m) (diagram (root s) m)
      (pull (Decoding.marked (total r s e)) m)))

theorem vertices (U : Model n) (x : A.X PUnit.unit) :
    (Endpoints.name r U x).seq (action (total r s e) 0) =
      Endpoints.name s U (F.val PUnit.unit x) := by
  apply asLeg_inj
  rw [post,Endpoints.as_name,on_object,Endpoints.as_name]

theorem inner_view (p : Arrow U (hom r x y)) :
    Shift.view (p.seq (inner r s e x y)) =
      (Shift.view p).seq (Labels.arrowAt (Strict.inner e) (bd x y)) :=
  Shift.Homs.action_view r (Nat.le_of_eq (Nat.add_comm 1 n)) s (Strict.inner e) p

theorem edges (p : Arrow U (hom r x y)) :
    (p.seq (inc r x y)).seq (action (total r s e) 1) =
      (p.seq (inner r s e x y)).seq (inc s (F.val PUnit.unit x) (F.val PUnit.unit y)) := by
  apply asLeg_inj
  rw [post,Endpoints.edge,on_bead,Endpoints.edge,inner_view]
  rfl

end
end WeakUnits.Cells.Native.ModelFor.RowNaturality
