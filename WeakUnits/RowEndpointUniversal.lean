module
public import WeakUnits.RowEndpointArrows

@[expose] public section

/-! # Fixed-endpoint arrows represent the points of the hom model -/
namespace WeakUnits.Cells.Native.ModelFor.Endpoints
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {s t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
theorem source (p : Arrow U (hom r x y)) :
    (p.seq (inc r x y)).seq (alongFace (root r) (pick (0 : Fin 2))) = name r U x := by
  apply asLeg_inj
  rw [asLeg_face,edge,left,as_name]

theorem target (p : Arrow U (hom r x y)) :
    (p.seq (inc r x y)).seq (alongFace (root r) (pick (1 : Fin 2))) = name r U y := by
  apply asLeg_inj
  rw [asLeg_face,edge,right,as_name]

variable (p : Arrow U (atLevel (root r) 1))
    (l : p.seq (alongFace (root r) (pick (0 : Fin 2))) = name r U x)
    (k : p.seq (alongFace (root r) (pick (1 : Fin 2))) = name r U y)

def restrict : Arrow U (hom r x y) :=
  Shift.lift r.tail (by change 0+1+n ≤ n+1; omega) (lift r (asLeg p)
    ((asLeg_face p (pick (0 : Fin 2))).symm.trans ((congrArg asLeg l).trans (as_name r U x)))
    ((asLeg_face p (pick (1 : Fin 2))).symm.trans ((congrArg asLeg k).trans (as_name r U y))))

include l k in
theorem factor : (restrict r p l k).seq (inc r x y) = p := by
  apply asLeg_inj
  rw [edge,restrict,Shift.view_lift,incl_lift]

end
end WeakUnits.Cells.Native.ModelFor.Endpoints
