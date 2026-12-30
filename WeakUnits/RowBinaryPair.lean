module
public import WeakUnits.RowEndpointUniversal

@[expose] public section

/-! # The length-two simplex obtained by the Segal property from two generalized hom elements -/
namespace WeakUnits.Cells.Native.ModelFor.RowProduct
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
open ModelFor.Endpoints (hom inc name source target edge as_name)
open Unital.Extension.Pin (segment unitStep)
open Rect.Prolong.Tables (Face)
open ModelFor.Spine (act Value edgeAt)
variable (p : Arrow U (hom r x y)) (q : Arrow U (hom r y z))
def vertices (x y z : A.X PUnit.unit) : Fin 3 → Arrow U (atLevel (root r) 0) :=
  Fin.cases (Endpoints.name r U x) (Fin.cases (Endpoints.name r U y) (fun _ => Endpoints.name r U z))

def sides : Fin 2 → Arrow U (atLevel (root r) 1) :=
  Fin.cases (p.seq (inc r x y)) (fun _ => q.seq (inc r y z))

theorem start (i : Fin 2) :
    (sides r p q i).seq (alongFace (root r) (pick (0 : Fin 2))) = vertices r x y z i.castSucc := by
  refine Fin.cases (Endpoints.source r p) (fun j => ?_) i
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact Endpoints.source r q

theorem finish (i : Fin 2) :
    (sides r p q i).seq (alongFace (root r) (pick (1 : Fin 2))) = vertices r x y z i.succ := by
  refine Fin.cases (Endpoints.target r p) (fun j => ?_) i
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact Endpoints.target r q

def triangle : Arrow U (atLevel (root r) 2) :=
  Spine.strict (vertices r x y z) (sides r p q) (start r p q) (finish r p q)

theorem corner (i : Fin 3) :
    (triangle r p q).seq (alongFace (root r) (pick i)) = vertices r x y z i :=
  Spine.restrict_vertex _ _ (start r p q) (finish r p q) i

theorem leg (i : Fin 2) :
    (triangle r p q).seq (alongFace (root r) (unitStep i)) = sides r p q i :=
  Spine.restrict_edge _ _ (start r p q) (finish r p q) i

end
end WeakUnits.Cells.Native.ModelFor.RowProduct
