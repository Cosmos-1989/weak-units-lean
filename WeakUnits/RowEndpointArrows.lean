module
public import WeakUnits.RowEndpointFactor
public import WeakUnits.FibreComposition

@[expose] public section

/-! # Strict inclusion of each hom model into the first row -/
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
abbrev hom (x y : A.X PUnit.unit) : Model n :=
  H r (by change 0+1+n ≤ n+1; omega) x y

abbrev presentation (x y : A.X PUnit.unit) : ModelFor (W.marks (bd x y)) :=
  fibre r.tail (by change 0+1+n ≤ n+1; omega) (bd x y)

def inc (x y : A.X PUnit.unit) : Arrow (hom r x y) (atLevel (root r) 1) :=
  map (presentation r x y) (diagram (root r) 1) (includeEdge r (Marking.Hom.unit _))

def name (U : Model n) (x : A.X PUnit.unit) : Arrow U (atLevel (root r) 0) :=
  map (own U) (diagram (root r) 0) (constant r x)

theorem as_name (U : Model n) (x : A.X PUnit.unit) : asLeg (name r U x) = constant r x :=
  read_map (own U) (diagram (root r) 0) _

theorem name_comp (p : Arrow T U) (x : A.X PUnit.unit) :
    p.seq (name r U x) = name r T x := by
  apply asLeg_inj
  refine (read_comp (own T) (own U) (diagram (root r) 0) p (name r U x)).trans ?_
  exact (congrArg (Marking.Hom.seq (read (own T) (own U) p)) (as_name r U x)).trans
    (as_name r T x).symm

theorem edge (p : Arrow U (hom r x y)) :
    asLeg (p.seq (inc r x y)) = includeEdge r (Shift.view p) := by
  let C := presentation r x y
  let v := includeEdge r (Marking.Hom.unit (W.marks (bd x y)))
  refine (read_comp (own U) C (diagram (root r) 1) p (inc r x y)).trans ?_
  exact congrArg (Marking.Hom.seq (read (own U) C p)) (read_map C (diagram (root r) 1) v)

theorem cancel {p q : Arrow U (hom r x y)} (e : p.seq (inc r x y) = q.seq (inc r x y)) :
    p = q :=
  Shift.view_inj (incl_inj r ((edge r p).symm.trans ((congrArg asLeg e).trans (edge r q))))

end
end WeakUnits.Cells.Native.ModelFor.Endpoints
