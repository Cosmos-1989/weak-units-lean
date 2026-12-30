module
public import WeakUnits.RowZeroValues

@[expose] public section

/-! # The strict zeroth row is a sum of copies of the terminal strict model -/
namespace WeakUnits.Cells.Native.ModelFor.DiscreteRow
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
open ModelFor.Spine (start zero_start)
open ModelFor.Endpoints (constant)
variable (f : A.X PUnit.unit → Arrow (J.singleton n) U)
def desc : Arrow (atLevel (root r) 0) U :=
  map (diagram (root r) 0) (own U) (labels r f)

theorem read_point (u : Arrow (atLevel (root r) 0) U) (x : A.X PUnit.unit) :
    Decoding.marked ((Endpoints.name r (J.singleton n) x).seq u) =
      (Endpoints.constant r x).seq (read (diagram (root r) 0) (own U) u) :=
  (read_comp (own (J.singleton n)) (diagram (root r) 0) (own U)
    (Endpoints.name r (J.singleton n) x) u).trans
      (congrArg (fun a => Marking.Hom.seq a (read (diagram (root r) 0) (own U) u))
        (Endpoints.as_name r _ x))

theorem restriction (x : A.X PUnit.unit) :
    (Endpoints.name r (J.singleton n) x).seq (desc r f) = f x := by
  apply marked_inj
  rw [read_point,desc,read_map,point]

theorem joint {u v : Arrow (atLevel (root r) 0) U}
    (e : ∀ x, (Endpoints.name r (J.singleton n) x).seq u =
      (Endpoints.name r (J.singleton n) x).seq v) : u = v := by
  apply read_inj (diagram (root r) 0) (own U)
  exact detect r fun x => (read_point r u x).symm.trans
    ((congrArg Decoding.marked (e x)).trans (read_point r v x))

end
end WeakUnits.Cells.Native.ModelFor.DiscreteRow
