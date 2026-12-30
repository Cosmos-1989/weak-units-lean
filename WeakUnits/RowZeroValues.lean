module
public import WeakUnits.RowEndpointUniversal

@[expose] public section

/-! # Extending a family of points to the entire zeroth row -/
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
def labels : Marking.Hom (marks (root r) 0) (Decoding.weakUnits U) where
  map := {
    val := fun t => ⟨fun v => ((Decoding.marked (f (start W t v))).map.val t).app
      (m := 0) (ModelFor.name t),fun _ _ => rfl⟩
    natural := by
      intro s t k g p v
      let u := Decoding.marked (f (start W t v))
      have q := u.map.natural (n := 0) g p (ModelFor.name t)
      exact (congrArg ((u.map.val s).app (m := 0))
        ((terminal_values (initial n) (J.fits n) PUnit.unit s).2.elim _ _)).trans q }
  keep i t _ := (Decoding.marked (f (start W _ t))).keep i (ModelFor.name _)
    (terminal_marks (initial n) (J.fits n) PUnit.unit i _)

theorem point (x : A.X PUnit.unit) :
    (Endpoints.constant r (D := Decoding.weakUnits (J.singleton n)) x).seq (labels r f) =
      Decoding.marked (f x) := by
  apply Marking.Hom.ext
  refine Mor.ext fun t k v => ?_
  exact congrArg (((Decoding.marked (f x)).map.val t).app (m := 0))
    ((terminal_values (initial n) (J.fits n) PUnit.unit t).2.elim _ _)

theorem detect {u v : Marking.Hom (marks (root r) 0) (Decoding.weakUnits U)}
    (d : ∀ x, (Endpoints.constant r (D := Decoding.weakUnits (J.singleton n)) x).seq u =
      (Endpoints.constant r x).seq v) : u = v := by
  apply Marking.Hom.ext
  refine Mor.ext fun t k w => ?_
  have e := congrArg (fun m : Marking.Hom (Decoding.weakUnits (J.singleton n))
    (Decoding.weakUnits U) => (m.map.val t).app (m := k) (ModelFor.name t)) (d (start W t w))
  exact (congrArg ((u.map.val t).app (m := k)) (zero_start w)).symm.trans
    (e.trans (congrArg ((v.map.val t).app (m := k)) (zero_start w)))

end
end WeakUnits.Cells.Native.ModelFor.DiscreteRow
