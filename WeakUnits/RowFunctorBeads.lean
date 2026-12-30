module
public import WeakUnits.RowEndpointUniversal
public import WeakUnits.FibreFunctoriality

@[expose] public section

/-! # The row maps on specified objects and arrows are the outer and inner parts of a strict functor -/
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
def total : Arrow (root r) (root s) := Globular.Arrow.pack e

theorem decode_total : Decoding.marked (total r s e) = Labels.arrowAt e PUnit.unit := by
  apply Marking.Hom.ext
  change (total r s e).read.onNerve.mor PUnit.unit = _
  unfold total
  erw [Globular.Arrow.read_pack]
  rfl

theorem on_object (x : A.X PUnit.unit) :
    (Endpoints.constant r (D := D) x).seq (pull (Decoding.marked (total r s e)) 0) =
      Endpoints.constant s (F.val PUnit.unit x) := by
  rw [decode_total]
  exact Marking.Hom.ext (Mor.ext fun _ _ _ => String.ext (fun _ _ => rfl)
    (fun i => Fin.elim0 i))

theorem on_bead (p : Marking.Hom D (W.marks (bd x y))) :
    (Endpoints.includeEdge r p).seq (pull (Decoding.marked (total r s e)) 1) =
      Endpoints.includeEdge s (x := F.val PUnit.unit x) (y := F.val PUnit.unit y)
        (p.seq (Labels.arrowAt (Strict.inner e) (bd x y))) := by
  rw [decode_total]
  exact Marking.Hom.ext (Mor.ext fun t _ v =>
    String.bead_map q.onNerve ((p.map.val t).app v))

end
end WeakUnits.Cells.Native.ModelFor.RowNaturality
