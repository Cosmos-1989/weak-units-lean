module
public import WeakUnits.EnrichedShapeAction

@[expose] public section

/-! # Reconstruction of the tower map and proof that it preserves every mark -/
namespace WeakUnits.Cells.Native.ModelFor.Enriched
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
open ModelFor.Endpoints (presentation)
open Shift.Homs (compose)
open RowProduct (width)
variable {r s} (F : Functor r s)
def lower : Strict (outer F).next W V := (Decoding.full (system F)).choose

theorem decoded : (lower F).onNerve = system F :=
  (Decoding.full (system F)).choose_spec

theorem marked : (lower F).Marked := by
  intro a i t e
  change (V.marks ((outer F).next.map a)).has i
    (((lower F).onNerve.atShape _).val a t)
  rw [decoded]
  exact (component F a.src a.tgt).keep i t e

theorem preserves : (Strict.step (h := h) (outer F) (lower F)).Marked := by
  apply (Strict.marked_iff r s).mpr
  refine ⟨?_,marked F⟩
  intro a x t e
  rw [decoded]
  exact F.unit x t e

def lift : Arrow (root r) (root s) :=
  RowNaturality.total r s (preserves F)

theorem read_lift :
    (lift F).read = Strict.step (h := h) (outer F) (lower F) :=
  Globular.Arrow.read_pack (preserves F)

theorem component_eq (x y : A.X PUnit.unit) :
    Labels.arrowAt (marked F) (bd x y) = component F x y := by
  apply Marking.Hom.ext
  change (lower F).onNerve.mor (bd x y) = _
  rw [decoded]
  exact Mor.ext fun t k v =>
    (((component F x y).map.val t).natural (Pasting.Arrow.drop k) v).symm

end
end WeakUnits.Cells.Native.ModelFor.Enriched
