module
public import WeakUnits.EnrichedFunctorLift

@[expose] public section

/-! # Restriction to the lower strict hom objects recovers the original label maps -/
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
variable {R : Step (FaceMap.ident (initial (n+1))) A B}
    {q : Strict R.next W V} (e : (Strict.step (h := h) R q).Marked)
theorem read_action (x y : A.X PUnit.unit) :
    readHom r s x y (R.val .unit x) (R.val .unit y) (RowNaturality.inner r s e x y) =
      Labels.arrowAt (Strict.inner e) (bd x y) :=
  read_map (presentation r x y) (presentation s (R.val .unit x) (R.val .unit y))
    (Labels.arrowAt (Strict.inner e) (bd x y))

def fromStep : Functor r s where
  obj := R.val .unit
  arr := RowNaturality.inner r s e
  mult := Shift.Homs.commutes r (RowProduct.width n) s (Strict.inner e)
  unit := by
    intro x v w
    rw [read_action]
    exact ((Strict.marked_iff r s).mp e).1 PUnit.unit x v w

theorem read_component (x y : A.X PUnit.unit) :
    component (fromStep r s e) x y = Labels.arrowAt (Strict.inner e) (bd x y) :=
  read_action r s e x y

def restrict (p : Arrow (root r) (root s)) : Functor r s :=
  fromStep r s (RowNaturality.marked r s p)

theorem objects (p : Arrow (root r) (root s)) :
    (restrict r s p).obj = RowNaturality.objects r s p := rfl

theorem homs (p : Arrow (root r) (root s)) (x y : A.X PUnit.unit) :
    (restrict r s p).arr x y = RowNaturality.homMap r s p x y := rfl

end
end WeakUnits.Cells.Native.ModelFor.Enriched
