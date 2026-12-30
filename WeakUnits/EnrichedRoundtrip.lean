module
public import WeakUnits.EnrichedRestriction

@[expose] public section

/-! # Reconstruction is inverse to the restriction functor in both directions -/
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
theorem outer_step : outer (fromStep r s e) = R :=
  Step.ext fun a _ => by cases a; rfl

theorem lower_step : lower (fromStep r s e) = q := by
  apply Decoding.faithful
  rw [decoded]
  apply Decoding.map_ext
  intro t a v
  obtain ⟨⟨⟩,x,y⟩ := a
  exact congrArg (fun g : Marking.Hom (W.marks (bd x y))
    (V.marks (bd (R.val .unit x) (R.val .unit y))) =>
      (g.map.val t).app (m := 0) v) (read_component r s e x y)

theorem lift_restrict (p : Arrow (root r) (root s)) : lift (restrict r s p) = p := by
  apply Globular.Arrow.ext
  rw [read_lift]
  unfold restrict
  exact (congrArg (fun k => Strict.step (h := h) (Tower.Coord.head p.read) k)
    (lower_step r s (RowNaturality.marked r s p))).trans (RowNaturality.parts p.read)

theorem restrict_total :
    restrict r s (RowNaturality.total r s e) = fromStep r s e := by
  let f (p : RowNaturality.Underlying A B W V h) (m : p.Marked) : Functor r s :=
    fromStep r s (q := RowNaturality.tail p)
      ((RowNaturality.parts p).symm ▸ m)
  have g (a b : RowNaturality.Underlying A B W V h) (v : a.Marked) (w : b.Marked)
      (d : a = b) : f a v = f b w := by cases d; rfl
  exact g (RowNaturality.total r s e).read _ (RowNaturality.total r s e).marked e
    (Globular.Arrow.read_pack e)

theorem restrict_lift (F : Functor r s) : restrict r s (lift F) = F := by
  unfold lift
  rw [restrict_total]
  have d : (fromStep r s (preserves F)).arr = F.arr := by
    funext x y
    apply read_inj (presentation r x y) (presentation s (F.obj x) (F.obj y))
    exact (read_action r s (preserves F) x y).trans (component_eq F x y)
  cases F
  unfold fromStep at *
  congr

end
end WeakUnits.Cells.Native.ModelFor.Enriched
