module
public import WeakUnits.ExtractedFunctors

@[expose] public section

/-! # Identity and composition of lifted functors on all shapes -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open ModelFor.RowProduct (width)
open ModelFor.Horizontal (root)
open ModelFor.Enriched (readHom)
open ModelFor.Endpoints (presentation)
open Shift.Homs (on_pairs H)
variable {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
    {L : Layer (initial (n+1))} {Z : Tower (n+1) L.next n}
    (u : (Tower.step h L Z).Recursive)
    {x y z : A.X PUnit.unit} {l m : B.X PUnit.unit} {t : (theta n).Obj}
open ModelFor.Enriched (lower decoded read_lift outer)
open Tower (Strict)
theorem eval_lower (F : Functor (category r) (category s))
    (v : (W.system.atShape t).X (bd x y)) :
    ((lower (remember r s F)).onNerve.atShape t).val (bd x y) v =
      encode s (width n) (x := F.obj x) (y := F.obj y)
        (app (F.arr x y) (decode r (width n) v)) := by
  rw [decoded]
  rfl

theorem lower_id : lower (remember r r (Functor.id (category r))) = Strict.ident W := by
  apply Decoding.faithful
  apply Decoding.map_ext
  intro t a v
  obtain ⟨⟨⟩,x,y⟩ := a
  refine (eval_lower r r (Functor.id (category r)) v).trans ?_
  change encode r (width n) (app (Globular.Arrow.id (fib r x y)) (decode r (width n) v)) = _
  rw [app_id,encode_decode]
  exact (Strict.app_id W t (bd x y) v).symm

theorem lower_seq (F : Functor (category r) (category s)) (G : Functor (category s) (category u)) :
    lower (remember r u (F.seq G)) =
      (lower (remember r s F)).seq (lower (remember s u G)) := by
  apply Decoding.faithful
  apply Decoding.map_ext
  intro t a v
  obtain ⟨⟨⟩,x,y⟩ := a
  refine (eval_lower r u (F.seq G) v).trans ?_
  refine Eq.trans ?_ (Strict.app_seq (lower (remember r s F)) (lower (remember s u G))
    t (bd x y) v).symm
  rw [eval_lower r s F]
  refine Eq.trans ?_ (eval_lower s u G (x := F.obj x) (y := F.obj y) (t := t) _).symm
  dsimp only [Functor.seq]
  erw [app_comp,decode_encode]
  rfl

end
end WeakUnits.Cells.Native.Enrichment.Extraction
