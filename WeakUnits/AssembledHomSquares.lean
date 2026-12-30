module
public import WeakUnits.AssembledArrowComponents

@[expose] public section

/-! # The action on the hom nerves agrees strictly with the given hom maps -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
open Extraction (decode remember eval_lower)
open ModelFor.Enriched (lower outer)
open Tower (Strict)
variable {A B : Category n} {t : (theta n).Obj} (F : Functor A B)
theorem preserves : (Strict.step (h := Nat.zero_lt_succ n) (objectMap F) (component F)).Marked :=
  ModelFor.Enriched.preserves (presentation F)

abbrev innerMap (x y : A.O) := Labels.arrowAt (Strict.inner (preserves F)) (bounds n x y)

theorem square_marked (x y : A.O) :
    (fromHom A.op x y).seq (innerMap F x y) =
    (Decoding.marked (F.arr x y)).seq (fromHom B.op (F.obj x) (F.obj y)) := by
  apply Marking.Hom.ext
  refine Mor.ext fun t _ v => ?_
  have e := component_at F x y (t := t) (read A.op (x := x) (y := y) v)
  erw [value_read A.op (x := x) (y := y) (t := t) v] at e
  exact e

theorem on_homs (x y : A.O) :
    (send (fromHom A.op x y)).thenMap (send (innerMap F x y)) =
      (F.arr x y).send.thenMap (send (fromHom B.op (F.obj x) (F.obj y))) :=
  (Realization.send_comp (fromHom A.op x y) (innerMap F x y)).symm.trans
    ((congrArg send (square_marked F x y)).trans (Realization.send_comp
      (Decoding.marked (F.arr x y)) (fromHom B.op (F.obj x) (F.obj y))))

theorem action :
    (onFunctor F).send = Strict.Marked.action (preserves F) PUnit.unit := by
  apply congrArg send
  apply Marking.Hom.ext
  exact congrArg (fun m : Strict (FaceMap.ident (initial (n+1))) (built A).val (built B).val =>
    m.onNerve.mor PUnit.unit) (read_map F)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
