module
public import WeakUnits.EnrichedAssemblyFunctor

@[expose] public section

/-! # The arrow of the assembled tower has the prescribed components on all hom models -/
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
theorem encode_back (C : Category n) (x y : C.O) (v : At (C.hom x y) t) :
    encode (A := front C.O n) (V := baseModel C.op) (h := Nat.zero_lt_succ n)
    (recovers C) (width n) (a := PUnit.unit) (x := x) (y := y)
      (app (back C x y) v) = read C.op v := by
  have d := app_forward C x y (app (back C x y) v)
  rw [← app_comp,back_forward,app_id] at d
  exact (read_value C.op _).symm.trans (congrArg (read C.op) d.symm)

abbrev presentation := remember (recovers A) (recovers B) (conjugate F)
abbrev component := lower (presentation F)
abbrev objectMap := outer (presentation F)

theorem read_map : (onFunctor F).read = Strict.step (h := Nat.zero_lt_succ n)
    (objectMap F) (component F) :=
  ModelFor.Enriched.read_lift (presentation F)

theorem component_at (x y : A.O) (v : Edge A.op x y t) :
    ((component F).onNerve.atShape t).val (bounds n x y) v =
      read B.op (app (F.arr x y) (value A.op v)) := by
  refine (eval_lower (recovers A) (recovers B) (conjugate F) (x := x) (y := y) (t := t) v).trans ?_
  let p := decode (V := baseModel A.op) (A := front A.O n) (h := Nat.zero_lt_succ n)
    (recovers A) (width n) (a := PUnit.unit) (x := x) (y := y) (t := t) v
  change encode (recovers B) (width n) (a := PUnit.unit) (x := F.obj x) (y := F.obj y)
    (app ((forward A x y).seq ((F.arr x y).seq (back B (F.obj x) (F.obj y)))) p) = _
  erw [app_comp,app_comp,encode_back B (F.obj x) (F.obj y),app_forward A x y]
  unfold p
  erw [Extraction.encode_decode]

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
