module
public import WeakUnits.AssembledLabels

@[expose] public section

/-! # An enriched functor acts on the specified objects and their actual mapping spaces -/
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
theorem named_natural (x : A.O) :
    Outer.DK.sends (C := theta n) (onFunctor F).send (named A x) = named B (F.obj x) := by
  rw [action]
  exact Labels.point_natural (m := (component F).onNerve) (p := objectMap F)
    (h := Nat.zero_lt_succ n) (D := system A) (D' := system B)
    (a := PUnit.unit) (preserves F) x

def homAction (x y : A.O) : Transform (room A x y) (room B (F.obj x) (F.obj y)) :=
  Labels.targetMap (m := (component F).onNerve) (p := objectMap F)
    (h := Nat.zero_lt_succ n) (D := system A) (D' := system B)
    (a := PUnit.unit) (preserves F) x y

theorem action_formula (x y : A.O) :
    homAction F x y = Outer.DK.onHomAt (onFunctor F).send (named_natural F x) (named_natural F y) := by
  have h := named_natural F
  change homAction F x y = Outer.DK.onHomAt (onFunctor F).send (h x) (h y)
  revert h
  rw [action]
  intro
  rfl

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
