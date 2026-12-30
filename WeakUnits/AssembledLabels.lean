module
public import WeakUnits.AssembledHomSquares

@[expose] public section

/-! # A dense family of named objects with the prescribed realized homs -/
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
abbrev system (C : Category n) := (tower C.op).marks
abbrev named (C : Category n) (x : C.O) :=
  Labels.atObj (A := front C.O n) (a := PUnit.unit) (N := (baseModel C.op).system)
    (h := Nat.zero_lt_succ n) (system C) x

theorem dense (C : Category n) :
    Outer.DK.Dense (C := theta n) (X := (built C).val.real .unit) (named C) :=
  Labels.dense (A := front C.O n) (a := PUnit.unit) (N := (baseModel C.op).system)
    (h := Nat.zero_lt_succ n) (system C .unit)

abbrev room (C : Category n) (x y : C.O) :=
  Labels.realizedRoom (A := front C.O n) (N := (baseModel C.op).system)
    (h := Nat.zero_lt_succ n) (system C) (bounds n x y)
abbrev inc (C : Category n) (x y : C.O) :=
  Labels.inclusion (A := front C.O n) (N := (baseModel C.op).system)
    (h := Nat.zero_lt_succ n) (system C) (bounds n x y)

def compareHom (C : Category n) (x y : C.O) :
    Transform ((C.hom x y).val.real .unit) (room C x y) :=
  (send (fromHom C.op x y)).thenMap (inc C x y)

theorem hom_equiv (C : Category n) (x y : C.O) : Pointwise (compareHom C x y) :=
  fun t => (from_equiv C.op x y t).comp ((recovers C).correct (bounds n x y) t)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
