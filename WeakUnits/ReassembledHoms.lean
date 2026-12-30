module
public import WeakUnits.EnrichedRelativeFunctor

@[expose] public section

/-! # The hom isomorphisms on extracting a reconstructed enrichment -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
variable (C : Category n) {M : Model n} {t : (theta n).Obj}
abbrev built := model C.op C.units
abbrev again := enriched (built C)
theorem recovers : (tower C.op).Recursive := (recursive_iff C.op).mpr C.units

abbrev forward (x y : C.O) : Arrow ((again C).hom x y) (C.hom x y) := comparison C.op x y

def back (x y : C.O) : Arrow (C.hom x y) ((again C).hom x y) :=
  ModelFor.map (ModelFor.own _) (present C.op x y) (Marking.Hom.unit _)

theorem forward_back (x y : C.O) :
    (forward C x y).seq (back C x y) = Globular.Arrow.id _ :=
  ((present C.op x y).map_comp (ModelFor.own _) (present C.op x y) _ _).trans
    (present C.op x y).map_id

theorem back_forward (x y : C.O) :
    (back C x y).seq (forward C x y) = Globular.Arrow.id _ :=
  ((ModelFor.own (C.hom x y)).map_comp (present C.op x y) (ModelFor.own _) _ _).trans
    (ModelFor.own (C.hom x y)).map_id

theorem app_forward (x y : C.O) (p : At ((again C).hom x y) t) :
    app (forward C x y) p =
      value C.op (x := x) (y := y)
        (encode (A := front C.O n) (V := baseModel C.op) (h := Nat.zero_lt_succ n)
          (recovers C) (width n)
          (a := PUnit.unit) (x := x) (y := y) p) := by
  have e := ModelFor.lift_eq (present C.op x y) (ModelFor.own _) (Marking.Hom.unit _)
  exact congrArg (fun f => (Marking.Hom.map f |>.val t).app (m := 0) p) e

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
