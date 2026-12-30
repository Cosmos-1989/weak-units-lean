module
public import WeakUnits.ReassembledHoms

@[expose] public section

/-! # The canonical hom isomorphisms preserve and reflect each weak unit -/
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
theorem forward_weak (x : C.O) (p : Vertex ((again C).hom x x)) :
    Weak (again C).op (x := x) p ↔ Weak C.op (x := x) (app (forward C x x) p) := by
  rw [app_forward]
  exact (Extraction.weak_iff (A := front C.O n) (V := baseModel C.op) (h := Nat.zero_lt_succ n)
    (recovers C) (width n) (a := PUnit.unit) (x := x) p).trans
    (outer_iff C.op (x := x) _)

theorem back_weak (x : C.O) (p : Vertex (C.hom x x)) :
    Weak C.op p ↔ Weak (again C).op (x := x) (app (back C x x) p) := by
  rw [forward_weak,← app_comp,back_forward,app_id]

theorem forward_mult {x y z : C.O} (p : Arrow M ((again C).hom x y))
    (q : Arrow M ((again C).hom y z)) :
    ((pair p q).seq ((again C).op.mul x y z)).seq (forward C x z) =
      (pair (p.seq (forward C x y)) (q.seq (forward C y z))).seq (C.op.mul x y z) := by
  have e := Shift.Homs.on_pairs (L := front C.O n) (V := baseModel C.op)
    (j := Nat.zero_lt_succ n) (recovers C) (width n)
    (a := PUnit.unit) (x := x) (y := y) (z := z) (X := M) p q
  exact (congrArg (fun f => f.seq (forward C x z)) e).trans
    (square C.op (x := x) (y := y) (z := z) (recovers C) p q)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
