module
public import WeakUnits.TriangleVertices

@[expose] public section

/-! # A single idempotent acting by equivalences suffices at each object -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Pasting.Translation (Test hold)
variable {r : C.Obj}

namespace Units
variable (U : ∀ a : Obj P, (Room P C.pt a a).obj 0) (δ : Separated P)

variable (s : ∀ S, (Ran.ground P).Spinal S) (h : Acts U) (i : Idempotent U)

theorem first_side (t : (tri C.pt a b d).obj n) :
    (hres P (first 1)).app t.val = ((left C.pt a b d).app t).val :=
  by_arrow (f := Theta.lift (horizontal C 1) (first 1).val)
    (g := column (rep C.pt 2) (0 : Fin 2)) (h := (first 1).property)
    (l := (column_mem (Wide.all C) _ _).1) (horizontal_ext (arrow_ext rfl rfl)) t.val

theorem last_side (t : (tri C.pt a b d).obj n) :
    (hres P (last 1)).app t.val = ((right C.pt a b d).app t).val :=
  by_arrow (f := Theta.lift (horizontal C 1) (last 1).val)
    (g := column (rep C.pt 2) (1 : Fin 2)) (h := (last 1).property)
    (l := (column_mem (Wide.all C) _ _).1) (horizontal_ext (arrow_ext rfl rfl)) t.val

theorem outer_side (t : (tri C.pt a b d).obj n) :
    (hres P (long 1)).app t.val = ((result C.pt a b d).app t).val :=
  by_arrow (f := Theta.lift (horizontal C 1) (long 1).val)
    (g := Strings.leg C.pt .out) (h := (long 1).property)
    (l := out_inc _) (horizontal_ext (arrow_ext rfl rfl)) t.val

theorem side_at (t : (P.obj (horizontal C 2)).obj n) (v : ord.Hom (1 : Nat) (2 : Nat)) :
    side (marks U) t v ↔ marked U ((hres P v).app ((P.obj _).act (Arrow.pick 0) t)) := by
  have e := (hres P v).natural (Arrow.pick 0) t
  rw [e]
  exact ⟨(marks U).closed () ((E P).quotient.natural (Arrow.pick 0) _).symm,
    (marks U).closed () ((E P).quotient.natural (Arrow.pick 0) _)⟩

include δ s h i
theorem triangle : Triangle (marks U) := by
  intro n t
  let y := putTriangle (P := P) (r := C.pt) ((P.obj _).act (Arrow.pick 0) t)
  rw [side_at,side_at,side_at]
  have k := fixed_test U δ s h i y
  rw [← first_side,← last_side,← outer_side] at k
  exact k

theorem quasi : Quasi (marks U) :=
  ⟨s,loops U δ,has U,unique U δ,triangle U δ s h i,translates U δ s h⟩

end Units

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
