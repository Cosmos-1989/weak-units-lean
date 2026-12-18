module
public import WeakUnits.IdempotentLoops

@[expose] public section

/-! # The triangle test for a triple of possibly different objects -/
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

theorem three_vertices {F : Vtx 2 → Prop} (x : F 0) (y : F 1) (z : F 2) (j : Vtx 2) : F j := by
  have w : j = 0 ∨ j = 1 ∨ j = 2 := by
    have k : j.val < 3 := j.isLt
    apply Or.imp Fin.ext (Or.imp Fin.ext Fin.ext)
    exact show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega
  rcases w with rfl|rfl|rfl <;> assumption

def putTriangle (t : (P.obj (rep r 2)).obj 0) :
    (tri r ((node P (rep r 2) 0).app t) ((node P (rep r 2) 1).app t)
      ((node P (rep r 2) 2).app t)).obj 0 :=
  ⟨t,funext (three_vertices ((P.obj _).constant_zero _).symm
    ((P.obj _).constant_zero _).symm ((P.obj _).constant_zero _).symm)⟩

def marked (t : (E P).obj 0) := ((marks U).sub ()).has t

theorem cases_iff (v : (Room P C.pt a b).obj 0) (w : (Room P C.pt a b).obj 0)
    (g : a = b → (marked U v.val ↔ marked U w.val)) (d : Separated P) :
    marked U v.val ↔ marked U w.val :=
  ⟨fun e => (g (diagonal U d (u := v) e)).mp e,
    fun e => (g (diagonal U d (u := w) e)).mpr e⟩

include δ s h i in
theorem fixed_test (t : (tri C.pt a b d).obj 0) :
    (marked U ((left C.pt a b d).app t).val →
      (marked U ((right C.pt a b d).app t).val ↔ marked U ((result C.pt a b d).app t).val)) ∧
    (marked U ((right C.pt a b d).app t).val →
      (marked U ((left C.pt a b d).app t).val ↔ marked U ((result C.pt a b d).app t).val)) := by
  constructor
  · intro e
    obtain rfl := diagonal U δ (u := (left C.pt a b d).app t) e
    refine cases_iff U ((right C.pt a a d).app t) ((result C.pt a a d).app t) ?_ δ
    rintro rfl
    exact (triangle_loop U δ s h i _ _).1 e
  intro e
  obtain rfl := diagonal U δ (u := (right C.pt a b d).app t) e
  refine cases_iff U ((left C.pt a b b).app t) ((result C.pt a b b).app t) ?_ δ
  rintro rfl
  exact (triangle_loop U δ s h i _ _).2 e

end Units

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
