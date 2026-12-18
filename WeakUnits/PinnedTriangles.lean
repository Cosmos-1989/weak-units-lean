module
public import WeakUnits.ChainSplitting
public import WeakUnits.CompositionWitnesses

@[expose] public section

/-! # The three faces of a triangle at a common inner shape -/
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

open Blocks.Shear (double)
variable {p q l : Nat}

open Pasting.ComponentsOf (pull)
variable (a : Obj P)

variable (r : C.Obj) (b d : Obj P)
open Pasting.Arc (fibre)

def triple (a b d : Obj P) (i : Vtx 2) := if i.val = 0 then a else if i.val = 1 then b else d

abbrev tri (r : C.Obj) (a b d : Obj P) :=
  (atNodes P (rep r 2) (triple a b d)).toSimp

def left (r : C.Obj) (a b d : Obj P) : Map (tri r a b d) (Room P r a b) :=
  one (S := rep r 2) (triple a b d) (0 : Fin 2)

def right (r : C.Obj) (a b d : Obj P) : Map (tri r a b d) (Room P r b d) :=
  one (S := rep r 2) (triple a b d) (1 : Fin 2)

theorem out_inc (r : C.Obj) : Increasing (Strings.leg r .out).outer := by
  have e : (Strings.leg r .out).outer = (long 1).val := arrow_ext rfl rfl
  exact e.symm ▸ (long 1).property

def result (r : C.Obj) (a b d : Obj P) : Map (tri r a b d) (Room P r a d) :=
  along (w := triple a b d) (z := pair a d) (Strings.leg r .out) (out_inc r) (pair_cases rfl rfl)

def move (r : C.Obj) (a : Obj P) : Map (Room P C.pt a a) (Room P r a a) :=
  along (z := pair a a) (w := pair a a) (Strings.up (C.last r)) (Increasing.ident _) (fun _ => rfl)

def edgesIso (r : C.Obj) (a b d : Obj P) :
    SimpIso (edges (S := rep r 2) (triple a b d)) (times (Room P r a b) (Room P r b d)) where
  to := ⟨fun t => (t (0 : Fin 2),t (1 : Fin 2)),fun _ _ => rfl⟩
  inv :=
    { app {n} t i := by
        refine Fin.cases (motive := fun j => (line (S := rep r 2) (triple a b d) j).obj n) t.1 ?_ i
        intro j
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
        exact t.2
      natural _ _ := by
        funext i
        induction i using Fin.cases with
        | zero => rfl
        | succ j => obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _; rfl }
  left _ := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _; rfl
  right _ := rfl

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
