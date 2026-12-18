module
public import WeakUnits.PinnedVertices
public import WeakUnits.RectangularUnit

@[expose] public section

/-! # The positive Segal map over a fixed tuple of objects -/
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

def pair (a b : Obj P) (i : Vtx 1) : Obj P := if i.val = 0 then a else b

theorem pair_cases {q : Vtx 1 → Prop} (e : q 0) (f : q 1) (i : Vtx 1) : q i := by
  refine Fin.cases e (fun i => ?_) i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  exact f

abbrev Room (P : Space (outer C)) (x : C.Obj) (a b : Obj P) :=
  (atNodes P (susp x) (pair a b)).toSimp

variable {z : Points P S}
def line (z : Points P S) (j : Fin S.len) : Simp :=
  Room P (S.slot j) (z j.castSucc) (z j.succ)

def edges (z : Points P S) : Simp := Pasting.Families.pi (line z)

def one (z : Points P S) (j : Fin S.len) : Map (atNodes P S z).toSimp (line z j) :=
  along (z := pair (z j.castSucc) (z j.succ)) (column S j)
    (column_mem (Wide.all C) S j).1 (pair_cases rfl rfl)

def spine (z : Points P S) : Map (atNodes P S z).toSimp (edges z) :=
  ⟨fun t i => (one z i).app t,fun u t => funext fun i => (one z i).natural u t⟩

include k in
theorem room_kan (a b : Obj P) (x : C.Obj) : KanObject (Room P x a b) :=
  kan k (S := susp x) (pair a b)

include k in
theorem edges_kan (z : Points P S) : KanObject (edges z) :=
  Pasting.Families.kan (E := line z) fun _ => room_kan k _ _ _

def Segal (P : Space (outer C)) : Prop :=
  ∀ (S : Shape C) (z : Points P S), HEquiv (spine z)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
