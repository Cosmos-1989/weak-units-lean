module
public import WeakUnits.BinaryAnchors
public import WeakUnits.CartesianComposite

@[expose] public section

/-! # Comparing extensions by selecting a vertex in each repeated block -/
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

/-- The selected vertices need not be initial or terminal. -/
def Sections (A : Marks (disk C) P) :=
  ∀ S (x : Vtx S.len → Nat) (u : Blocks.arrows (origin (Vtx S.len)) x),
    (projection A S).cart u

theorem section_cartesian (h : Sections A) (f : Blocks.arrows x y) :
    (projection A S).cart f := by
  let a : Blocks.arrows (origin _) x := fun _ => Blocks.pick 0
  exact (projection A S).cancel (f := a) (g := f) (h S _ a) (h S _ _)

include k in
theorem global (h : Marked A) (w : Sections A) : LiftedBlocks A :=
  blocks k h (fun _ => ⟨fun _ => section_cartesian w _,fun _ => section_cartesian w _⟩)

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
