module
public import WeakUnits.ShearReduction

@[expose] public section

/-! # Derivation of the marked anchor criterion from weak unit translations -/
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

structure Quasi (A : Marks (disk C) P) : Prop where
  spinal : ∀ S, (Ran.ground P).Spinal S
  loops : Loops A
  has : Has A
  unique : endpoints A
  comp : Triangle A
  translates : Translates A

include k in
theorem anchors (h : Quasi A) : Marked A := by
  refine ⟨h.loops,h.has,h.unique,fun a => ?_⟩
  have w := marked_spine h.loops a (segal h.spinal) h.comp
  have e : KanObject ((fixed h.loops a).obj (1 : Nat)) := fixed_obj k h.loops (z := a) 1
  exact ⟨front w,back w,
    (Pasting.Coordinates.criterion _ _ (fixed_kan k h.loops (first 1)) e e).mp
      (fun v => left_translation h.loops a v h.translates h.comp),
    (Pasting.Coordinates.criterion _ _ (fixed_kan k h.loops (Blocks.up.val (1 : Nat))) e e).mp
      (fun v => right_translation h.loops a v h.translates h.comp)⟩

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
