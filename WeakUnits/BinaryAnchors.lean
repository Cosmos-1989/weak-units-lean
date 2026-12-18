module
public import WeakUnits.OneMarkedLoop

@[expose] public section

/-! # Anchors from binary translations in the marked endomorphism spaces -/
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

structure Binary (E : Diagram ord) : Prop where
  split : ∀ n, HEquiv (joint (forgetFirst E n) (E.res (first n)))
  split' : ∀ n, HEquiv (joint (E.res (initial (n+1))) (E.res (last (n+1))))
  left : HEquiv (joint (E.res (first 1)) (E.res (long 1)))
  right : HEquiv (joint (forgetFirst E 1) (E.res (long 1)))

structure Marked (A : Marks (disk C) P) : Prop where
  loops : Loops A
  has : Has A
  unique : endpoints A
  binary : ∀ z, Binary (fixed loops z)

include k in
def anchored (h : Marked A) : Blocks.Anchored (repeats A) (P.obj (pt C)) where
  toBase := labels A h.loops
  labels := Probes.object_kan k _
  fib := fun j => label_kan k h.loops j
  each z := Blocks.Shear.freely
    ⟨fun _ => fixed_obj k h.loops _,fun n => fixed_kan k h.loops (initial (n+1)),
      fun n => fixed_kan k h.loops (Blocks.up.val n),(h.binary z).split,(h.binary z).split',
      (h.binary z).left,(h.binary z).right,singleton h.loops h.has z,unique_zero h.loops⟩

def Cartesian (A : Marks (disk C) P) :=
  ∀ S, Bar.Diagram.Deform.CartesianAlong (projection A S) (Blocks.includeAll _) ∧
    Bar.Diagram.Deform.CartesianAlong (projection A S) (Blocks.tip _)

include k in
theorem blocks (h : Marked A) (t : Cartesian A) : LiftedBlocks A :=
  ⟨Probes.object_kan k,h.unique,⟨anchored k h⟩,project_kan A k,fun S => (t S).1,fun S => (t S).2⟩

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
