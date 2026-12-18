module
public import WeakUnits.EdgeSelection

@[expose] public section

/-! # Weak unit translations make every restriction cartesian over its repeated blocks -/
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

open Blocks (jointAt within length collapse block joint_succ separated)
open Repetition (kept_column lost_iff drop_column)
variable (S : Shape C) (x : Vtx S.len → Nat)

open Pasting.Arc (fibre)

variable (j : Fin S.len) (u : Vtx (x j.castSucc)) (v : Vtx (x j.succ))
open Pasting.Families (Replaces replace_via unchanged)

variable {S x} {y : Vtx S.len → Nat} (f : Blocks.arrows x y) (b : Tag S A y)

theorem edges_iff {s t : Points P S} (e : s = t)
    {p : Map K (edges s)} {q : Map K (edges t)}
    (h : ∀ {n} (z : K.obj n) (j : Fin S.len), (p.app z j).val = (q.app z j).val) :
    HEquiv p ↔ HEquiv q := by
  subst t
  exact iff_of_eq (congrArg HEquiv (Map.ext fun z => funext fun j => Subtype.ext (h z j)))

variable (h : Quasi A)
include k h

theorem fibre_equivalence : HEquiv (pullFibre f b) := by
  apply HEquiv.cancel_right (coordinates_equiv k h.loops (reduced f b) h.spinal)
  refine (edges_iff (fixed_points h.loops f b)
    (q := selection h.loops b (take f (fun _ => Fin.last _)) (take f (fun _ => 0))) ?_).mpr
      (choose_both k h.loops b h _ _)
  intro n t j
  have u := congrArg (fun p => Map.app p ((pullFibre f b).app t))
    (at_shortest h.loops j (reduced f b))
  exact (congrArg Subtype.val u.symm).trans (reading h.loops j (Fin.last _) 0 f b t)

theorem cartesian : (projection A S).cart f := fun d => fibre_equivalence k f d h

theorem lifting : LiftedBlocks A :=
  blocks k (anchors k h) (fun _ => ⟨fun _ => cartesian k _ h,fun _ => cartesian k _ h⟩)

theorem restoration : Recovered A := recovered (lifting k h)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
