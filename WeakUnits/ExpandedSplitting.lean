module
public import WeakUnits.ExpandedVertices

@[expose] public section

/-! # Splitting the full fixed Segal map into block and crossing coordinates -/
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

open Pasting.Families (pi atCoord same)
variable (z : Points P S)

theorem internal_read (i : Vtx S.len) (j : Fin (x i)) :
    same (one (expanded S x z) (within x i j))
      ((view S x z i).thenMap (one (constantAt (z i) (x i)) j)) := by
  apply read_named (internal_eq S x i j) (expanded_at S x z i j.castSucc)
    (expanded_at S x z i j.succ)
  intro n t
  exact by_comp (P := P) (h := (column_mem (Wide.all C) (horizontal C (x i)) j).1)
    (l := insert_inc S x i) (w := named_inc _ _ (internal_eq S x i j))
    (inside_column S x i j) t.val

theorem external_read (j : Fin S.len) :
    same (one (expanded S x z) (jointAt x j)) (joining S x z j) := by
  apply read_named (external_eq S x j) (expanded_at S x z j.castSucc (Fin.last _))
  · erw [joint_succ]
    exact expanded_at S x z j.succ 0
  intro n t
  rfl

variable (s : ∀ S, (Ran.ground P).Spinal S)
include s in
theorem partition :
    TrivialFibration (joint ((views S x z).thenMap (further S x z)) (joins S x z)) := by
  intro Z U V i
  exact Pasting.Families.separate (G := fun i => line (constantAt (z i) (x i)))
    (F := line z) (H := line (expanded S x z)) (Blocks.locateEdge x)
    (f := spine (expanded S x z)) (g := (views S x z).thenMap (further S x z)) (r := joins S x z)
    (Blocks.edge_one x) (Blocks.edge_onto x) (internal_read S x z) (external_read S x z)
    (fixed_spine (s _) _) i

include s in
theorem joint_equiv : HEquiv (joint (views S x z) (joins S x z)) := by
  have w : TrivialFibration (further S x z) :=
    Pasting.Families.lift (f := fun i => spine (constantAt (z i) (x i))) (fun _ => fixed_spine (s _) _)
  exact HEquiv.cancel_right (Pasting.Coordinates.onBase_equiv (HEquiv.of_trivial w) _)
    (HEquiv.of_trivial (partition S x z s))

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
