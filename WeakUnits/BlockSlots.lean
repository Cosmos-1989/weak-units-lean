module
public import WeakUnits.SegalAnchors
public import WeakUnits.BlockEdges
public import WeakUnits.SlotDeletion

@[expose] public section

/-! # The projection forgets precisely the internal edges of the repeated blocks -/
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

theorem project_at (i : Vtx S.len) (v : Vtx (x i)) :
    atVertex (project S x).outer (pos x i v) = i := by
  rw [Blocks.outer_project]
  exact block x i v

theorem internal_lost (i : Vtx S.len) (j : Fin (x i)) :
    Lost (project S x).outer (within x i j) :=
  lost_iff.mpr ((project_at S x i j.castSucc).trans (project_at S x i j.succ).symm)

theorem internal_eq (i : Vtx S.len) (j : Fin (x i)) :
    (Blocks.cell S x).slot (within x i j) = C.pt :=
  (padded S x).dropped _ (internal_lost S x i j)

theorem external_cross (j : Fin S.len) :
    Cross (project S x).outer (jointAt x j) j := by
  have a := project_at S x j.castSucc (Fin.last _)
  have b := project_at S x j.succ 0
  rw [← joint_succ x j] at b
  exact ⟨Nat.le_of_eq (congrArg Fin.val a),Nat.lt_of_succ_le (Nat.le_of_eq (congrArg Fin.val b).symm)⟩

theorem external_eq (j : Fin S.len) :
    (Blocks.cell S x).slot (jointAt x j) = S.slot j := by
  have t {a b : C.Obj} {f : C.hom a b} (e : Straight C a b f) : a = b := by cases e; rfl
  exact t ((padded S x).retained _ _ (external_cross S x j))

theorem external_id (j : Fin S.len) (h : Cross (project S x).outer (jointAt x j) j) :
    HEq ((project S x).inner _ _ h) (C.unit (S.slot j)) := by
  have t {a b : C.Obj} {f : C.hom a b} (e : Straight C a b f) : HEq f (C.unit b) := by
    cases e
    rfl
  exact t ((padded S x).retained _ _ h)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
