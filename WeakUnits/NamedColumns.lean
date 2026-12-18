module
public import WeakUnits.BlockSlots

@[expose] public section

/-! # Reading the same column under an equality of slot labels -/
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

def castId {r s : C.Obj} (e : s = r) : C.hom r s := e ▸ C.unit r

def named (D : Shape C) (i : Fin D.len) {r : C.Obj} (e : D.slot i = r) : Hom (susp r) D :=
  edge i (castId e)

theorem named_inc (D : Shape C) (i : Fin D.len) {r : C.Obj} (e : D.slot i = r) :
    Increasing (named D i e).outer := (column_mem (Wide.all C) D i).1

theorem via (D : Shape C) (i : Fin D.len) {r : C.Obj} (e : D.slot i = r) :
    named D i e = mul (Strings.up (castId e)) (column D i) := (up_column i _).symm

theorem inside_column (i : Vtx S.len) (j : Fin (x i)) :
    mul (column (horizontal C (x i)) j) (insert S x i) =
      named (Blocks.cell S x) (within x i j) (internal_eq S x i j) := by
  apply (padded S x).cancel
  · change (column (horizontal C (x i)) j).outer.comp (insert S x i).outer = _
    erw [insert_outer]
    exact arrow_ext rfl rfl
  erw [Theta.assoc,insert_proj,comp_constant,via,Theta.assoc,drop_column (internal_lost S x i j)]
  erw [show atVertex (project S x).outer (within x i j).castSucc = i from project_at S x i j.castSucc]
  erw [← Theta.assoc]
  exact congrArg (fun f => mul f (atPoint S i)) ((wreath C).unique _).symm

theorem cast_comp {r s : C.Obj} {f : C.hom s r} (e : s = r) (d : Straight C s r f) :
    C.mul (castId e) f = C.unit r := by
  cases d
  exact C.left _

theorem outside_column (j : Fin S.len) :
    mul (named (Blocks.cell S x) (jointAt x j) (external_eq S x j)) (project S x) = column S j := by
  erw [via,Theta.assoc,kept_column (padded S x).toCompressed (external_cross S x j),← Theta.assoc,
    up_mul,cast_comp _ ((padded S x).retained _ _ _),up_unit,Theta.left]

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
