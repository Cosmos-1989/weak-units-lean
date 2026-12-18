module
public import WeakUnits.CrossBlockEdge

@[expose] public section

/-! # Transport of the long and the noncollapsed short side through a projection -/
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

def fold (r : C.Obj) (i : Vtx 1) : Hom (rep r 2) (susp r) :=
  ⟨triangle 0 i.val 1 (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt) (Nat.le_refl _),
    fun _ _ _ => C.unit _⟩

theorem identity_side (r : C.Obj) (s : Side) (l k)
    (h : Cross (Strings.leg r s).outer l k) : (Strings.leg r s).inner l k h = C.unit r := by
  cases s with
  | fst => obtain rfl := edge_unique (0 : Fin 2) h; rfl
  | snd => obtain rfl := edge_unique (1 : Fin 2) h; rfl
  | out => rfl

theorem kept_side (r : C.Obj) (i : Vtx 1) (s : Side)
    (l : (mul (Strings.leg r s) (fold r i)).outer.first = 0)
    (t : (mul (Strings.leg r s) (fold r i)).outer.last = 1) :
    mul (Strings.leg r s) (fold r i) = Theta.unit (susp r) := by
  refine Hom.ext (arrow_ext l t) ?_
  intro a b h w
  obtain rfl := cross_id w
  obtain ⟨k,e,q⟩ := split_cross (f := (Strings.leg r s).outer) (g := (fold r i).outer) h
  exact (component _ _ a k a e q h).trans
    ((congrArg (fun f => C.mul f (C.unit r)) (identity_side r s _ _ e)).trans (C.left _))

theorem bridge_test {i : Vtx 1} {w : Hom (rep (S.slot j) 2) (Blocks.cell S x)}
    (e : mul w (project S x) = mul (fold (S.slot j) i) (column S j)) (s : Side)
    (g : mul (Strings.leg (S.slot j) s) (fold (S.slot j) i) = Theta.unit _)
    (l : (mul (Strings.leg (S.slot j) s) w).outer.first = (pos x j.castSucc u).val)
    (r : (mul (Strings.leg (S.slot j) s) w).outer.last = (pos x j.succ v).val) :
    mul (Strings.leg (S.slot j) s) w = bridge S x j u v := by
  apply (padded S x).cancel
  · erw [bridge_outer]
    exact arrow_ext l r
  erw [Theta.assoc,e,← Theta.assoc,g,Theta.left,bridge_proj]

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
