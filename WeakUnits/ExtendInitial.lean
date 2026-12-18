module
public import WeakUnits.CrossTriangle

@[expose] public section

/-! # Extending a joining edge to the left along a marked interval -/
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

variable {S x} (b : Tag S A x) (h : Quasi A)
include h in
theorem extend_left (w : Vtx (x j.castSucc)) (l : u < w) :
    Replaces (across c j w v b) (across c j u v b) := by
  let f := three (pos x j.castSucc u) (pos x j.castSucc w) (pos x j.succ v)
    ((Blocks.same x _ _ _).mpr l) (separated x Fin.castSucc_lt_succ w v)
  obtain ⟨m,q,e⟩ := triangle_over S x j 0 f (project_at S x j.castSucc u)
    (project_at S x j.castSucc w) (project_at S x j.succ v)
  have y : Increasing m.outer := by rw [q]; exact f.property
  have at_v (d : Vtx 2) : atVertex m.outer d = atVertex f.val d := by erw [q]; rfl
  let z := inTriangle c j b j.castSucc m y
    ((congrArg (atVertex (project S x).outer) (at_v 0)).trans (project_at S x j.castSucc u))
    ((congrArg (atVertex (project S x).outer) (at_v 1)).trans (project_at S x j.castSucc w))
    ((congrArg (atVertex (project S x).outer) (at_v 2)).trans (project_at S x j.succ v))
  let r := segment u w l
  have s : mul (Strings.leg (S.slot j) .fst) m = strand S x j.castSucc (S.slot j) r :=
    strand_test S x j.castSucc (S.slot j) r _
      (congrArg Fin.val (at_v 0)) (congrArg Fin.val (at_v 1))
  have a := bridge_test S x j w v e .snd (kept_side _ _ _ rfl rfl)
    (congrArg Fin.val (at_v 1)) (congrArg Fin.val (at_v 2))
  have d := bridge_test S x j u v e .out (kept_side _ _ _ rfl rfl)
    (congrArg Fin.val (at_v 0)) (congrArg Fin.val (at_v 2))
  let o := inside c j.castSucc r b
  let F := fibre (left (S.slot j) (points b j.castSucc) (points b j.castSucc) (points b j.succ))
    ((move (S.slot j) _).app o)
  let J : Map (fibreAt S A x b).toSimp F.toSimp :=
    ⟨fun t => ⟨z.app t,Subtype.ext (fixed_side c b j.castSucc (S.slot j) r y
      (s := .fst) (column_mem (Wide.all C) (rep (S.slot j) 2) (0 : Fin 2)).1 s t)⟩,
      fun u t => Subtype.ext (z.natural u t)⟩
  have b₁ : J.thenMap (F.incl.thenMap
      (right (S.slot j) (points b j.castSucc) (points b j.castSucc) (points b j.succ))) =
      across c j w v b :=
    Map.ext fun t => Subtype.ext (outer_side c j w v b y
      (s := .snd) (column_mem (Wide.all C) (rep (S.slot j) 2) (1 : Fin 2)).1 a t)
  have b₂ : J.thenMap (F.incl.thenMap
      (result (S.slot j) (points b j.castSucc) (points b j.castSucc) (points b j.succ))) =
      across c j u v b :=
    Map.ext fun t => Subtype.ext (outer_side c j u v b y (s := .out) (out_inc _) d t)
  rw [← b₁,← b₂]
  exact replace_via (after _ _ _ _ h.spinal _)
    (h.translates _ o (marked_inside c j.castSucc r b) (S.slot j) _).1 J

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
