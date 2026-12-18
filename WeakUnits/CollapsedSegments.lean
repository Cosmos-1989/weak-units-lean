module
public import WeakUnits.BlockFibres

@[expose] public section

/-! # Any collapsed positive edge factors through a single block -/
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

theorem pos_of_vertex (i : Vtx S.len) (v : Vtx (length x))
    (h : atVertex (project S x).outer v = i) : ∃ u, pos x i u = v := by
  obtain ⟨j,w,rfl⟩ := Blocks.covers x v
  obtain rfl := (project_at S x j w).symm.trans h
  exact ⟨w,rfl⟩

theorem through_block (t : Hom (pt C) S)
    (f : (cell (outer C) (disk C) () t).To (Blocks.entry S x)) :
    ∃ i, ∃ (g : ord.Hom (1 : Nat) (x i)),
      leg f = mul (Theta.lift (susp C.pt) g.val) (insert S x i) := by
  let i := atVertex t.outer 0
  have w : mul (leg f) (project S x) = mul ((wreath C).last (susp C.pt)) t := f.comm
  have v (j : Vtx 1) : atVertex (project S x).outer (atVertex (leg f).outer j) = i :=
    congrArg (fun r : Hom (susp C.pt) S => atVertex r.outer j) w
  obtain ⟨a,l⟩ := pos_of_vertex S x i _ (v 0)
  obtain ⟨b,r⟩ := pos_of_vertex S x i _ (v 1)
  have q : a < b := (Blocks.same x i a b).mp (by
    rw [l,r]
    exact f.mem.1 0 1 (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_lt_succ _))
  refine ⟨i,segment a b q,(padded S x).cancel ?_ ?_⟩
  · change _ = (segment a b q).val.comp (insert S x i).outer
    erw [insert_outer]
    exact arrow_ext (congrArg Fin.val l.symm) (congrArg Fin.val r.symm)
  erw [w,Theta.assoc,insert_proj,comp_constant]
  exact congrArg (mul ((wreath C).last (susp C.pt))) (point_one rfl)

theorem part_of_blocks (A : Marks (disk C) P) (t : (P.obj (Blocks.cell S x)).obj n)
    (h : ∀ i, (allMarked A (x i)).has (((all P S x).app t) i)) :
    (part A (Blocks.entry S x)).has t := by
  rintro ⟨⟩ d f
  obtain ⟨i,g,e⟩ := through_block S x d f
  have w := by_comp (P := P) (f := Theta.lift (susp C.pt) g.val) (g := insert S x i)
    (u := leg f) (h := g.property) (l := insert_inc S x i) (w := f.mem.1) e.symm t
  exact (congrArg (A.sub ()).has w).mp (h i _ g.property)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
