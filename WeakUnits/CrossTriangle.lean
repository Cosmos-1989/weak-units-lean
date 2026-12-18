module
public import WeakUnits.FixedSide

@[expose] public section

/-! # Triangles over a joining edge with a repeated initial or final vertex -/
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

theorem three_cases {q : Vtx 2 → Prop} (e : q 0) (f : q 1) (g : q 2) (i : Vtx 2) : q i :=
  Fin.cases e (fun j => pair_cases (q := fun k => q k.succ) f g j) i

theorem triangle_over (i : Vtx 1) (f : ord.Hom (2 : Nat) (length x))
    (a : atVertex (project S x).outer (atVertex f.val 0) = j.castSucc)
    (d : atVertex (project S x).outer (atVertex f.val 1) =
      atVertex (mul (fold (S.slot j) i) (column S j)).outer 1)
    (e : atVertex (project S x).outer (atVertex f.val 2) = j.succ) :
    ∃ m : Hom (rep (S.slot j) 2) (Blocks.cell S x),
      m.outer = f.val ∧ mul m (project S x) = mul (fold (S.slot j) i) (column S j) := by
  apply (padded S x).cartesian
  apply Ordinal.by_vtx
  intro t
  exact three_cases (q := fun k => atVertex (project S x).outer (atVertex f.val k) =
    atVertex (mul (fold (S.slot j) i) (column S j)).outer k) a d e t

variable {S x} (b : Tag S A x)

def inTriangle (i : Vtx S.len) (m : Hom (rep (S.slot j) 2) (Blocks.cell S x))
    (h : Increasing m.outer)
    (a : atVertex (project S x).outer (atVertex m.outer 0) = j.castSucc)
    (d : atVertex (project S x).outer (atVertex m.outer 1) = i)
    (e : atVertex (project S x).outer (atVertex m.outer 2) = j.succ) :
    Map (fibreAt S A x b).toSimp
      (tri (S.slot j) (points b j.castSucc) (points b i) (points b j.succ)) :=
  (fixedCell c b).thenMap (along (P := P) (S := rep (S.slot j) 2) (D := Blocks.cell S x)
    (w := expanded S x (points b))
    (z := triple (points b j.castSucc) (points b i) (points b j.succ)) m h
    (three_cases (q := fun k => expanded S x (points b) (atVertex m.outer k) =
      triple (points b j.castSucc) (points b i) (points b j.succ) k)
      (congrArg (points b) a) (congrArg (points b) d) (congrArg (points b) e)))

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
