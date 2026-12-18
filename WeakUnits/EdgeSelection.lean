module
public import WeakUnits.ArbitraryEndpoints

@[expose] public section

/-! # Reading the shortest joining interval after restriction of strings -/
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

def reduced : Tag S A x := fun i => (chainMap A (f i)).app (b i)

include c in
theorem fixed_points : points (reduced f b) = points b := by
  funext i
  exact (pointed (Theta.lift (horizontal C (x i)) (f i).val) (f i).property 0
    (b i).val).trans (independent c (b i) _).symm

theorem moved (i : Vtx S.len) (l : Vtx (x i)) :
    atVertex (leg (grow S f)).outer (pos x i l) = pos y i (atVertex (f i).val l) := by
  erw [Blocks.outer_grow]
  exact Blocks.total_at f i l

def take (f : Blocks.arrows x y) (a : Picks (S := S) x) : Picks (S := S) y :=
  fun i => atVertex (f i).val (a i)

theorem under_bridge :
    mul (bridge S x j u v) (leg (grow S f)) =
      bridge S y j (atVertex (f j.castSucc).val u) (atVertex (f j.succ).val v) := by
  apply (padded S y).cancel
  · change (bridge S x j u v).outer.comp _ = _
    erw [bridge_outer,bridge_outer]
    exact arrow_ext (congrArg Fin.val (moved f j.castSucc u)) (congrArg Fin.val (moved f j.succ v))
  have p : mul (leg (grow S f)) (project S y) = project S x := (grow S f).comm
  erw [Theta.assoc,p,bridge_proj,bridge_proj]

abbrev pullFibre := (projection A S).atFibre f b

theorem reading (t : (fibreAt S A y b).toSimp.obj n) :
    ((across c j u v (reduced f b)).app ((pullFibre f b).app t)).val =
      ((across c j (atVertex (f j.castSucc).val u) (atVertex (f j.succ).val v) b).app t).val :=
  by_comp (P := P) (h := bridge_inc _ _ _ _ _) (l := (grow S f).mem.1)
    (w := bridge_inc _ _ _ _ _) (under_bridge j u v f) t.val.val

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
