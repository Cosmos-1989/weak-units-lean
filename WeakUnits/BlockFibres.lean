module
public import WeakUnits.ExpandedSplitting

@[expose] public section

/-! # Description of the fibres with all block labels prescribed -/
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

open Pasting.Coordinates (Gives criterion)
open Pasting.Arc (fibre)

def forgetPinned := Pasting.Families.map (fun i => (chains (z i) (x i)).incl)

theorem at_insert (t : (P.obj (Blocks.cell S x)).obj n) (i : Vtx S.len) (v : Vtx (x i)) :
    (node P (horizontal C (x i)) v).app (((all P S x).app t) i) =
      (node P (Blocks.cell S x) (pos x i v)).app t := by
  refine (pointed _ (insert_inc S x i) v t).trans ?_
  erw [insert_outer]
  rfl

theorem all_points (t : (P.obj (Blocks.cell S x)).obj n) (r : (fixedBlocks S x z).obj n)
    (e : (all P S x).app t = (forgetPinned S x z).app r) :
    (atNodes P (Blocks.cell S x) (expanded S x z)).has t := by
  funext v
  obtain ⟨i,u,rfl⟩ := Blocks.covers x v
  exact (at_insert S x t i u).symm.trans
    ((congrArg (node P _ u).app (congrFun e i)).trans ((at_node (z := constantAt (z i) (x i))
      (r i) u).trans (congrArg (fun a => (P.obj (pt C)).constant a n) (expanded_at S x z i u).symm)))

include k in
theorem views_kan : KanFibration (views S x z) := by
  have l : KanFibration (all P S x) :=
    Probes.fibration _ (fun i => bright (insert_inc S x i)) k (disjoint S x)
  intro K U V j w r t e
  obtain ⟨p,h,d⟩ := l j w (r.post (atNodes P _ (expanded S x z)).incl) (t.post (forgetPinned S x z))
    (PartialMap.ext fun v a => congrArg (forgetPinned S x z).app (Pasting.val_eq e v a))
  exact ⟨⟨fun v a => ⟨p.val v a,all_points S x z _ (t.val v a) (Pasting.val_eq d v a)⟩,
    fun g v a => Subtype.ext (p.natural g v a)⟩,PartialMap.ext fun v a => Subtype.ext (Pasting.val_eq h v a),
    PartialMap.ext fun v a => funext fun i => Subtype.ext (congrFun (Pasting.val_eq d v a) i)⟩

include k in
theorem on_blocks (s : ∀ S, (Ran.ground P).Spinal S) : Gives (views S x z) (joins S x z) :=
  (criterion _ _ (views_kan k S x z)
    (Pasting.Families.kan (E := fun i => (chains (z i) (x i)).toSimp)
      (fun _ => kan k _)) (edges_kan k z)).mpr (joint_equiv S x z s)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
