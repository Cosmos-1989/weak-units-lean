module
public import WeakUnits.TagCoordinates
public import WeakUnits.ReplaceFactors

@[expose] public section

/-! # An arrow with independently chosen endpoints in two consecutive blocks -/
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

def between := segment (pos x j.castSucc u) (pos x j.succ v) (separated x Fin.castSucc_lt_succ u v)

theorem bridge_exists :
    ∃ t : Hom (susp (S.slot j)) (Blocks.cell S x),
      t.outer = (between S x j u v).val ∧ mul t (project S x) = column S j := by
  apply (padded S x).cartesian
  exact arrow_ext (congrArg Fin.val (project_at S x j.castSucc u))
    (congrArg Fin.val (project_at S x j.succ v))

def bridge := (bridge_exists S x j u v).choose
theorem bridge_outer : (bridge S x j u v).outer = (between S x j u v).val :=
  (bridge_exists S x j u v).choose_spec.1
theorem bridge_proj : mul (bridge S x j u v) (project S x) = column S j :=
  (bridge_exists S x j u v).choose_spec.2
theorem bridge_inc : Increasing (bridge S x j u v).outer := by
  rw [bridge_outer]
  exact (between S x j u v).property

theorem shortest :
    bridge S x j (Fin.last _) 0 =
      named (Blocks.cell S x) (jointAt x j) (external_eq S x j) := by
  apply (padded S x).cancel _ ((bridge_proj _ _ _ _ _).trans (outside_column S x j).symm)
  erw [bridge_outer]
  exact arrow_ext rfl (congrArg Fin.val (joint_succ x j).symm)

variable {S x} (b : Tag S A x)

def fixedCell : Map (fibreAt S A x b).toSimp (expandedCells S x (points b)) :=
  (pinIso c b).to.thenMap (standard c b).incl

def across : Map (fibreAt S A x b).toSimp (line (points b) j) :=
  (fixedCell c b).thenMap (along (P := P) (S := susp (S.slot j))
    (z := pair (points b j.castSucc) (points b j.succ)) (w := expanded S x (points b))
    (bridge S x j u v) (bridge_inc _ _ _ _ _) (fun i => by
      erw [bridge_outer]
      exact pair_cases (q := fun l => expanded S x (points b) (atVertex (between S x j u v).val l) =
        pair (points b j.castSucc) (points b j.succ) l)
        (expanded_at S x (points b) _ u) (expanded_at S x (points b) _ v) i))

theorem at_shortest :
    across c j (Fin.last _) 0 b = (coordinates c b).thenMap (Pasting.Families.atCoord _ j) :=
  Map.ext fun t => Subtype.ext (by_arrow (h := bridge_inc _ _ _ _ _)
    (l := named_inc _ _ (external_eq S x j)) (shortest S x j) t.val.val)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
