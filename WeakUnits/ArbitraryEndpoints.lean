module
public import WeakUnits.ExtendInitial
public import WeakUnits.ExtendFinal

@[expose] public section

/-! # Simultaneous choices of the endpoints of all joining arrows -/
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

abbrev Picks (x : Vtx S.len → Nat) := ∀ i, Vtx (x i)

def selection (a d : Picks (S := S) x) : Map (fibreAt S A x b).toSimp (edges (points b)) :=
  ⟨fun t j => (across c j (a j.castSucc) (d j.succ) b).app t,fun u t => funext fun j =>
    (across c j (a j.castSucc) (d j.succ) b).natural u t⟩

include h k in
theorem choose_left (a : Picks (S := S) x) :
    HEquiv (selection c b a (fun _ => 0)) := by
  refine Pasting.Families.replace_all (E := line (points b))
    (fun i => room_kan k _ _ _) (fun j => ?_) (coordinates_equiv k c b h.spinal)
  erw [← at_shortest c j b]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (a j.castSucc).isLt) with e|e
  · change Replaces _ (across c j (a j.castSucc) 0 b)
    rw [show a j.castSucc = Fin.last _ from Fin.ext e]
    exact unchanged _
  exact extend_left c j (a j.castSucc) 0 b h (Fin.last _) e

include h k in
theorem choose_both (a d : Picks (S := S) x) : HEquiv (selection c b a d) := by
  refine Pasting.Families.replace_all (E := line (points b))
    (fun i => room_kan k _ _ _) (fun j => ?_) (choose_left k c b h a)
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (d j.succ).val) with e|e
  · change Replaces _ (across c j (a j.castSucc) (d j.succ) b)
    rw [show d j.succ = 0 from Fin.ext e.symm]
    exact unchanged _
  exact extend_right c j (a j.castSucc) (d j.succ) b h 0 e

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
