module
public import WeakUnits.BlockArrows

@[expose] public section

/-! # A natural embedding using the original position as the index inside each block -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Ordinal (arrowOf arrowOf_inc by_vtx)
variable {d : Nat} {x y z : Vtx d → Nat}

def uniform (d m : Nat) : Vtx d → Nat := fun _ => m
def repeatAt (d : Nat) {m n : Nat} (f : ord.Hom m n) : arrows (uniform d m) (uniform d n) :=
  fun _ => f

def diagonal (p : Arrow m d) (v : Vtx m) :=
  pos (uniform d m) (atVertex p v) v

theorem ordered (p : Arrow m d) (u v : Vtx m) (h : u < v) :
    diagonal p u < diagonal p v := by
  rcases Nat.eq_or_lt_of_le (Ordinal.monotone p (Fin.le_of_lt h)) with e|e
  · have a := Fin.ext (show (atVertex p u).val = (atVertex p v).val from e)
    unfold diagonal
    rw [a]
    exact (same _ _ _ _).mpr h
  exact separated (uniform d m) (i := atVertex p u) (j := atVertex p v) e u v

def embedAt (p : Arrow m d) : Arrow m (length (uniform d m)) :=
  arrowOf (diagonal p) (ordered p)

theorem embed_inc (p : Arrow m d) : Increasing (embedAt p) := arrowOf_inc _ _

theorem embed_over (p : Arrow m d) : (embedAt p).comp (collapse (uniform d m)) = p :=
  by_vtx fun v => block (uniform d m) (atVertex p v) v

theorem embed_nat {p : Arrow m d} {q : Arrow n d} (f : ord.Hom m n) (h : f.val.comp q = p) :
    f.val.comp (embedAt q) = (embedAt p).comp (total (repeatAt d f)) := by
  subst p
  exact by_vtx fun v => (total_at (repeatAt d f) (atVertex (f.val.comp q) v) v).symm

def inside (x : Vtx d → Nat) : arrows x (uniform d (length x)) :=
  fun i => ⟨_,place_inc x i⟩

theorem diagonal_total (x : Vtx d → Nat) : embedAt (collapse x) = total (inside x) := by
  apply by_pos
  intro i v
  exact (congrArg (fun j => pos (uniform d (length x)) j (pos x i v)) (block x i v)).trans
    (total_at (inside x) i v).symm

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
