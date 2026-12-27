module
public import WeakUnits.RecoverDivision

@[expose] public section

/-! # Coherent displacement of labelled cuts across a vertical product -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

variable {f : Subst G K}

def Suffix (x : Tile G) (b : Stage G) := ∃ a, mul a b = cell x

namespace Suffix
variable {u v : Stage G}

theorem whole (x : Tile G) : Suffix x (cell x) := ⟨blank,rfl⟩
theorem empty (x : Tile G) : Suffix x blank := ⟨cell x,rfl⟩

theorem later (q : Suffix x (mul u v)) : Suffix x v := by
  obtain ⟨p,h⟩ := q
  exact ⟨mul p u,(Stage.assoc _ _ _).trans h⟩

theorem good (q : Suffix x u) : u ≠ failed := by
  rintro rfl
  obtain ⟨p,h⟩ := q
  rw [Stage.zero] at h
  contradiction

end Suffix

def mapped (f : Subst G K) : Stage G → Stage K
  | blank => blank
  | cell a => cell (f.act a)
  | failed => failed

theorem mapped_mul (f : Subst G K) {u v : Stage G} (q : mul u v ≠ failed) :
    mul (mapped f u) (mapped f v) = mapped f (mul u v) := by
  cases u with
  | blank => rfl
  | failed => exact False.elim (q rfl)
  | cell a =>
    cases v with
    | blank => rfl
    | failed => exact False.elim (q rfl)
    | cell b =>
      rcases join_cases a b with h|⟨z,p,h⟩
      · exact False.elim (q h)
      rw [h]
      exact down (f.products p)

theorem blank_factors {u v : Stage G} (q : mul u v = blank) : u = blank ∧ v = blank := by
  cases u with
  | blank => exact ⟨rfl,q⟩
  | failed => contradiction
  | cell a =>
    cases v with
    | blank | failed => contradiction
    | cell b =>
      rcases join_cases a b with h|⟨_,_,h⟩ <;> rw [h] at q <;> contradiction

/-- A cut indexed by its remaining product advances by `head`.
    The products between advanced cuts, including their labels, are `move`.
    The data are only constrained on actual suffixes of the fixed word. -/
structure Slide (f : Subst G K) (x : Tile G) where
  head : Stage G → Stage K
  move : Stage G → Stage G → Stage K
  start : head (cell x) ≠ blank
  last : head blank = blank
  unit : ∀ b, Suffix x b → move blank b = blank
  fixed : ∀ a b, Suffix x (mul a b) → head (mul a b) = blank →
    head b = blank ∧ move a b = mapped f a
  square : ∀ a b, Suffix x (mul a b) →
    mul (mapped f a) (head b) = mul (head (mul a b)) (move a b)
  seq : ∀ a b c, Suffix x (mul a (mul b c)) →
    mul (move a (mul b c)) (move b c) = move (mul a b) c
  strict : ∀ a b, Suffix x (mul (cell a) b) → move (cell a) b ≠ blank


end Panel

end
end WeakUnits.Cells.Plane
