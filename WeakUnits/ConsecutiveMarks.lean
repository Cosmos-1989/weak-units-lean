module
public import WeakUnits.PinnedSpines

@[expose] public section

/-! # Propagation of a marking from elementary intervals to all subintervals -/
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

open Ordinal (arrowOf arrowOf_inc)
open Blocks.Shear (double)

def segment (i j : Vtx m) (h : i < j) : ord.Hom (1 : Nat) m := by
  let f : Vtx 1 → Vtx m := fun t => if t.val = 0 then i else j
  have s (u v : Vtx 1) (e : u < v) : f u < f v := by
    change u.val < v.val at e
    have t : v.val < 2 := v.isLt
    have a : u.val = 0 := by omega
    have b : v.val ≠ 0 := by omega
    simpa only [f,ite_eq_left a,ite_eq_right b] using h
  exact ⟨arrowOf f s,arrowOf_inc f s⟩

def three (i j l : Vtx m) (h : i < j) (e : j < l) : ord.Hom (2 : Nat) m := by
  let f : Vtx 2 → Vtx m := fun t => if t.val = 0 then i else if t.val = 1 then j else l
  have s (u v : Vtx 2) (d : u < v) : f u < f v := by
    change u.val < v.val at d
    have p : v.val < 3 := v.isLt
    unfold f
    repeat (any_goals split)
    all_goals first | omega | exact h | exact e | exact Fin.lt_trans h e
  exact ⟨arrowOf f s,arrowOf_inc f s⟩

def unitStep (j : Fin m) := segment j.castSucc j.succ Fin.castSucc_lt_succ

theorem propagate (L : ord.Hom (1 : Nat) m → Prop)
    (c : ∀ f : ord.Hom (2 : Nat) m, L (ord.mul (first 1) f) →
      L (ord.mul (last 1) f) → L (ord.mul (long 1) f))
    (u : ∀ j, L (unitStep j)) (f : ord.Hom (1 : Nat) m) : L f := by
  have t (i j : Vtx m) (h : i < j) : L (segment i j h) := by
    induction j using Fin.induction with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ j ih =>
      by_cases e : i = j.castSucc
      · subst i
        exact u j
      have b : i < j.castSucc := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun v => e (Fin.ext v))
      let g := three i j.castSucc j.succ b Fin.castSucc_lt_succ
      rw [show segment i j.succ h = ord.mul (long 1) g from double rfl rfl]
      apply c
      · rw [show ord.mul (first 1) g = segment i j.castSucc b from double rfl rfl]
        exact ih b
      rw [show ord.mul (last 1) g = unitStep j from double rfl rfl]
      exact u j
  have e : atVertex f.val 0 < atVertex f.val 1 :=
    f.property _ _ (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_lt_succ _)
  exact (congrArg L (show segment _ _ e = f from double rfl rfl)).mp (t _ _ e)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
