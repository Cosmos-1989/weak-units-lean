module
public import WeakUnits.StripReading

@[expose] public section

/-! # Projecting an actual seam to all the rows of a column -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

structure Rows (s : Strip G X) (l : Nat) (w : l < Shape.len X) (a b : Tile G) where
  fst : Nat → Tile G
  snd : Nat → Tile G
  parts : ∀ k (h : k ≤ l), H (fst k) (snd k) (boxes s ⟨k,Nat.lt_of_le_of_lt h w⟩)
  left : ∀ k, k < l → (fst k).tgt = (fst (k+1)).src
  right : ∀ k, k < l → (snd k).tgt = (snd (k+1)).src
  start : (fst 0).src = a.src
  stop : (fst l).tgt = a.tgt ∧ (snd l).tgt = b.tgt

namespace Rows
variable {s : Strip G X} {w : l < Shape.len X} {a b c r t v : Tile G}

def begin (w : 0 < Shape.len X) (p : H a b (boxes s ⟨0,w⟩)) : Rows s 0 w a b where
  fst _ := a
  snd _ := b
  parts k h := by obtain rfl := Nat.eq_zero_of_le_zero h; exact p
  left _ h := (Nat.not_lt_zero _ h).elim
  right _ h := (Nat.not_lt_zero _ h).elim
  start := rfl
  stop := ⟨rfl,rfl⟩

def add (R : Rows s l w a b) (z : l+1 < Shape.len X)
    (p : H c r (boxes s ⟨l+1,z⟩)) (u : Vt a c t) (q : Vt b r v) :
    Rows s (l+1) z t v where
  fst i := if i ≤ l then R.fst i else c
  snd i := if i ≤ l then R.snd i else r
  parts k h := by
    by_cases e : k ≤ l
    · rw [ite_eq_left e,ite_eq_left e]
      exact R.parts k e
    rw [ite_eq_right e,ite_eq_right e]
    obtain rfl : k = l+1 := by omega
    exact p
  left k h := by
    rw [ite_eq_left (Nat.le_of_lt_succ h)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
    · rw [ite_eq_right (Nat.not_succ_le_self _)]
      exact R.stop.1.trans u.vertical.2.1
    rw [ite_eq_left (show k+1 ≤ l from e)]
    exact R.left k e
  right k h := by
    rw [ite_eq_left (Nat.le_of_lt_succ h)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
    · rw [ite_eq_right (Nat.not_succ_le_self _)]
      exact R.stop.2.trans q.vertical.2.1
    rw [ite_eq_left (show k+1 ≤ l from e)]
    exact R.right k e
  start := by rw [ite_eq_left (Nat.zero_le _)]; exact R.start.trans u.vertical.1.symm
  stop := by
    rw [ite_eq_right (Nat.not_succ_le_self _),ite_eq_right (Nat.not_succ_le_self _)]
    exact ⟨u.vertical.2.2.symm,q.vertical.2.2.symm⟩

theorem project (D : Widths U) (s : Strip G X) (l : Nat) (w : l < Shape.len X)
    (e : H a b (portion s (Nat.zero_lt_succ l) w)) : Nonempty (Rows s l w a b) := by
  induction l generalizing a b with
  | zero =>
    rw [portion_one] at e
    exact ⟨begin w e⟩
  | succ l ih =>
    obtain ⟨_,_,_,_,f,g,u,v⟩ := Seam.distribute D (portion_last s (Nat.zero_lt_succ l) w) e
    obtain ⟨R⟩ := ih _ f
    exact ⟨R.add w g u v⟩

end Rows

end Band

end
end WeakUnits.Cells.Plane
