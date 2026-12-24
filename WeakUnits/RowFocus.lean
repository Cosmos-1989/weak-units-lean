module
public import WeakUnits.StripVertices

@[expose] public section

/-! # Restriction of a global marked cut to its unique intervening row -/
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

variable {P Q R : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

open Insertion
open Interval
variable {i : Fin P.outer.len} {k : Nat} {W : Weight G} {b : Bool}

def Crosses (s : Strip G X) (i : Fin (Shape.len X)) (k : Nat) :=
  level s i.val (Nat.le_of_lt i.isLt) < k ∧ k < level s (i.val+1) i.isLt

theorem missing {r : Strip G X} (k : Nat) (p : ¬ Shows k r)
    (l : Nat) (w : l ≤ Shape.len X) (h : k < level r l w) : ∃ i, Crosses r i k := by
  induction l with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ l ih =>
    rcases Nat.lt_trichotomy k (level r l (Nat.le_of_succ_le w)) with q|q|q
    · exact ih _ q
    · exact (p ⟨l,_,q.symm⟩).elim
    exact ⟨⟨l,w⟩,q,h⟩

open Focus
variable (W : Weight G) (b : Bool)

theorem top_piece (a : Focus.holds W b (result P s)) (h : 0 < u) (w : u ≤ P.outer.len)
    (v : index W b (result P s) < level s u w) :
    holds W b (portion s h w) ∧ index W b (result P s) = index W b (portion s h w) := by
  rcases Nat.eq_or_lt_of_le w with q|q
  · change u = P.outer.len at q
    subst u
    exact ⟨a,rfl⟩
  rw [level,dite_eq_left h] at v
  exact earlier W b a (portion_split s h q (Nat.le_refl _)) v

theorem in_row (a : Focus.holds W b (result P s))
    (h : Crosses s i (index W b (result P s))) :
    inside W b (boxes s i) ∧
      level s i.val (Nat.le_of_lt i.isLt) + index W b (boxes s i) = index W b (result P s) := by
  obtain ⟨p,q⟩ := top_piece W b a (Nat.zero_lt_succ i.val) i.isLt h.2
  obtain ⟨l,r⟩ := h
  rw [row_level s i] at r
  suffices k : holds W b (boxes s i) ∧
      level s i.val (Nat.le_of_lt i.isLt) + index W b (boxes s i) = index W b (result P s) from
    ⟨⟨k.1,by have := k.2; omega,by have := k.2; omega⟩,k.2⟩
  rcases i with ⟨_|j,w⟩
  · rw [portion_one s w] at p q
    exact ⟨p,(Nat.zero_add _).trans q.symm⟩
  have v := portion_last s (Nat.zero_lt_succ j) w
  have f : level s (j+1) (Nat.le_of_lt w) =
      area (portion s (Nat.zero_lt_succ j) (Nat.le_of_lt w)) :=
    dite_eq_left (Nat.zero_lt_succ j)
  obtain ⟨t,u⟩ := later W b p v (Nat.lt_of_le_of_lt (Nat.le_of_eq f.symm) (Nat.lt_of_lt_of_eq l q))
  exact ⟨t,(congrArg (· + _) f).trans (u.symm.trans q.symm)⟩

end Band

end
end WeakUnits.Cells.Plane
