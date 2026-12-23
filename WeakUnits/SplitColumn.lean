module
public import WeakUnits.SplitEntries

@[expose] public section

/-! # Realizing an internal product as an active refinement of labelled shapes -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {X Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


open Insertion
variable {i : Fin X.len} {s : At N X} {t : At N (twice X i)} {h : d < 4}

variable {r v : Piece (N.atShape (X.slot i))}

theorem split_at (p : Product (N.atShape (X.slot i)) ⟨d,h⟩ r v (row s i)) :
    ∃ t : At N (twice X i), merge h i t = s ∧ before t = r ∧ after t = v := by
  let slots : Family N (twice X i) := fun j => selectedRow s i r v (copyOf i j) j
  have k : Linked slots := by
    intro j v
    exact (selected_faces p (copied i ⟨j,Nat.lt_of_succ_lt v⟩)).2.trans
      (selected_faces p (copied i ⟨j+1,v⟩)).1.symm
  obtain ⟨t,u⟩ := build (Nat.zero_lt_succ _) slots k
  have eq (j : Fin X.len) (k : Fin (X.len+1)) (e : Cross (skipAt i) j k) :
      part t j k e = selectedRow s i r v j k := by
    obtain rfl := (of_copy e).symm
    exact (same_part t k).trans (u k)
  have a : before t = r := (eq _ _ (front_in i)).trans (left_row _ _ _ _)
  have b : after t = v := (eq _ _ (back_in i)).trans (right_row _ _ _ _)
  refine ⟨t,ext (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) ?_,a,b⟩
  intro j
  by_cases c : i = j
  · subst j
    have l := join_parts h t
    rw [a,b] at l
    exact l.unique p
  obtain ⟨k,l⟩ := (skip_strict i).hits j
  exact (unchanged h t c l).trans ((eq j _ l).trans (dite_eq_right c))

end Band

end
end WeakUnits.Cells.Plane
