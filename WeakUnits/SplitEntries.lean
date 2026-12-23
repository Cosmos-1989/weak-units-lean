module
public import WeakUnits.UnchangedSlots

@[expose] public section

/-! # Slot labels and vertices of a two-piece refinement -/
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

variable (s : At N X) (i : Fin X.len) (r v : Piece (N.atShape (X.slot i)))

def selectedRow (j : Fin X.len) (k : Fin (X.len+1)) : Piece (N.atShape (X.slot j)) :=
  if e : i = j then e ▸ (if k.val = i.val then r else v) else row s j

theorem left_row : selectedRow s i r v i (front i) = r := by
  simp [selectedRow,front]

theorem right_row : selectedRow s i r v i (back i) = v := by
  simp [selectedRow,back]

def splitNode (k : Nat) (w : k ≤ X.len+1) :=
  if b : k ≤ i.val then edge s k (by omega)
  else if k = i.val+1 then r.tgt else edge s (k-1) (by omega)

theorem at_old (j : Nat) (w : j ≤ X.len) :
    splitNode s i r _ ((skipAt i).bound _ w) = edge s j w := by
  simp only [splitNode,skip_value]
  repeat' split
  all_goals first | rfl | omega

theorem at_new : splitNode s i r (i.val+1) (Nat.le_succ_of_le i.isLt) = r.tgt := by
  simp [splitNode,Nat.not_succ_le_self]

variable {s i r v}

theorem selected_faces (p : Product (N.atShape (X.slot i)) ⟨d,h⟩ r v (row s i))
    {j : Fin X.len} {k : Fin (X.len+1)} (g : Cross (skipAt i) j k) :
    (selectedRow s i r v j k).src = splitNode s i r k.val (Nat.le_of_lt k.isLt) ∧
    (selectedRow s i r v j k).tgt = splitNode s i r (k.val+1) k.isLt := by
  have aux (k : Nat) (w : k ≤ X.len+1) (j : Nat) (t : j ≤ X.len)
      (q : k = (skipAt i).atV j t) : splitNode s i r k w = edge s j t := by
    subst k
    exact at_old _ _ _ _ _
  by_cases e : i = j
  · subst j
    obtain ⟨a,b,c⟩ := p.ends rfl
    rcases full_copy g with rfl|rfl
    · rw [left_row]
      exact ⟨a.symm.trans (aux _ _ i.val (Nat.le_of_lt i.isLt)
        (ite_eq_left (Nat.le_refl _)).symm).symm,(at_new _ _ _).symm⟩
    rw [right_row]
    exact ⟨b.symm.trans (at_new _ _ _).symm,c.symm.trans (aux _ _ (i.val+1) i.isLt
      (ite_eq_right (Nat.not_succ_le_self _)).symm).symm⟩
  have z : (skipAt i).atV j.val (Nat.le_of_lt j.isLt) = k.val :=
    Nat.le_antisymm g.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq g.2 (skip_other e)))
  rw [selectedRow,dite_eq_right e]
  exact ⟨(aux _ _ _ _ z.symm).symm,(aux _ _ _ _ ((skip_other e).trans (congrArg Nat.succ z)).symm).symm⟩

end Band

end
end WeakUnits.Cells.Plane
