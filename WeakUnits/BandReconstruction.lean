module
public import WeakUnits.BandEntries

@[expose] public section

/-! # Assembling consecutive labelled pieces into a string -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {X Y : Shape J} {x : J.Obj} {a : B}


abbrev Family (N : System A.next W) (X : Shape J) :=
  ∀ j : Fin X.len, Piece (N.atShape (X.slot j))

def Linked (p : Family N X) :=
  ∀ (k : Nat) (w : k+1 < X.len), (p ⟨k,Nat.lt_of_succ_lt w⟩).tgt = (p ⟨k+1,w⟩).src

variable (l : 0 < X.len) (p : Family N X)

def node : ∀ k, k ≤ X.len → Piece A
  | 0, _ => (p ⟨0,l⟩).src
  | k+1, w => (p ⟨k,w⟩).tgt

theorem left (t : Linked p) (j : Fin X.len) :
    node l p j (Nat.le_of_lt j.isLt) = (p j).src := by
  rcases j with ⟨_|k,w⟩
  · rfl
  exact t k w

theorem same_wall (t : Linked p) (k : Nat) (w : k ≤ X.len) :
    (node l p k w).wall = (node l p 0 (Nat.zero_le _)).wall := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg Piece.wall (left l p t ⟨k,w⟩).symm).trans (ih (Nat.le_of_succ_le w))

theorem fixed (a : B) (u v : A.X a) {x : J.Obj} (s : Piece (N.atShape x))
    (i : (⟨a,u⟩ : Piece A) = s.src) (j : (⟨a,v⟩ : Piece A) = s.tgt) :
    ∃ z : (N.atShape x).X (bd u v), (⟨bd u v,z⟩ : Piece (N.atShape x)) = s := by
  rcases s with ⟨⟨b,r,t⟩,s⟩
  cases i
  cases j
  exact ⟨s,rfl⟩

include l in
theorem build (t : Linked p) : ∃ s : At N X, ∀ j, row s j = p j := by
  let a := (node l p 0 (Nat.zero_le _)).wall
  have u (k) (w : k ≤ X.len) : ∃ z, (⟨a,z⟩ : Piece A) = node l p k w := by
    have aux (a : B) (s : Piece A) (e : s.wall = a) : ∃ z, (⟨a,z⟩ : Piece A) = s := by
      cases e
      exact ⟨_,rfl⟩
    exact aux a _ (same_wall l p t k w)
  let g := fun k w => (u k w).choose
  have cell (j : Fin X.len) := fixed a (g _ (Nat.le_of_lt j.isLt)) (g _ j.isLt) (p j)
    ((u _ _).choose_spec.trans (left l p t j)) (u (j.val+1) j.isLt).choose_spec
  exact ⟨⟨a,⟨g,fun j => (cell j).choose⟩⟩,fun j => (cell j).choose_spec⟩

end Band

end
end WeakUnits.Cells.Plane
