module
public import WeakUnits.PathWeights

@[expose] public section

/-! # Input and output wires lying on a path through at least one branch -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

def fromPort (x : Tile G) (i : Nat) := ∃ j l, travel D x i j l ∧ 0 < depth D l
def toPort (x : Tile G) (j : Nat) := ∃ i l, travel D x i j l ∧ 0 < depth D l

variable {D}

theorem fromPort.down (h : fromPort D x i) (p : Vt x y z) : fromPort D z i := by
  obtain ⟨_,_,r,v⟩ := h
  obtain ⟨_,_,t⟩ := start D y (p.vertical.2.1 ▸ (bound D x r).2)
  unfold fromPort
  rw [vertical D p]
  exact ⟨_,_,⟨_,_,_,r,t,rfl⟩,by unfold depth; rw [append]; exact Nat.add_pos_left v _⟩

theorem toPort.up (h : toPort D y j) (p : Vt x y z) : toPort D z j := by
  obtain ⟨_,_,r,v⟩ := h
  obtain ⟨_,_,t⟩ := finish D x (p.vertical.2.1.symm ▸ (bound D y r).1)
  unfold toPort
  rw [vertical D p]
  exact ⟨_,_,⟨_,_,_,t,r,rfl⟩,by unfold depth; rw [append]; exact Nat.add_pos_right _ v⟩

theorem fromPort.back (h : fromPort D y j) (p : Vt x y z) (q : travel D x i j m) :
    fromPort D z i := by
  obtain ⟨_,_,r,v⟩ := h
  unfold fromPort
  rw [vertical D p]
  exact ⟨_,_,⟨_,_,_,q,r,rfl⟩,by unfold depth; rw [append]; exact Nat.add_pos_right _ v⟩

theorem toPort.forth (h : toPort D x i) (p : Vt x y z) (q : travel D y i j m) :
    toPort D z j := by
  obtain ⟨_,_,r,v⟩ := h
  unfold toPort
  rw [vertical D p]
  exact ⟨_,_,⟨_,_,_,r,q,rfl⟩,by unfold depth; rw [append]; exact Nat.add_pos_left v _⟩

theorem fromPort.left (h : fromPort D x i) (p : H x y z) : fromPort D z i := by
  obtain ⟨_,_,r,v⟩ := h
  unfold fromPort
  rw [horizontal D p]
  exact ⟨_,_,.inl r,v⟩

theorem toPort.left (h : toPort D x i) (p : H x y z) : toPort D z i := by
  obtain ⟨_,_,r,v⟩ := h
  unfold toPort
  rw [horizontal D p]
  exact ⟨_,_,.inl r,v⟩

theorem fromPort.right (h : fromPort D y i) (p : H x y z) : fromPort D z (D.len x.src + i) := by
  obtain ⟨_,_,r,v⟩ := h
  unfold fromPort
  rw [horizontal D p]
  exact ⟨_,_,.inr ⟨_,_,rfl,rfl,r⟩,v⟩

theorem toPort.right (h : toPort D y i) (p : H x y z) : toPort D z (D.len x.tgt + i) := by
  obtain ⟨_,_,r,v⟩ := h
  unfold toPort
  rw [horizontal D p]
  exact ⟨_,_,.inr ⟨_,_,rfl,rfl,r⟩,v⟩

theorem straddle (D : Widths U) (p : H x y z) :
    (∃ l, travel D z (D.len x.src-1) (D.len x.tgt-1) l) ∧
    (∃ l, travel D z (D.len x.src) (D.len x.tgt) l) := by
  obtain ⟨_,r⟩ := last D x
  obtain ⟨_,t⟩ := first D y
  rw [horizontal D p]
  exact ⟨⟨_,.inl r⟩,⟨_,.inr ⟨0,0,rfl,rfl,t⟩⟩⟩

end Paths

end
end WeakUnits.Cells.Plane
