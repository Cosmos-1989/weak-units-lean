module
public import WeakUnits.AffectedWires

@[expose] public section

/-! # Neighbouring ports away from a seam must both meet branches -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

def NearIn (D : Widths U) (x : Tile G) :=
  ∀ k, 0 < k → k < D.len x.src →
    (∃ a b, H a b x ∧ D.len a.src = k) ∨ (fromPort D x (k-1) ∧ fromPort D x k)

theorem NearIn.atom {w : U.Ends} (g : G w) : NearIn D (Tile.symbol g) := by
  intro k a b
  have v : 0 < number D (Tile.symbol g) := by
    apply Nat.pos_of_ne_zero
    intro e
    have h := ((no_branch D g).mp e).1
    omega
  right
  have h (i) (p : i < D.len (Tile.symbol g).src) : fromPort D (Tile.symbol g) i :=
    ⟨0,_,⟨p,D.pos _,rfl⟩,v⟩
  exact ⟨h _ (by omega),h _ b⟩

theorem NearIn.across (p : H x y z) (l : NearIn D x) (r : NearIn D y) : NearIn D z := by
  intro k a b
  rw [D.add p.horizontal.1] at b
  rcases Nat.lt_trichotomy k (D.len x.src) with c|c|c
  · rcases l _ a c with ⟨u,v,f,e⟩|⟨u,v⟩
    · obtain ⟨_,_,q⟩ := h_assoc f p
      exact .inl ⟨_,_,q,e⟩
    exact .inr ⟨u.left p,v.left p⟩
  · exact .inl ⟨_,_,p,c.symm⟩
  rcases r (k-D.len x.src) (by omega) (by omega) with ⟨u,v,f,e⟩|⟨u,v⟩
  · obtain ⟨_,g,q⟩ := h_reverse f p
    exact .inl ⟨_,_,q,by rw [D.add g.horizontal.1,e]; omega⟩
  have i := u.right p
  have j := v.right p
  rw [show D.len x.src + (k-D.len x.src-1) = k-1 by omega] at i
  rw [show D.len x.src + (k-D.len x.src) = k by omega] at j
  exact .inr ⟨i,j⟩

def NearOut (D : Widths U) (x : Tile G) :=
  ∀ k, 0 < k → k < D.len x.tgt →
    (∃ a b, H a b x ∧ D.len a.tgt = k) ∨ (toPort D x (k-1) ∧ toPort D x k)

theorem NearOut.atom {w : U.Ends} (g : G w) : NearOut D (Tile.symbol g) := by
  intro k a b
  have v : 0 < number D (Tile.symbol g) := by
    apply Nat.pos_of_ne_zero
    intro e
    have h := ((no_branch D g).mp e).2
    omega
  right
  have h (i) (p : i < D.len (Tile.symbol g).tgt) : toPort D (Tile.symbol g) i :=
    ⟨0,_,⟨D.pos _,p,rfl⟩,v⟩
  exact ⟨h _ (by omega),h _ b⟩

theorem NearOut.across (p : H x y z) (l : NearOut D x) (r : NearOut D y) : NearOut D z := by
  intro k a b
  rw [D.add p.horizontal.2] at b
  rcases Nat.lt_trichotomy k (D.len x.tgt) with c|c|c
  · rcases l _ a c with ⟨u,v,f,e⟩|⟨u,v⟩
    · obtain ⟨_,_,q⟩ := h_assoc f p
      exact .inl ⟨_,_,q,e⟩
    exact .inr ⟨u.left p,v.left p⟩
  · exact .inl ⟨_,_,p,c.symm⟩
  rcases r (k-D.len x.tgt) (by omega) (by omega) with ⟨u,v,f,e⟩|⟨u,v⟩
  · obtain ⟨_,g,q⟩ := h_reverse f p
    exact .inl ⟨_,_,q,by rw [D.add g.horizontal.2,e]; omega⟩
  have i := u.right p
  have j := v.right p
  rw [show D.len x.tgt + (k-D.len x.tgt-1) = k-1 by omega] at i
  rw [show D.len x.tgt + (k-D.len x.tgt) = k by omega] at j
  exact .inr ⟨i,j⟩

end Paths

end
end WeakUnits.Cells.Plane
