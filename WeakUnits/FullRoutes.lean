module
public import WeakUnits.ExteriorRuns

@[expose] public section

/-! # Full routes and their extensions through horizontal and vertical context -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

def Path (x : Tile G) (l : List (Sigma G)) := ∃ i j, travel D x i j l
variable {D}

theorem nonempty (h : travel D x i j l) : 0 < l.length := by
  revert i j l
  refine Tile.induction (F := fun x => ∀ {i j l}, travel D x i j l → 0 < l.length) ?_ ?_ ?_ x
  · intro w g _ _ _ h
    rw [single] at h
    obtain ⟨_,_,rfl⟩ := h
    exact Nat.zero_lt_one
  · intro _ _ _ p a b _ _ _ h
    rw [horizontal D p] at h
    rcases h with h|⟨_,_,_,_,h⟩
    · exact a h
    exact b h
  intro _ _ _ p a _ _ _ _ h
  rw [vertical D p] at h
  obtain ⟨_,_,_,u,_,rfl⟩ := h
  rw [List.length_append]
  exact Nat.add_pos_left (a u) _

namespace Path

theorem pos (p : Path D x l) : 0 < l.length := by
  obtain ⟨_,_,h⟩ := p; exact nonempty h

theorem bound_depth (p : Path D x l) : depth D l ≤ number D x := by
  obtain ⟨_,_,h⟩ := p; exact limit _ _ h

theorem horiz (p : H x y z) : Path D z l ↔ Path D x l ∨ Path D y l := by
  unfold Path
  rw [horizontal D p]
  constructor
  · rintro ⟨i,j,h|⟨k,r,_,_,h⟩⟩
    · exact .inl ⟨i,j,h⟩
    exact .inr ⟨k,r,h⟩
  rintro (⟨i,j,h⟩|⟨i,j,h⟩)
  · exact ⟨i,j,.inl h⟩
  exact ⟨_,_,.inr ⟨i,j,rfl,rfl,h⟩⟩

theorem split (p : Vt x y z) (h : Path D z l) :
    ∃ m n, Path D x m ∧ Path D y n ∧ l = m ++ n := by
  unfold Path at h
  rw [vertical D p] at h
  obtain ⟨i,j,k,m,n,a,b,e⟩ := h
  exact ⟨_,_,⟨i,_,a⟩,⟨_,j,b⟩,e⟩

theorem after (p : Vt x y z) (h : Path D x l) :
    ∃ m, Path D z (l ++ m) := by
  obtain ⟨_,_,e⟩ := h
  obtain ⟨_,_,v⟩ := start D y (p.vertical.2.1 ▸ (bound D x e).2)
  unfold Path
  rw [vertical D p]
  exact ⟨_,_,_,_,_,_,e,v,rfl⟩

theorem before (p : Vt x y z) (h : Path D y l) :
    ∃ m, Path D z (m ++ l) := by
  obtain ⟨_,_,e⟩ := h
  obtain ⟨_,_,v⟩ := finish D x (p.vertical.2.1.symm ▸ (bound D y e).1)
  unfold Path
  rw [vertical D p]
  exact ⟨_,_,_,_,_,_,v,e,rfl⟩

end Path

theorem hv {i} (p : Product (free U.next G) i x y z) : H x y z ∨ Vt x y z := by
  cases p with
  | join p =>
    rcases Expression.direction p with rfl|rfl
    · exact .inl (.join p _ _)
    exact .inr (.join p _ _)

end Paths

end
end WeakUnits.Cells.Plane
