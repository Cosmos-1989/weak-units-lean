module
public import WeakUnits.DirectedPaths

@[expose] public section

/-! # Every boundary wire extends to a complete path, including the two outside paths -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

theorem start (x : Tile G) (h : i < D.len x.src) : ∃ j l, travel D x i j l := by
  revert i
  refine Tile.induction (F := fun x => ∀ {i}, i < D.len x.src → ∃ j l, travel D x i j l) ?_ ?_ ?_ x
  · intro w g i h
    exact ⟨0,_,h,D.pos _,rfl⟩
  · intro x y z p l r i h
    rw [horizontal D p]
    rw [D.add p.horizontal.1] at h
    by_cases e : i < D.len x.src
    · obtain ⟨_,_,k⟩ := l e
      exact ⟨_,_,.inl k⟩
    obtain ⟨_,_,k⟩ := r (i := i-D.len x.src) (by omega)
    exact ⟨_,_,.inr ⟨_,_,by omega,rfl,k⟩⟩
  intro x y z p l r i h
  rw [p.vertical.1] at h
  rw [vertical D p]
  obtain ⟨_,_,k⟩ := l h
  obtain ⟨_,_,q⟩ := r (p.vertical.2.1 ▸ (bound D x k).2)
  exact ⟨_,_,_,_,_,k,q,rfl⟩

theorem finish (x : Tile G) (h : j < D.len x.tgt) : ∃ i l, travel D x i j l := by
  revert j
  refine Tile.induction (F := fun x => ∀ {j}, j < D.len x.tgt → ∃ i l, travel D x i j l) ?_ ?_ ?_ x
  · intro w g j h
    exact ⟨0,_,D.pos _,h,rfl⟩
  · intro x y z p l r j h
    rw [horizontal D p]
    rw [D.add p.horizontal.2] at h
    by_cases e : j < D.len x.tgt
    · obtain ⟨_,_,k⟩ := l e
      exact ⟨_,_,.inl k⟩
    obtain ⟨_,_,k⟩ := r (j := j-D.len x.tgt) (by omega)
    exact ⟨_,_,.inr ⟨_,_,rfl,by omega,k⟩⟩
  intro x y z p l r j h
  rw [p.vertical.2.2] at h
  rw [vertical D p]
  obtain ⟨_,_,k⟩ := r h
  obtain ⟨_,_,q⟩ := l (p.vertical.2.1.symm ▸ (bound D y k).1)
  exact ⟨_,_,_,_,_,q,k,rfl⟩

theorem first (x : Tile G) : ∃ l, travel D x 0 0 l := by
  refine Tile.induction (F := fun x => ∃ l, travel D x 0 0 l) ?_ ?_ ?_ x
  · intro w g; exact ⟨_,D.pos _,D.pos _,rfl⟩
  · rintro _ _ _ p ⟨_,l⟩ _
    rw [horizontal D p]
    exact ⟨_,.inl l⟩
  rintro _ _ _ p ⟨_,l⟩ ⟨_,r⟩
  rw [vertical D p]
  exact ⟨_,_,_,_,l,r,rfl⟩

theorem last (x : Tile G) : ∃ l, travel D x (D.len x.src-1) (D.len x.tgt-1) l := by
  refine Tile.induction (F := fun x => ∃ l, travel D x (D.len x.src-1) (D.len x.tgt-1) l)
    ?_ ?_ ?_ x
  · intro w g
    have := D.pos (Tile.symbol g).src
    have := D.pos (Tile.symbol g).tgt
    exact ⟨_,by omega,by omega,rfl⟩
  · rintro a b c p _ ⟨m,l⟩
    rw [horizontal D p,D.add p.horizontal.1,D.add p.horizontal.2]
    have := D.pos b.src
    have := D.pos b.tgt
    exact ⟨m,.inr ⟨_,_,by omega,by omega,l⟩⟩
  rintro _ _ _ p ⟨_,l⟩ ⟨_,r⟩
  rw [vertical D p,p.vertical.1,p.vertical.2.2]
  rw [p.vertical.2.1] at l
  exact ⟨_,_,_,_,l,r,rfl⟩

end Paths

end
end WeakUnits.Cells.Plane
