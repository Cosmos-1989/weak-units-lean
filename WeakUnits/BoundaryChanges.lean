module
public import WeakUnits.PortBoundaries

@[expose] public section

/-! # A change of colour at a horizontal junction propagates to its output junction -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ports
open Wiring.Address
variable {G : U.Ends → Type} {l r m s n : Forest} {i j k : Nat}
    {α β γ : Name} {x y z : Tile G} {u v w : Tile (Tagged G)} {D : Widths U}
    {χ : Name → Prop}

namespace Flow

def Ends (χ : Name → Prop) (l m : Forest) :=
  χ (atWire l 0) = χ (atWire m 0) ∧
    χ (atWire l (l.length - 1)) = χ (atWire m (m.length - 1))

theorem ends (h : Flow D u l m) (e : constantOn D u χ) : Ends χ l m := by
  revert e
  refine induction (F := fun u l m => constantOn D u χ → Ends χ l m) ?_ ?_ ?_ h
  · intro w g l m p e
    have j : ∀ i j, i < l.length → j < m.length → χ (atWire l i) = χ (atWire m j) :=
      fun i j a b => e (at_letter.mpr ⟨p.touches.mpr (.inl (inside a)),p.touches.mpr (.inr (inside b))⟩)
    obtain ⟨a,b⟩ := p.pos
    exact ⟨j _ _ a b,j _ _ (by omega) (by omega)⟩
  · intro u v w l m r s p q t a b e
    unfold Ends
    rw [left q.pos.1,left q.pos.2,tail t.pos.1,tail t.pos.2]
    exact ⟨(a (restrict p e).1).1,(b (restrict p e).2).2⟩
  intro u v w l m n p q t a b e
  have j := a (restrict p e).1
  have k := b (restrict p e).2
  exact ⟨j.1.trans k.1,j.2.trans k.2⟩

theorem middle (p : H u v w) (q : Flow D u l r) (t : Flow D v m s) (e : constantOn D w χ)
    (h : Break χ (l ++ m) l.length) : Break χ (r ++ s) r.length := by
  have a := (boundary q.pos.1 t.pos.1).mp h
  rw [(q.ends (restrict p e).1).2,(t.ends (restrict p e).2).1] at a
  exact (boundary q.pos.2 t.pos.2).mpr a

def Follows (D : Widths U) (u : Tile (Tagged G)) (l m : Forest) :=
  ∀ ⦃χ k⦄, constantOn D u χ → Break χ l k →
    ∃ a b, H a b u ∧ D.len a.src = k ∧ Break χ m (D.len a.tgt)

theorem across (p : H u v w) (q : Flow D u l r) (t : Flow D v m s)
    (a : Follows D u l r) (b : Follows D v m s) : Follows D w (l ++ m) (r ++ s) := by
  intro χ k e h
  rcases Nat.lt_trichotomy k l.length with j|rfl|j
  · obtain ⟨i,y,f,g,z⟩ := a (restrict p e).1 (h.leftward j)
    obtain ⟨c,_,d⟩ := h_assoc f p
    exact ⟨i,c,d,g,z.append s⟩
  · exact ⟨u,v,p,q.widths.1.symm,q.widths.2 ▸ middle p q t e h⟩
  obtain ⟨i,y,f,g,z⟩ := b (restrict p e).2 (h.rightward j)
  obtain ⟨c,d,k⟩ := h_reverse f p
  exact ⟨c,y,k,by rw [D.add d.horizontal.1,← q.widths.1,g]; omega,
    by rw [D.add d.horizontal.2,← q.widths.2]; exact z.prepend r⟩

end Flow

end Ports

end
end WeakUnits.Cells.Plane
