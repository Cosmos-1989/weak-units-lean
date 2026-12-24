module
public import WeakUnits.PortFlow

@[expose] public section

/-! # Every input and output is incident to a box and every box is fed from the input -/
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

theorem touches {w} {a : Tagged G w} (h : Flow D (Tile.symbol a) l m) :
    incident D a α ↔ α ∈ l ∨ α ∈ m := by
  obtain ⟨rfl,rfl⟩ := h.atom
  rfl

theorem outer (h : Flow D u l m) : ∀ ⦃α⦄, α ∈ l ∨ α ∈ m → vertex D u α := by
  refine induction (F := fun u l m => ∀ ⦃α⦄, α ∈ l ∨ α ∈ m → vertex D u α) ?_ ?_ ?_ h
  · intro w g l m p α a
    exact at_letter.mpr ⟨(touches p).mpr a,(touches p).mpr a⟩
  · intro u v w l m r s p q t a b α k
    apply (joined p).mpr
    simp only [List.mem_append] at k
    rcases k with (x|y)|(x|y)
    · exact .inl (a (.inl x))
    · exact .inr (b (.inl y))
    · exact .inl (a (.inr x))
    exact .inr (b (.inr y))
  intro u v w l m n p q t a b α k
  exact (joined p).mpr (k.imp (fun x => a (.inl x)) (fun y => b (.inr y)))

theorem supply (h : Flow D u l m) (e : constantOn D u χ) (k : vertex D u α) :
    ∃ a ∈ l, χ a = χ α := by
  revert e α
  refine induction (F := fun u l _ => ∀ {α}, constantOn D u χ → vertex D u α →
    ∃ a ∈ l, χ a = χ α) ?_ ?_ ?_ h
  · intro w g l m p α e k
    have b := inside p.pos.1
    exact ⟨_,b,e (at_letter.mpr ⟨(touches p).mpr (.inl b),(at_letter.mp k).2⟩)⟩
  · intro u v w l m r s p q t a b α e k
    rcases (joined p).mp k with z|z
    · obtain ⟨i,j,k⟩ := a (restrict p e).1 z
      exact ⟨i,List.mem_append.mpr (.inl j),k⟩
    obtain ⟨i,j,k⟩ := b (restrict p e).2 z
    exact ⟨i,List.mem_append.mpr (.inr j),k⟩
  intro u v w l m n p q t a b α e k
  rcases (joined p).mp k with z|z
  · exact a (restrict p e).1 z
  obtain ⟨i,j,k⟩ := b (restrict p e).2 z
  obtain ⟨x,y,w⟩ := a (restrict p e).1 (q.outer (.inr j))
  exact ⟨x,y,w.trans k⟩

theorem roots (h : Flow D u l m) (e : Separate l) (k : vertex D u α) :
    Below l α := by
  revert e α
  refine induction (F := fun u l _ => ∀ {α}, Separate l → vertex D u α → Below l α) ?_ ?_ ?_ h
  · intro w g l m p α e k
    rcases (p.touches.mp (at_letter.mp k).1) with a|a
    · exact ⟨α,a,⟨[],List.append_nil _⟩⟩
    have q := (decorate D G).flip.swap p.choose_spec
    exact (clean q e).refines _ a
  · intro u v w l m r s p q t a b α e k
    obtain ⟨i,j,_⟩ := List.pairwise_append.mp e
    exact below_iff.mpr (((joined p).mp k).imp (a i) (b j))
  intro u v w l m n p q t a b α e k
  rcases (joined p).mp k with z|z
  · exact a e z
  have j := clean ((decorate D G).flip.swap q.choose_spec) e
  exact j.refines.down (b j.clean z)

end Flow

end Ports

end
end WeakUnits.Cells.Plane
