module
public import WeakUnits.DistinctComparison

@[expose] public section

/-! # The incidence graph of the named wires of a free planar word -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ports
open Wiring.Address
variable {G : U.Ends → Type} {l r m s n : Forest} {i j k : Nat}
    {α β γ : Name} {x y z : Tile G} {u v w : Tile (Tagged G)} {D : Widths U}
    {χ : Name → Prop}

def incident (D : Widths U) {w} (t : Tagged G w) (a : Name) : Prop :=
  a ∈ t.2 ∨ a ∈ children (first t.2) (D.len (Tile.symbol t).tgt)

open Classical in
def together (D : Widths U) (G : U.Ends → Type) (a b : Name) : Weight (Tagged G) where
  onGen t := if incident D t a ∧ incident D t b then 1 else 0

/-- Vertices are wires. There is an edge if two wires touch a common box. -/
def adjacent (D : Widths U) (u : Tile (Tagged G)) (a b : Name) :=
  0 < (together D G a b).count u

abbrev vertex (D : Widths U) (u : Tile (Tagged G)) (a : Name) := adjacent D u a a

def constantOn (D : Widths U) (u : Tile (Tagged G)) (χ : Name → Prop) :=
  ∀ ⦃a b⦄, adjacent D u a b → χ a = χ b

def Connected (D : Widths U) (u : Tile (Tagged G)) :=
  ∀ ⦃a b⦄, vertex D u a → vertex D u b → Nonempty (Obstruction.Route (adjacent D u) a b)

theorem at_letter {w} {t : Tagged G w} :
    adjacent D (Tile.symbol t) α β ↔ incident D t α ∧ incident D t β := by
  simp only [adjacent,Weight.single,together]
  split <;> simp_all

theorem joined {d : Fin 4} (p : Product (free U.next (Tagged G)) d u v w) :
    adjacent D w α β ↔ adjacent D u α β ∨ adjacent D v α β := by
  unfold adjacent
  rw [Weight.add _ p]
  omega

theorem endpoints (h : adjacent D u α β) : vertex D u α ∧ vertex D u β := by
  revert h
  refine Tile.induction (F := fun u => adjacent D u α β → vertex D u α ∧ vertex D u β)
    ?_ ?_ ?_ u
  · intro w g k
    obtain ⟨a,b⟩ := at_letter.mp k
    exact ⟨at_letter.mpr ⟨a,a⟩,at_letter.mpr ⟨b,b⟩⟩
  all_goals
    intro a b c p l r h
    rcases (joined p).mp h with k|k
    · exact ⟨(joined p).mpr (.inl (l k).1),(joined p).mpr (.inl (l k).2)⟩
    exact ⟨(joined p).mpr (.inr (r k).1),(joined p).mpr (.inr (r k).2)⟩

theorem restrict {d : Fin 4} (p : Product (free U.next (Tagged G)) d u v w)
    (h : constantOn D w χ) : constantOn D u χ ∧ constantOn D v χ :=
  ⟨fun _ _ k => h ((joined p).mpr (.inl k)),fun _ _ k => h ((joined p).mpr (.inr k))⟩

theorem criterion : Connected D u ↔
    ∀ χ, constantOn D u χ → ∀ ⦃a b⦄, vertex D u a → vertex D u b → χ a = χ b := by
  constructor
  · intro h χ k a b l r
    obtain ⟨p⟩ := h l r
    clear r
    induction p with
    | start => rfl
    | next _ q ih => exact ih.trans (k q)
    | prev _ q ih => exact ih.trans (k q).symm
  intro h a b l r
  let χ := fun c => Nonempty (Obstruction.Route (adjacent D u) a c)
  have q : constantOn D u χ := by
    intro c d e
    exact propext ⟨fun ⟨p⟩ => ⟨.next p e⟩,fun ⟨p⟩ => ⟨.prev p e⟩⟩
  exact (h χ q l r).mp ⟨.start⟩

end Ports

end
end WeakUnits.Cells.Plane
