module
public import WeakUnits.CountsOnOccurrences

@[expose] public section

/-! # Weak ordering, empty slots and uniqueness of active maps on occurrence ranks -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {I : Type} {b₀ : I → Cell3 Z} {S T : I → Prop} {X Y : Assembly Z}
  {m l : (I → Cell3 Z) → Cell3 Z}

open Interval Interval.Stack

variable {p q : Plan a} (s : Whole p)

variable (t : Whole q) (e : p.Refines q) (v : ∀ i : Place p.shape, Part e i)
    (c : (spaceAssembly a).Entries (category₃ Z) p)
    (b₁ : (spaceAssembly a).Entries (category₃ Z) q)

theorem rank_weak (i : Place p.shape) (x y : Event (p.label.tile i))
    (h : order (p.label.tile i) x y) : (rank s c i x).val ≤ (rank s c i y).val :=
  ((spaceAssembly a).blocks (attached₃ Z) c i).ordered _ _ ((slot_order s i x y).mpr h)

include s in
theorem empty_iff (i : Place p.shape) :
    (c i).n = 0 ↔ ∀ _ : Event (p.label.tile i), False := by
  refine ⟨fun h x => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (rank s c i x).isLt (Nat.le_of_eq h)),?_⟩
  intro k
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨x,_⟩ := rank_onto s c i ⟨0,h⟩
  exact k x

theorem restricts (f : (spaceAssembly a).Arrows c b₁ e)
    (m : LabelCounts s t e v c b₁ f) :
    (spaceAssembly a).Active c b₁ e f ∧
      ∀ g, LabelCounts s t e v c b₁ g → g = f := by
  have l := ((spaceAssembly a).counts_tracks _ _ _ _).mp ((counts_iff s t e v c b₁ f).mp m)
  exact ⟨l.active,fun g z => (((spaceAssembly a).counts_tracks _ _ _ _).mp
    ((counts_iff s t e v c b₁ g).mp z)).unique l⟩

theorem refines :
    (spaceAssembly a).Allows (attached₃ Z) c b₁ e ↔
      ∃ f, LabelCounts s t e v c b₁ f := by
  refine ((spaceAssembly a).allows_counts (attached₃ Z) c b₁ e).trans ?_
  exact ⟨fun ⟨f,_,g,_⟩ => ⟨f,(counts_iff s t e v c b₁ f).mpr g⟩,fun ⟨f,m⟩ =>
    let k := restricts s t e v c b₁ f m
    ⟨f,k.1,(counts_iff s t e v c b₁ f).mp m,fun g l => k.2 g ((counts_iff s t e v c b₁ g).mpr l)⟩⟩

end Register
end
end WeakUnits.Rewriting.Marked
