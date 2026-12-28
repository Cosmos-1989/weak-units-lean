module
public import WeakUnits.PlanarExpressions

@[expose] public section

/-! # The global and local occurrence embeddings used to form the actual partitions -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Interval Interval.Stack
abbrev Plan (a : Cell3 Z) := Over (strict Z).high.stack a

theorem inside (Z : Three P) : Direction (strict Z).high.vertical .vertical :=
  ⟨fun _ => rfl,fun _ _ e => e,rfl⟩

theorem beside (Z : Three P) : Direction (strict Z).high.row .horizontal :=
  ⟨fun _ => rfl,fun _ _ _ => trivial,rfl⟩

theorem global (p : Plan a) : Built a p.label.tile (fun _ => True) p.label.combine := by
  have h := p.label.combine_expression (inside Z) (beside Z)
  erw [p.total] at h
  exact h

theorem local_at {p q : Plan a} (e : p.Refines q) (i : Place p.shape) :
    Built (p.label.tile i) q.label.tile (Visits e.map i) (q.label.portion e.map i) := by
  have h := q.label.part_expression (inside Z) (beside Z) e.map i
  erw [e.value] at h
  exact h

theorem whole (p : Plan a) :
    ∃ (X : Assembly Z) (u : Expression p.label.tile (fun _ => True) p.label.combine X)
      (w : X.arrow = a), ∀ i,
        indexAt X a w ∘ u.tag i trivial = ((spaceAssembly a).whole p).name i trivial := by
  obtain ⟨X,u,w,v⟩ := (global p).actual ((spaceAssembly a).whole p)
  exact ⟨X,u,w,fun i => v i trivial⟩

theorem part {p q : Plan a} (e : p.Refines q) (i : Place p.shape) :
    ∃ (X : Assembly Z)
      (u : Expression q.label.tile (Visits e.map i) (q.label.portion e.map i) X)
      (w : X.arrow = p.label.tile i), ∀ j (h : Visits e.map i j),
        indexAt X (p.label.tile i) w ∘ u.tag j h =
          ((spaceAssembly a).piece e i).name j h :=
  (local_at e i).actual ((spaceAssembly a).piece e i)

end Register
end
end WeakUnits.Rewriting.Marked
