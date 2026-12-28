module
public import WeakUnits.SlotEvents

@[expose] public section

/-! # Characterizing the top ordinal map on events of each visited slot -/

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

def rank (i : Place p.shape) (x : Event (p.label.tile i)) : Fin (c i).n :=
  ((spaceAssembly a).blocks (attached₃ Z) c i).block (tagged s i x)

theorem exhaustive (i : Place p.shape) : Function.Surjective (tagged s i) := by
  intro x
  obtain ⟨y,k⟩ := (occurrence s i x.val).mp x.property
  exact ⟨y,Subtype.ext k⟩

theorem rank_onto (i : Place p.shape) : Function.Surjective (rank s c i) := by
  intro k
  obtain ⟨x,rfl⟩ := ((spaceAssembly a).blocks (attached₃ Z) c i).onto k
  obtain ⟨y,rfl⟩ := exhaustive s i x
  exact ⟨y,rfl⟩

theorem tag_inside (i : Place p.shape) (j : Place q.shape) (h : Visits e.map i j)
    (x : Event (q.label.tile j)) :
    Ranked.includeEvent (Cutting.Assembly.inside (U := spaceAssembly a)
      (e := e) (i := i) (j := j) h) (tagged t j x) =
      tagged s i ((v i).embed j h x) :=
  Subtype.ext (congrFun (nested e i j h s t (v i)) x)

def LabelCounts (f : (spaceAssembly a).Arrows c b₁ e) : Prop :=
  ∀ (i : Place p.shape) (j : Place q.shape) (h : Visits e.map i j)
    (k : Nat) (hk : k ≤ (c i).n) (x : Event (q.label.tile j)),
    (rank t b₁ j x).val < (f i j h).atV k hk ↔
      (rank s c i ((v i).embed j h x)).val < k

theorem counts_iff (f : (spaceAssembly a).Arrows c b₁ e) :
    LabelCounts s t e v c b₁ f ↔ (spaceAssembly a).Counts (attached₃ Z) c b₁ e f := by
  constructor
  · intro g i j h k hk y
    obtain ⟨x,rfl⟩ := exhaustive t j y
    erw [tag_inside s t e v i j h x]
    exact g i j h k hk x
  intro g i j h k hk x
  have u := g i j h k hk (tagged t j x)
  erw [tag_inside s t e v i j h x] at u
  exact u

end Register
end
end WeakUnits.Rewriting.Marked
