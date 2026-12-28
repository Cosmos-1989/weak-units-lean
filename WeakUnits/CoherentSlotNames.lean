module
public import WeakUnits.GlobalSlotNames

@[expose] public section

/-! # Any choices of the expressions give the same occurrence maps and commute with restriction -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {I : Type} {b₀ : I → Cell3 Z} {S T : I → Prop} {X Y : Assembly Z}
  {m l : (I → Cell3 Z) → Cell3 Z}

open Interval Interval.Stack

structure Substitution (a : Cell3 Z) (b₀ : I → Cell3 Z)
    (S : I → Prop) (m : (I → Cell3 Z) → Cell3 Z) where
  tree : Assembly Z
  term : Expression b₀ S m tree
  value : tree.arrow = a

namespace Substitution
def embed (p : Substitution a b₀ S m) (i : I) (u : S i) : Event (b₀ i) → Event a :=
  indexAt p.tree a p.value ∘ p.term.tag i u

theorem unique (p : Substitution a b₀ S m) (L : (spaceBook Z).Regions a b₀ S m)
    (i : I) (u : S i) : p.embed i u = L.name i u :=
  p.term.agrees p.value L i u

def make (h : Built a b₀ S m) : Substitution a b₀ S m :=
  ⟨h.choose,Classical.choice h.choose_spec.2,h.choose_spec.1⟩

end Substitution

abbrev Whole (p : Plan a) :=
  Substitution a p.label.tile (fun _ => True) p.label.combine

abbrev Part {p q : Plan a} (e : p.Refines q) (i : Place p.shape) :=
  Substitution (p.label.tile i) q.label.tile (Visits e.map i) (q.label.portion e.map i)

def read (p : Plan a) : Whole p := Substitution.make (global p)
def readPart {p q : Plan a} (e : p.Refines q) (i : Place p.shape) : Part e i :=
  Substitution.make (local_at e i)

/-- On every visited slot, restriction is literal composition of
substitution maps for any three expressions with the indicated values. -/
theorem nested {p q : Plan a} (e : p.Refines q) (i : Place p.shape) (j : Place q.shape)
    (h : Visits e.map i j) (s : Whole p) (t : Whole q) (v : Part e i) :
    t.embed j trivial = s.embed i trivial ∘ v.embed j h := by
  rw [t.unique ((spaceAssembly a).whole q),s.unique ((spaceAssembly a).whole p),
    v.unique ((spaceAssembly a).piece e i)]
  exact funext ((spaceAssembly a).coherent e i j h)

end Register
end
end WeakUnits.Rewriting.Marked
