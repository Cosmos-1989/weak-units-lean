module
public import WeakUnits.SlotSubstitution

@[expose] public section

/-! # Realization by actual iterated substitutions of a family of three-arrows -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {I : Type} {b₀ : I → Cell3 Z} {S T : I → Prop} {X Y : Assembly Z}
  {m l : (I → Cell3 Z) → Cell3 Z}

/-- A witness contains an expression with genuine binary pairings,
a literal value and the inclusions in its disjoint union of events. -/
def Built (a : Cell3 Z) (b₀ : I → Cell3 Z) (S : I → Prop) (m : (I → Cell3 Z) → Cell3 Z) :=
  ∃ X : Assembly Z, X.arrow = a ∧ Nonempty (Expression b₀ S m X)

theorem Built.idle (b₀ : I → Cell3 Z) (h : a.count = 0) :
    Built a b₀ (fun _ => False) (fun _ => a) :=
  ⟨display a,rfl,⟨.idle a h⟩⟩

theorem Built.slot (b₀ : I → Cell3 Z) (i : I) :
    Built (b₀ i) b₀ (fun k => k = i) (fun s => s i) :=
  ⟨display (b₀ i),rfl,⟨.slot i⟩⟩

theorem Built.pair (u : Built a b₀ S m) (v : Built b b₀ T l)
    (e : d.Fits a.src b.src) (z : ∀ i, S i → T i → False) :
    Built (d.lower a b) b₀ (fun i => S i ∨ T i) (fun s => d.lower (m s) (l s)) := by
  obtain ⟨X,rfl,⟨p⟩⟩ := u
  obtain ⟨Y,rfl,⟨q⟩⟩ := v
  exact ⟨join d X Y e,rfl,⟨.pair d p q e z⟩⟩

theorem Built.actual (u : Built a b₀ S m) (L : (spaceBook Z).Regions a b₀ S m) :
    ∃ (X : Assembly Z) (p : Expression b₀ S m X) (w : X.arrow = a),
      ∀ i h, indexAt X a w ∘ p.tag i h = L.name i h := by
  obtain ⟨X,w,⟨p⟩⟩ := u
  exact ⟨X,p,w,p.agrees w L⟩

end Register
end
end WeakUnits.Rewriting.Marked
