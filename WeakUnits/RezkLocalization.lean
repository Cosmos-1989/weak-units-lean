module
public import WeakUnits.WalkingComponents

@[expose] public section

/-! # Unconditional localization property of the completed relative nerve -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}

/-- The source map on identity components is a trivial fibration.
    Both the edge constraint and the parameter boundary are strict. -/
theorem saturation (d : CSS.Complete Z) : Saturated Z := by
  have h : FibreMap (source Z) := fibre_seq (Closed.fibre (units_closed Z))
    (act_fibration d.fibrant (fun {_ _} _ => Fin.ext (by omega)))
  have t : Invertible (source Z) :=
    (Pin.gate_trivial d).invertible.cancel_left (Pin.initial_inv d)
  obtain ⟨s,l,r⟩ := t
  exact h.trivial s (fun x => l.pre x) r.symm

theorem intervals (d : CSS.Complete Z) : Intervals Z := (saturation d).intervals d

variable {C : Ordinary.Relative.{1,0}}

/-- Mapping property of the relative nerve before reflection. -/
theorem relative (h : Ids C) (d : CSS.Complete Z) : Trivial (restriction h Z) :=
  mapping h d.fibrant (intervals d)

/-- Restriction from the complete Segal reflection of the Rezk nerve to
    functors sending every marked arrow to the component of a degenerate
    edge. This is a trivial fibration of the entire mapping spaces. -/
theorem localization (h : Ids C) (d : CSS.Complete Z) : Trivial (localizedPre h Z) :=
  completed h d (intervals d)

end MG

end
end WeakUnits.Rezk.Kan
