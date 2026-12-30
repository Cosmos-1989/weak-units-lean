module
public import WeakUnits.CompleteThetaWordClasses
public import WeakUnits.EquivalenceSpan

@[expose] public section

/-! # Saturation detected without replacing the category of complete models -/
namespace WeakUnits.Theta.Direct.Local
open Site Positive
open Ordinary (Relative)
noncomputable section
variable {n : Nat} {X Y Z : (spaces n).Obj}

/-- Invertible classes of actual maps admit objectwise homotopy inverses. -/
theorem saturated (n : Nat) : Relative.Saturated (spaces n) := by
  intro X Y f e
  obtain ⟨z,a,b⟩ := e
  obtain ⟨g,rfl⟩ := representative (X := Y) (Y := X) z
  have l := (same_iff ((spaces n).mul f g) ((spaces n).one X)).mp
    (((spaces n).embed.mul f g).trans a)
  have r := (same_iff ((spaces n).mul g f) ((spaces n).one Y)).mp
    (((spaces n).embed.mul g f).trans b)
  exact (weak_iff f).mpr fun t => ⟨g.val t,Row.at_entry l t,Row.at_entry r t⟩

theorem represents_unit (z : (spaces n).loc.Hom X Y) (e : Ordinary.UnitArrow (A := (spaces n).loc) z) :
    ∃ f : (spaces n).Hom X Y, (spaces n).weak f ∧ (spaces n).embed.map f = z := by
  obtain ⟨f,rfl⟩ := representative z
  exact ⟨f,saturated n f e,rfl⟩

end
end WeakUnits.Theta.Direct.Local
