module
public import WeakUnits.SquarePeriod
public import WeakUnits.SquareSeams
public import WeakUnits.HorizontalLemma
public import WeakUnits.PrimitiveCycle

@[expose] public section

/-! # Integral first homology of the original proper presentation nerve -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

open Panel Short Pasting Pasting.Integral

open Theta.Positive PureSite Native.FreeSource Native.Diagram Wiring.Address
open PureSite.Term (presentations change)

abbrev p : Alphabet.Word (two Box) := disk word
abbrev actual := Bar.nerve (presentations p)

theorem connected : diagram width p :=
  (Ports.connected_iff width word).mpr seamless

theorem as_strings : Nonempty (SimpIso actual (Bar.nerve category)) := by
  obtain ⟨f,g,l,r⟩ := vertical_strings connected
  exact ⟨isoOfInverse f g l r⟩

def coordinates := Classical.choice as_strings

def detected : Primitive actual :=
  (Primitive.mk loop cocycle period).carry coordinates.symm

theorem nontrivial : cls detected.cycle ≠ 0 := detected.nonzero

theorem noncontractible : ¬ Nonempty (Bar.Contracts (presentations p)) :=
  detected.not_contractible

theorem nine : area (readDisk p) = 9 := by
  change area word = 9
  rw [area_add _ _ _ (left false)]
  rfl

theorem two_branches : number width (readDisk p) = 2 := by
  change number width word = 2
  rw [number_add width (left false)]
  rfl

end
end WeakUnits.Cells.Plane.SquareExample
