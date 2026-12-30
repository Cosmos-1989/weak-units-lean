module
public import WeakUnits.FourTowerEquivalence
public import WeakUnits.AutomaticUnitPreservation

@[expose] public section

/-! # The four-dimensional local test forces the preservation of every marked disk -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Positive
noncomputable section
variable {U V : Four.{0}} (r : Recursive U) (s : Recursive V) {p : StrictMap U V}

include r s

theorem unital_of_local (e : StrictMap.LocalTest p) : StrictMap.Unital p :=
  (marked_iff r s).mp (Tower.Strict.marked_of_dk r.tower s.tower ((local_dk s).mpr e))

theorem unital_of_weak (e : StrictMap.Weak p) : StrictMap.Unital p :=
  (marked_iff r s).mp (Tower.Strict.marked_of_dk r.tower s.tower ((dk_iff r s).mpr e))

theorem weak_iff_marked_equivalence :
    StrictMap.Weak p ↔ ∃ e : (strict p).Marked, Realization.Pointwise (e.action .unit) := by
  rw [← dk_iff r s,Tower.Strict.dk_iff_realized r.tower s.tower]
  exact ⟨fun ⟨e,h⟩ => ⟨e,h .unit⟩,fun ⟨e,h⟩ => ⟨e,fun _ => h⟩⟩

end
end WeakUnits.Cells.Native.FourNerve
