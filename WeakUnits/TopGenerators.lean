module
public import WeakUnits.TopRestriction
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # Generators for complete Θ-spaces with discrete top homotopy types -/

namespace WeakUnits.Theta.Positive.Models
open Site Entire SmallObject
open Pasting (Simp Map KanFibration TrivialFibration Truncated HEquiv)
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (Top truncated)
noncomputable section
variable {n : Nat} {X Y Z T : Pre (theta n)}

abbrev Model (X : Pre (theta n)) := (truncated n).contains X

abbrev Index (n : Nat) := Realization.Completion.Keys n ⊕ Nat

def tests (n : Nat) : Index n → Test (theta n)
  | .inl i => Realization.Completion.tests n i
  | .inr m => TopTests.generator n m

theorem valid (k : Model X) (i : Index n) :
    TrivialFibration ((tests n i).inc.into X) := by
  cases i with
  | inl j => exact Realization.Completion.valid k.1 j
  | inr m => exact TopTests.top_valid k.1.fibrant.injective k.2 m

theorem criterion (k : InjectiveFibrant X) (l : ∀ i, Extends (tests n i).inc X) : Model X :=
  ⟨Realization.Completion.criterion k (fun i => l (.inl i)),
    TopTests.top_criterion k (fun m => l (.inr m))⟩

theorem extensions (X : Pre (theta n)) :
    Model X ↔ InjectiveFibrant X ∧ ∀ i, Extends (tests n i).inc X := by
  refine ⟨fun k => ⟨k.1.fibrant.injective,?_⟩,fun h => criterion h.1 h.2⟩
  intro i f
  obtain ⟨s⟩ := Pasting.TrivialFibration.contracts (valid k i)
  exact ⟨Transform.forget (s.sectionMap.app f.plain),congrArg Transform.forget (s.right f.plain)⟩

theorem enriched (X : Pre (theta n)) :
    Model X ↔ InjectiveFibrant X ∧ ∀ i, TrivialFibration ((tests n i).inc.into X) := by
  refine ⟨fun k => ⟨k.1.fibrant.injective,valid k⟩,fun h => criterion h.1 ?_⟩
  intro i f
  obtain ⟨s⟩ := Pasting.TrivialFibration.contracts (h.2 i)
  exact ⟨Transform.forget (s.sectionMap.app f.plain),congrArg Transform.forget (s.right f.plain)⟩

end
end WeakUnits.Theta.Positive.Models
