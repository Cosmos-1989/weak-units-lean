module
public import WeakUnits.WalkingTestEquivalence

@[expose] public section

/-! # Equivalence between the stated conditions on Θ-spaces and recursive Rezk completeness -/
namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
open Positive.Outer (CompleteSegal)
open Positive.Outer.Axes (walking_homs homs_segal)
open Support (thetaSystem)

theorem recursive_iff (T : Pre (theta n)) (k : SegalFibrant (thetaSystem n) T) :
    CompleteSegal T ↔ RezkHoms n T := by
  induction n with
  | zero => exact ⟨fun _ => trivial,fun _ => ⟨k,True.intro⟩⟩
  | succ n ih =>
    refine (walking_homs k).trans (and_congr (walking_test (C := theta n) T).symm ?_)
    exact forall_congr' fun a => forall_congr' fun b => ih _ (homs_segal k a b)

theorem recursive_axes {T : Pre (theta n)} (k : Segal T) : Axes n T ↔ RezkHoms n T :=
  (show Axes n T ↔ Segal T ∧ Axes n T from ⟨fun h => ⟨k,h⟩,And.right⟩).trans
    ((complete_iff T).trans (recursive_iff T ((segal_iff T).mp k)))

theorem recursive_models (n : Nat) (T : Pre (theta n)) :
    (Segal T → (Axes n T ↔ RezkHoms n T)) ∧
      (Models T ↔ Segal T ∧ RezkHoms n T ∧ Top n T) := by
  refine ⟨recursive_axes,?_⟩
  exact ⟨fun h => ⟨h.1,(recursive_axes h.1).mp h.2.1,h.2.2⟩,
    fun h => ⟨h.1,(recursive_axes h.1).mpr h.2.1,h.2.2⟩⟩

end
end WeakUnits.Theta.Direct
