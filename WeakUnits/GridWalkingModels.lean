module
public import WeakUnits.GridWalkingTest
public import WeakUnits.DirectModels

@[expose] public section

/-! # The complete iterated model in every dimension by walking isomorphism tests -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Site Strings
open Pasting (Arrow Map HEquiv WeakMap)
open Multi Prolong Prolong.Full Prolong.Full.InnerIndex
noncomputable section
variable {C : Cat} {Y : Pre (delta C)} {n : Nat}
theorem grid_iff (n : Nat) (U : Pre (product n)) : Iterated n U ↔ RezkGrid n U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Iterated,RezkGrid]
    refine and_congr_right fun a => and_congr_right fun b => and_congr_right fun c => ?_
    have r : Regular U := ⟨(Pasting.injective_iff _).mp a,b,spines_iff.mp c⟩
    exact and_congr (walk_iff r).symm (forall_congr' fun i => ih _)

theorem grid_models (n : Nat) :
    (∀ U, Iterated n U ↔ RezkGrid n U) ∧
    models n = category (C := product n) (fun U => RezkGrid n U ∧ TopDiscrete n U) := by
  refine ⟨grid_iff n,congrArg (category (C := product n)) ?_⟩
  exact funext fun U => propext (and_congr (grid_iff n U) Iff.rfl)

end
end WeakUnits.Theta.Positive.Rect.Direct
