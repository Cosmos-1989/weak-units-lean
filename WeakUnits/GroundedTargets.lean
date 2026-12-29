module
public import WeakUnits.DiscreteBaseRecursion

@[expose] public section

/-! # The same successive completions in every positive dimension above the discrete base -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

open Ordinary (Change Zigzag DiagramInverses LocalizedInverses)
open Pasting (HEquiv)

open Realized (Chosen recursiveTargets)

def targets : (n : Nat) → Chosen n := fun _ A => A.property.actual .unit

theorem target_zero : targets 0 = display := rfl

theorem target_successor (n : Nat) : targets (n+1) = recursiveTargets (n+1) := rfl

theorem target_four : targets 4 = recursiveTargets 4 := rfl

theorem at_zero (A : Model 0) :
    (targets 0 A).obj = ground (carrier A) ∧
    (∀ B : Model 0, ∀ f : Arrow A B,
      (targets 0 A).action (targets 0 B) f = Tower.onGround (underlying f)) ∧
    (∀ B : Model 0, ∀ f : Arrow A B, (Pointwise (send f) ↔ Bij (underlying f))) :=
  ⟨rfl,fun B f => exactly f ((display A).choose (display B) f),fun _ f => detects f⟩

theorem base_comparison :
    Rezk.Kan.RelativeIso forget ∧
    Ordinary.LocalizedInverses realization choose ∧
    Ordinary.LocalizedInverses (Globular.realization 0) choose ∧
    (∀ A : Model 0, ∀ B : Model 0, Nonempty (Pasting.SimpIso
      (Pasting.discrete (Arrow A B)) ((targets 0 A).obj.maps (targets 0 B).obj))) :=
  ⟨iso,inverses,marked_inverses,fun A B => ⟨functions A B⟩⟩

end Ground
end
end WeakUnits.Cells.Native.Globular
