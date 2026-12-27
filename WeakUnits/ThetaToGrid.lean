module
public import WeakUnits.ThetaTopTests

@[expose] public section

/-! # Changing from the complete Θ model to the complete iterated Segal model -/

namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}

open Positive Positive.Rect
open Ordinary (Relative RelFun Change)
open Tamsamani (DetectsWeak)

def spaces (n : Nat) := Rect.Direct.category (C := theta n) Models

open Multi (model_iff extension_iff truncated)
theorem spaces_eq (n : Nat) : spaces n = (truncated n).source := by
  have e : (Models (n := n)) = (truncated n).contains :=
    funext fun T => propext (models_iff T)
  rw [spaces,e]
  exact Rect.Direct.category_eq fun _ h => h.1.fibrant.injective

/-- The three changes of diagrams are strict and objectwise weak.
Both functors detect the designated weak equivalences. -/
theorem theta_grid (n : Nat) :
    ∃ (F : RelFun (spaces n) (Rect.Direct.models n))
      (G : RelFun (Rect.Direct.models n) (spaces n)),
      DetectsWeak F ∧ DetectsWeak G ∧
      Nonempty (Change (.identity _) (F.follow G)) ∧
      ∃ R : RelFun (Rect.Direct.models n) (Rect.Direct.models n),
        Nonempty (Change (.identity _) R) ∧ Nonempty (Change (G.follow F) R) := by
  rw [spaces_eq,Rect.Direct.models_eq]
  let P := truncated n
  exact ⟨P.toFold,P.fromFold,fun {X Y} f => model_iff X.property.1 Y.property.1 f,
    fun {X Y} f => extension_iff X.property.1 Y.property.1 f,
    ⟨Tamsamani.changeOfLeg (P.toLeg _)⟩,P.resolution,
    ⟨Tamsamani.changeOfLeg (P.middleLeg _)⟩,⟨Tamsamani.changeOfLeg (P.fromLeg _)⟩⟩

end
end WeakUnits.Theta.Direct
