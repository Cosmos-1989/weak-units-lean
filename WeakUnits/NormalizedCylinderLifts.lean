module
public import WeakUnits.PrescribedEdgeTheorem

@[expose] public section

/-! # Normalizing chosen cylinder lifts at identities by the strict section -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {n : Nat} {A B D : Model n}
namespace Realized
open MG.Edges (Assignment)
variable (P : Chosen n)

abbrev Choices (P : Chosen n) :=
  ∀ {A B} (f : Arrow A B), ((P A).lifts (P B) f).obj 0

def identityLift (A : Model n) : ((P A).lifts (P A) (Arrow.id A)).obj 0 :=
  ⟨Replacement.one (P A).replacement 0,rfl⟩

theorem evaluates_to_id (A : Model n) :
    (P A).evaluate (P A) (f := Arrow.id A) (identityLift P A) = Transform.id _ :=
  (P A).split

def Normal (q : Choices P) := ∀ A, q (Arrow.id A) = identityLift P A

open Classical

def normalized (q : Choices P) : Choices P := by
  intro A B f
  exact if h : A = B ∧ HEq f (Arrow.id A) then by
    obtain ⟨rfl,t⟩ := h
    obtain rfl := eq_of_heq t
    exact identityLift P A
  else q f

theorem normalized_unit (q : Choices P) : Normal P (normalized P q) := by
  intro A
  simp [normalized]

theorem unchanged (q : Choices P) (f : Arrow A B) (h : ¬ (A = B ∧ HEq f (Arrow.id A))) :
    normalized P q f = q f := by
  unfold normalized
  rw [dite_eq_right h]

def chosen : Choices P := normalized P (fun {A B} f => (P A).choose (P B) f)

theorem chosen_one : Normal P (chosen P) := normalized_unit P _

end Realized
end
end WeakUnits.Cells.Native.Globular
