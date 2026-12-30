module
public import WeakUnits.SuccessiveAssignments

@[expose] public section

/-! # Normalized arrows for arbitrary independently chosen successive completions -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan Tamsamani Transfer
open Ordinary (Relative RelFun)
open Cells.Native.Globular (Display recursive)
open Realization (Pointwise)
noncomputable section
variable {n : Nat} {A B C : Category n}
open MG.Edges (Assignment Prescribes)
variable {P : presentations n}
open Classical

def normal (P : presentations n) (F : Functor A B) : Transform (P A).obj (P B).obj :=
  if h : A = B ∧ HEq F (Functor.id A) then by
    obtain ⟨rfl,_⟩ := h
    exact Transform.id _
  else (P A).action (P B) (onFunctor F)

theorem normal_unit (P : presentations n) (A : Category n) :
    normal P (Functor.id A) = Transform.id _ := by
  simp [normal]

theorem normal_represents (P : presentations n) (F : Functor A B) :
    (P A).Represents (P B) (onFunctor F) (normal P F) := by
  by_cases h : A = B ∧ HEq F (Functor.id A)
  · obtain ⟨rfl,k⟩ := h
    obtain rfl := eq_of_heq k
    rw [normal_unit,maps_id]
    exact (P A).identity
  unfold normal
  rw [dite_eq_right h]
  exact (P A).action_represents (P B) (onFunctor F)

def preferred (P : presentations n) : Assigned P where
  map := normal P
  unit := normal_unit P

theorem preferred_labels (P : presentations n) : ByLabels (preferred P) :=
  fun {A B} F => ((P A).represents_iff (P B) _ _).mp (normal_represents P F)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
