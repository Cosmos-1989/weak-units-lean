module
public import WeakUnits.AlgebraicTower

@[expose] public section

/-! # A fixed small family of local tests for the functorial generating tower -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure
open Theta.SmallObject
open Theta.Positive.Realization.Completion
namespace Replacement

abbrev Index := Key (source₁ star).pathStep.domain ⊕ Key terminalEdges.plane.planeStep.domain ⊕
  Key terminalBoxes.space.spaceStep.domain

def tests : Index → Test (theta 4)
  | .inl i => shapes₁.test i
  | .inr (.inl i) => shapes₂.test i
  | .inr (.inr i) => shapes₃.test i

theorem local_test (i : Index) : Theta.Positive.Realization.Local (tests i).inc := by
  rcases i with i|i|i
  · exact Shapes.local (D := shapes₁) tested₁ i
  · exact Shapes.local (D := shapes₂) tested₂ i
  exact Shapes.local (D := shapes₃) tested₃ i

theorem included₁ : Cellular.Choice.Includes tests shapes₁ := fun i => ⟨.inl i,rfl⟩
theorem included₂ : Cellular.Choice.Includes tests shapes₂ := fun i => ⟨.inr (.inl i),rfl⟩
theorem included₃ : Cellular.Choice.Includes tests shapes₃ := fun i => ⟨.inr (.inr i),rfl⟩

abbrev obj (X : Pre (theta 4)) := Specified.obj tests X
abbrev map (g : Transform X Y) := Specified.map tests g
abbrev unit (X : Pre (theta 4)) := Specified.unit tests X

def choices (X : Pre (theta 4)) : Choices (obj X) :=
  ⟨Cellular.Choice.fillers tests included₁ X,Cellular.Choice.fillers tests included₂ X,
    Cellular.Choice.fillers tests included₃ X⟩

theorem preserves (g : Transform X Y) : (choices X).Preserved (choices Y) (map g) :=
  ⟨Cellular.Choice.preserved included₁ g,Cellular.Choice.preserved included₂ g,
    Cellular.Choice.preserved included₃ g⟩
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
