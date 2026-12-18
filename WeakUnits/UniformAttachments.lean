module
public import WeakUnits.UnlabelledTower

@[expose] public section

/-! # One fixed family of attaching shapes for all three stages and every labelling -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure

abbrev weights₁ := (source₁ star).pathGeometry.weights
abbrev shapes₁ := (((shapes weights₁).pull (Reduction.top 1).r).pull (Reduction.top 2).r).pull (Reduction.top 3).r
def codes₁ (X : Pre (theta 4)) : Over (source₁ X).pathStep.domain weights₁ :=
  (source₁ X).pathGeometry.over (source₁ star).pathGeometry (erase₁ X).subst
    (pulls_discrete _)

def layers₁ (X : Pre (theta 4)) : Layers (source₁ X).first.domain shapes₁ :=
  ((((codes₁ X).layers).pull (Reduction.top 1).r).pull (Reduction.top 2).r).pull (Reduction.top 3).r

theorem respects₁ (m : First X Y) :
    Maps (layers₁ X) (layers₁ Y) m.one := by
  have h : m.path.seq (codes₁ Y).map = (codes₁ X).map :=
    congrArg (fun p : First X star => p.path)
      (one_first (m.seq (erase₁ Y)) (erase₁ X))
  exact (Maps.pull (Reduction.top 3).r (Maps.pull (Reduction.top 2).r (Maps.pull (Reduction.top 1).r ((codes₁ X).maps _ _ h))))

theorem tested₁ : ∀ i, SegalTest (shapes₁.rim i) (full _) :=
  Shapes.raise (Shapes.raise (Shapes.raise ((source₁ star).pathGeometry.suitable.tested weights₁)))

abbrev weights₂ := (terminalEdges.plane).planeGeometry.weights
abbrev shapes₂ := ((shapes weights₂).pull (Reduction.top 2).r).pull (Reduction.top 3).r
def codes₂ (A : Paths X) : Over (A.plane).planeStep.domain weights₂ :=
  (A.plane).planeGeometry.over (terminalEdges.plane).planeGeometry (erase₂ A).boxes
    (Pulls.up (erase₂ A).toMap₁.pulls)

def layers₂ (A : Paths X) : Layers (A.plane).second.domain shapes₂ :=
  (((codes₂ A).layers).pull (Reduction.top 2).r).pull (Reduction.top 3).r

theorem respects₂ (m : Second A A') :
    Maps (layers₂ A) (layers₂ A') m.two := by
  have h : m.panel.seq (codes₂ A').map = (codes₂ A).map :=
    congrArg (fun p : Second A terminalEdges => p.panel)
      (one_second (m.seq (erase₂ A')) (erase₂ A))
  exact (Maps.pull (Reduction.top 3).r (Maps.pull (Reduction.top 2).r ((codes₂ A).maps _ _ h)))

theorem tested₂ : ∀ i, SegalTest (shapes₂.rim i) (full _) :=
  Shapes.raise (Shapes.raise ((terminalEdges.plane).planeGeometry.suitable.tested weights₂))

abbrev weights₃ := (terminalBoxes.space).spaceGeometry.weights
abbrev shapes₃ := (shapes weights₃).pull (Reduction.top 3).r
def codes₃ (B : Plane A) : Over (B.space).spaceStep.domain weights₃ :=
  (B.space).spaceGeometry.over (terminalBoxes.space).spaceGeometry (erase₃ B).cubes
    (Pulls.up (erase₃ B).toMap₂.pulls)

def layers₃ (B : Plane A) : Layers (B.space).third.domain shapes₃ :=
  ((codes₃ B).layers).pull (Reduction.top 3).r

theorem respects₃ (m : Third B B') :
    Maps (layers₃ B) (layers₃ B') m.three := by
  have h : m.volume.seq (codes₃ B').map = (codes₃ B).map :=
    congrArg (fun p : Third B terminalBoxes => p.volume)
      (one_third (m.seq (erase₃ B')) (erase₃ B))
  exact (Maps.pull (Reduction.top 3).r ((codes₃ B).maps _ _ h))

theorem tested₃ : ∀ i, SegalTest (shapes₃.rim i) (full _) :=
  Shapes.raise ((terminalBoxes.space).spaceGeometry.suitable.tested weights₃)
end Tower
end
end WeakUnits.Rewriting.Construction
