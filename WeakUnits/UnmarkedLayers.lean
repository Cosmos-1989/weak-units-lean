module
public import WeakUnits.FullShapeErasure

@[expose] public section

/-! # Fixed families of attachment shapes on arbitrary computads -/
namespace WeakUnits.Rewriting.Unmarked
open Theta Site Collapse NerveStep GlobularTest Computad Computad.HorizontalScreen
open Cellular Erasure
noncomputable section
variable {P P' : Rules} {Z : Three P} {Z' : Three P'}
    {C : Computad Z} {D : Computad Z'}
abbrev weights₁ := allShapes.pathGeometry.weights
abbrev shapes₁ := (((shapes weights₁).pull (Reduction.top 1).r).pull (Reduction.top 2).r).pull (Reduction.top 3).r
def codes₁ (C : Computad Z) : Over C.pathStep.domain weights₁ :=
  C.pathGeometry.over allShapes.pathGeometry (points C).subst
    (pulls_discrete _)

def layers₁ (C : Computad Z) : Layers C.first.domain shapes₁ :=
  ((((codes₁ C).layers).pull (Reduction.top 1).r).pull (Reduction.top 2).r).pull (Reduction.top 3).r

theorem respects₁ (m : Map₁ C D) :
    Maps (layers₁ C) (layers₁ D) m.one := by
  have h : m.path.seq (codes₁ D).map = (codes₁ C).map :=
    congrArg (fun p : Map₁ C allShapes => p.path)
      (point_unique (m.seq (points D)) (points C))
  exact (Maps.pull (Reduction.top 3).r (Maps.pull (Reduction.top 2).r (Maps.pull (Reduction.top 1).r ((codes₁ C).maps _ _ h))))

theorem tested₁ : ∀ i, SegalTest (shapes₁.rim i) (full _) :=
  Shapes.raise (Shapes.raise (Shapes.raise (allShapes.pathGeometry.suitable.tested weights₁)))

abbrev weights₂ := allShapes.planeGeometry.weights
abbrev shapes₂ := ((shapes weights₂).pull (Reduction.top 2).r).pull (Reduction.top 3).r
def codes₂ (C : Computad Z) : Over C.planeStep.domain weights₂ :=
  C.planeGeometry.over allShapes.planeGeometry (diagrams C).boxes
    (Pulls.up (diagrams C).toMap₁.pulls)

def layers₂ (C : Computad Z) : Layers C.second.domain shapes₂ :=
  (((codes₂ C).layers).pull (Reduction.top 2).r).pull (Reduction.top 3).r

theorem respects₂ (m : Map₂ C D) :
    Maps (layers₂ C) (layers₂ D) m.two := by
  have h : m.panel.seq (codes₂ D).map = (codes₂ C).map :=
    congrArg (fun p : Map₂ C allShapes => p.panel)
      (diagram_unique (m.seq (diagrams D)) (diagrams C))
  exact (Maps.pull (Reduction.top 3).r (Maps.pull (Reduction.top 2).r ((codes₂ C).maps _ _ h)))

theorem tested₂ : ∀ i, SegalTest (shapes₂.rim i) (full _) :=
  Shapes.raise (Shapes.raise (allShapes.planeGeometry.suitable.tested weights₂))

abbrev weights₃ := allShapes.spaceGeometry.weights
abbrev shapes₃ := (shapes weights₃).pull (Reduction.top 3).r
def codes₃ (C : Computad Z) : Over C.spaceStep.domain weights₃ :=
  C.spaceGeometry.over allShapes.spaceGeometry (eraseAll C).cubes
    (Pulls.up (eraseAll C).toMap₂.pulls)

def layers₃ (C : Computad Z) : Layers C.third.domain shapes₃ :=
  ((codes₃ C).layers).pull (Reduction.top 3).r

theorem respects₃ (m : Map₃ C D) :
    Maps (layers₃ C) (layers₃ D) m.three := by
  have h : m.volume.seq (codes₃ D).map = (codes₃ C).map :=
    congrArg (fun p : Map₃ C allShapes => p.volume)
      (erase_unique (m.seq (eraseAll D)) (eraseAll C))
  exact (Maps.pull (Reduction.top 3).r ((codes₃ C).maps _ _ h))

theorem tested₃ : ∀ i, SegalTest (shapes₃.rim i) (full _) :=
  Shapes.raise (allShapes.spaceGeometry.suitable.tested weights₃)

end
end WeakUnits.Rewriting.Unmarked
