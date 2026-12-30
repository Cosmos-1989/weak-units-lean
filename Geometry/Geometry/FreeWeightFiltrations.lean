module
public import Geometry.WeightedFiltration
public import WeakUnits.FreeDimensions
public import WeakUnits.ComputadGeometry

@[expose] public section

/-! # The three weight filtrations with no subdivision or rank hypotheses -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment Theta.Collapse WeakUnits.Geometry.Subdivision
open Rewriting Rewriting.Computad

theorem computations {P : Rules} {Z : Three P} (C : Computad Z) :
    Filtration C.graph.unaryWeights C.dimensions₁ ∧
    Filtration C.binaryWeights C.dimensions₂ ∧
    Filtration C.ternaryWeights C.dimensions₃ :=
  ⟨filtration _ _ C.pathGeometry.suitable,filtration _ _ C.planeGeometry.suitable,
    filtration _ _ C.spaceGeometry.suitable⟩

variable (X : FreeTower)

def pathCoordinates (x : X.Arrow₁) :
    IsoCat (Labelled X.nerve₁ x) (Labelled X.model.graph.nerve₁ (X.read₁ x)) :=
  Labelled.changeIso X.present₁.iso rfl (Incidence.WordFibre.rigid (X.read₁ x))

def planeCoordinates (x : X.Arrow₂) :
    IsoCat (Labelled X.nerve₂ x) (Labelled X.model.nerve₂ (X.read₂ x)) :=
  Labelled.changeIso X.present₂.iso rfl (PlanarFibre.rigid (X.read₂ x))

def volumeCoordinates (x : X.Arrow₃) :
    IsoCat (Labelled X.nerve₃ x) (Labelled X.model.nerve₃ (X.read₃ x)) :=
  Labelled.changeIso X.present₃.iso rfl (SpatialFibre.rigid (X.read₃ x))

theorem composites :
    (∀ (x : X.Arrow₁) (h : X.composite₁ x), Result X.model.graph.unaryWeights
      ((X.fresh₁ x).mp h) X.model.dimensions₁ (pathCoordinates X x)) ∧
    (∀ (x : X.Arrow₂) (h : X.composite₂ x), Result X.model.binaryWeights
      ((X.fresh₂ x).mp h) X.model.dimensions₂ (planeCoordinates X x)) ∧
    (∀ (x : X.Arrow₃) (h : X.composite₃ x), Result X.model.ternaryWeights
      ((X.fresh₃ x).mp h) X.model.dimensions₃ (volumeCoordinates X x)) := by
  obtain ⟨u,v,w⟩ := computations X.model
  exact ⟨fun _ _ => u.pair _ _,fun _ _ => v.pair _ _,fun _ _ => w.pair _ _⟩

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted
