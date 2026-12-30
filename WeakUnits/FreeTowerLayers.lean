module
public import WeakUnits.ActualAttachmentSource
public import WeakUnits.UnmarkedLayers
public import WeakUnits.CoordinateSubstitution

@[expose] public section

/-! # One family of shapes for every free tower and each generating map -/
namespace WeakUnits.Rewriting.FreeTower
open Theta Site Collapse Cellular
open Unmarked
noncomputable section
variable {X Y : FreeTower} {m : Names X Y}
    {f : NatMap X.T Y.T} {p : NatMap X.L Y.L} {q : NatMap X.H Y.H}
def one (X : FreeTower) : Layers X.pathsIso.source shapes₁ :=
  (layers₁ X.model).transport X.pathsIso.target

def two (X : FreeTower) : Layers X.planeIso.source shapes₂ :=
  (layers₂ X.model).transport X.planeIso.target

def three (X : FreeTower) : Layers X.spaceIso.source shapes₃ :=
  (layers₃ X.model).transport X.spaceIso.target

theorem Stages.layers (h : Stages m f p q) :
    Cellular.Maps X.one Y.one p ∧ Cellular.Maps X.two Y.two q ∧
      Cellular.Maps X.three Y.three f := by
  obtain ⟨s,w⟩ := h.realization
  exact ⟨(respects₁ s.toMap₂.toMap₁).transport w.paths,
    (respects₂ s.toMap₂).transport w.plane,(respects₃ s).transport w.space⟩

theorem Keeps.layers (h : Keeps m f) :
    (∃ p q, Stages m f p q ∧ Cellular.Maps X.one Y.one p ∧ Cellular.Maps X.two Y.two q) ∧
      Cellular.Maps X.three Y.three f := by
  obtain ⟨p,q,t⟩ := h.stages
  obtain ⟨a,b,c⟩ := t.layers
  exact ⟨⟨p,q,t,a,b⟩,c⟩

end
end WeakUnits.Rewriting.FreeTower
