module
public import WeakUnits.GeneratorNames

@[expose] public section

/-! # Unique active lifts for arbitrary generator-preserving maps of free nerves -/
namespace WeakUnits.Rewriting.FreeTower
open Theta Site Collapse GlobularTest NerveStep
open Computad
noncomputable section
variable {X Y Z : FreeTower}
variable {m : Names X Y} {f : NatMap X.T Y.T}
    {p : NatMap X.L Y.L} {q : NatMap X.H Y.H}
theorem Stages.active (h : Stages m f p q) : Pulls p ∧ Pulls q ∧ Pulls f := by
  have a : Propagates X.model.first Y.model.first :=
    Propagates.raise (Propagates.raise (Propagates.raise (of_geometry X.model.pathGeometry Y.model.pathGeometry)))
  have b : Propagates X.model.second Y.model.second :=
    Propagates.raise (Propagates.raise (of_geometry X.model.planeGeometry Y.model.planeGeometry))
  have c : Propagates X.model.third Y.model.third :=
    Propagates.raise (of_geometry X.model.spaceGeometry Y.model.spaceGeometry)
  have u : Pulls p := by
    intro x z
    exact h.first.lift X.pathsIso Y.pathsIso a (pulls_discrete _) z
  have v : Pulls q := by
    intro x z
    exact h.second.lift X.planeIso Y.planeIso b u z
  exact ⟨u,v,h.third.lift X.spaceIso Y.spaceIso c v⟩

/-- Any active factorization of the image has a unique lift, also when
several generating names have the same image. -/
theorem Keeps.active (h : Keeps m f) : Pulls f := by
  obtain ⟨p,q,d⟩ := h.stages
  intro x z
  exact d.active.2.2 z

theorem Keeps.seq {n : Names Y Z} {g : NatMap Y.T Z.T} (h : Keeps m f) (k : Keeps n g) :
    Keeps ⟨n.vertex ∘ m.vertex,n.edge ∘ m.edge,n.face ∘ m.face,n.block ∘ m.block⟩ (f.seq g) where
  vertex := (congrArg (fun r => NatMap.seq r g) h.vertex).trans
    (congrArg (discreteMap _ m.vertex).seq k.vertex)
  edge i := (congrArg g.app (h.edge i)).trans (k.edge _)
  face i := (congrArg g.app (h.face i)).trans (k.face _)
  block i := (congrArg g.app (h.block i)).trans (k.block _)

end
end WeakUnits.Rewriting.FreeTower
