module
public import WeakUnits.ReadComputadSubstitution
public import WeakUnits.FreeTowerActiveLifting

@[expose] public section

/-! # A common substitution compatible with all three comparison maps -/
namespace WeakUnits.Rewriting.FreeTower
open Theta Site Collapse GlobularTest NerveStep
open Computad
noncomputable section
variable {X Y Z : FreeTower}
variable {m : Names X Y} {f : NatMap X.T Y.T}
    {p : NatMap X.L Y.L} {q : NatMap X.H Y.H}
/-- A single substitution in partition coordinates simultaneously
realizes all the original maps and all the given names. -/
structure Represents (m : Names X Y) (f : NatMap X.T Y.T)
    (p : NatMap X.L Y.L) (q : NatMap X.H Y.H) (s : Map₃ X.model Y.model) : Prop where
  vertex : s.obj = m.vertex
  edge : s.edge = m.edge
  face : s.box = m.face
  block : s.cube = m.block
  paths : X.pathsIso.target.to.seq s.one = p.seq Y.pathsIso.target.to
  plane : X.planeIso.target.to.seq s.two = q.seq Y.planeIso.target.to
  space : X.spaceIso.target.to.seq s.three = f.seq Y.spaceIso.target.to

theorem Stages.realization (h : Stages m f p q) :
    ∃ s : Map₃ X.model Y.model, Represents m f p q s := by
  have a := h.first.in_coordinates X.pathsIso Y.pathsIso
  have b := h.second.in_coordinates X.planeIso Y.planeIso
  have c := h.third.in_coordinates X.spaceIso Y.spaceIso
  obtain ⟨s,j,l,v,w,r,t,u⟩ := read_substitution (C := X.model) (D := Y.model)
    (o := m.vertex) (e := m.edge) (j := m.face) (k := m.block)
    (p := X.pathsIso.target.inv.seq (p.seq Y.pathsIso.target.to))
    (q := X.planeIso.target.inv.seq (q.seq Y.planeIso.target.to))
    (r := X.spaceIso.target.inv.seq (f.seq Y.spaceIso.target.to)) a b c
  refine ⟨s,j,l,v,w,?_,?_,?_⟩
  · rw [r]
    exact NatMap.ext fun z =>
      congrArg (p.seq Y.pathsIso.target.to).app (X.pathsIso.target.left z)
  · rw [t]
    exact NatMap.ext fun z =>
      congrArg (q.seq Y.planeIso.target.to).app (X.planeIso.target.left z)
  rw [u]
  exact NatMap.ext fun z =>
    congrArg (f.seq Y.spaceIso.target.to).app (X.spaceIso.target.left z)

theorem Represents.unique {s t : Map₃ X.model Y.model}
    (a : Represents m f p q s) (b : Represents m f p q t) : s = t :=
  Map₃.ext (Map₂.ext (Map₁.ext (a.vertex.trans b.vertex.symm)
    (a.edge.trans b.edge.symm)) (a.face.trans b.face.symm)) (a.block.trans b.block.symm)

end
end WeakUnits.Rewriting.FreeTower
