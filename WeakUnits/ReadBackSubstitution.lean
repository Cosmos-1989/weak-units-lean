module
public import WeakUnits.UniqueGeneratorNames

@[expose] public section

/-! # Faithful action of substitutions with the exact generator-preserving image -/
namespace WeakUnits.Rewriting.FreeTower
open Theta Site Collapse GlobularTest NerveStep
open Computad
noncomputable section
variable {X Y Z : FreeTower}
abbrev Substitution (X Y : FreeTower) := Map₃ X.model Y.model

namespace Substitution
variable (s : Substitution X Y)
def names : Names X Y := ⟨s.obj,s.edge,s.box,s.cube⟩

def paths : NatMap X.L Y.L := X.pathsIso.target.to.seq (s.one.seq Y.pathsIso.target.inv)
def plane : NatMap X.H Y.H := X.planeIso.target.to.seq (s.two.seq Y.planeIso.target.inv)
def read : NatMap X.T Y.T := X.spaceIso.target.to.seq (s.three.seq Y.spaceIso.target.inv)

theorem stages : Stages (names s) (read s) (paths s) (plane s) :=
  ⟨s.first.out X.pathsIso Y.pathsIso, s.second.out X.planeIso Y.planeIso,
    s.third.out X.spaceIso Y.spaceIso⟩

theorem keeps : Keeps (names s) (read s) := (stages s).keeps

theorem faithful {s t : Substitution X Y} (e : read s = read t) : s = t := by
  have k : Keeps (names s) (read t) := e ▸ keeps s
  have a := k.unique_names (keeps t)
  exact Map₃.ext (Map₂.ext (Map₁.ext (congrArg Names.vertex a)
    (congrArg Names.edge a)) (congrArg Names.face a)) (congrArg Names.block a)

theorem of_keeps {m : Names X Y} {f : NatMap X.T Y.T} (h : Keeps m f) :
    ∃ s : Substitution X Y, read s = f := by
  obtain ⟨p,q,w⟩ := h.stages
  obtain ⟨s,d⟩ := w.realization
  exact ⟨s,NatMap.ext fun z =>
    (congrArg Y.spaceIso.target.inv.app
      (congrArg (fun t : NatMap X.T Y.model.three => t.app z) d.space)).trans
      (Y.spaceIso.target.left _)⟩

end Substitution
end
end WeakUnits.Rewriting.FreeTower
