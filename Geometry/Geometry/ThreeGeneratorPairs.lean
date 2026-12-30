module
public import Geometry.SubstitutionPairs
public import WeakUnits.CoordinateSubstitution

@[expose] public section

/-! # Isomorphic attaching pairs through all three stages -/
namespace WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
open Theta Theta.Site Theta.Attachment Theta.Collapse
open Theta.NerveStep
open Rewriting Rewriting.Computad
noncomputable section
variable {P P' : Rules} {Z : Rewriting.Three P} {Z' : Rewriting.Three P'}
    {C : Rewriting.Computad Z} {D : Rewriting.Computad Z'}
structure ThreePairs (m : Map₃ C D) : Prop where
  paths : Pairs (s := C.pathStep) (t := D.pathStep)
    C.graph.unaryWeights D.graph.unaryWeights m.path
  plane : Pairs (s := C.planeStep) (t := D.planeStep) C.binaryWeights D.binaryWeights m.panel
  volume : Pairs (s := C.spaceStep) (t := D.spaceStep) C.ternaryWeights D.ternaryWeights m.volume

/-- On each skeleton, all new arrows stay new. The actual arrows of
presheaves from the two ordinary colimits are carried isomorphically. -/
theorem three_pairs (m : Map₃ C D) : ThreePairs m :=
  ⟨under_substitution C.pathGeometry D.pathGeometry C.dimensions₁ D.dimensions₁
      m.subst (pulls_discrete _),
    under_substitution C.planeGeometry D.planeGeometry C.dimensions₂ D.dimensions₂
      m.boxes (Pulls.up m.toMap₁.pulls),
    under_substitution C.spaceGeometry D.spaceGeometry C.dimensions₃ D.dimensions₃
      m.cubes (Pulls.up m.toMap₂.pulls)⟩

end
end WeakUnits.Geometry.Sites.PresentationColimits.Weighted.Change
