module
public import Geometry.StrictPairTheorem
public import Geometry.PuncturedPairTheorem

@[expose] public section

/-! # The homotopy pushout indexed by the punctured strict subdivisions in all three degrees -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal Sites.PresentationColimits.Weighted
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

abbrev nontrivial := StrictChart.proper (description 3) (A := P.T) r

theorem path_proper (a : (Globes.cells 3 1).obj P.L) (p : All P (P.path a)) :
    nontrivial P (P.path a) p ↔ ((wordIndex P a).functor.obj p).data.Proper := by
  change (¬ (Support.thetaSystem 3).globe p.shape) ↔ _
  rw [word_source P a p]
  exact not_congr ((Reduction.included_globe 2 _).trans (Reduction.included_globe 1 _))

def HasSquare : Prop :=
  (∃ (a : (Globes.cells 3 1).obj P.L) (h : P.partitions.composite₁ (P.edge a)),
    P.path a = r ∧ PairSquare P.partitions.model.graph.unaryWeights
      ((P.partitions.fresh₁ (P.edge a)).mp h) P.partitions.model.dimensions₁ (wordIndex P a)
      (nontrivial P (P.path a)) P.partitions.model.pathGeometry.suitable) ∨
  (∃ (a : (Globes.cells 3 2).obj P.H) (h : P.partitions.composite₂ (P.box a)),
    P.planeArrow a = r ∧ PairSquare P.partitions.model.binaryWeights
      ((P.partitions.fresh₂ (P.box a)).mp h) P.partitions.model.dimensions₂ (planeIndex P a)
      (nontrivial P (P.planeArrow a)) P.partitions.model.planeGeometry.suitable) ∨
  (∃ (a : (Globes.cells 3 3).obj P.T) (h : P.partitions.composite₃ (P.cube a)),
    P.volume a = r ∧ PairSquare P.partitions.model.ternaryWeights
      ((P.partitions.fresh₃ (P.cube a)).mp h) P.partitions.model.dimensions₃ (volumeIndex P a)
      (nontrivial P (P.volume a)) P.partitions.model.spaceGeometry.suitable)

theorem punctured_pair (pos : ¬ (description 3).HasDimension r 0)
    (ng : ¬ P.Generator r) : HasSquare P r := by
  rcases P.stratify_composite r pos ng with ⟨a,h,z⟩ | ⟨a,h,z⟩ | ⟨a,h,z⟩
  · exact .inl ⟨a,h,z,pair_square P.partitions.model.graph.unaryWeights
      ((P.partitions.fresh₁ (P.edge a)).mp h) P.partitions.model.dimensions₁ (wordIndex P a)
      (nontrivial P _) (path_proper P a) P.partitions.model.pathGeometry.suitable⟩
  · exact .inr (.inl ⟨a,h,z,pair_square P.partitions.model.binaryWeights
      ((P.partitions.fresh₂ (P.box a)).mp h) P.partitions.model.dimensions₂ (planeIndex P a)
      (nontrivial P _) (PlaneCuts.proper P a) P.partitions.model.planeGeometry.suitable⟩)
  exact .inr (.inr ⟨a,h,z,pair_square P.partitions.model.ternaryWeights
      ((P.partitions.fresh₃ (P.cube a)).mp h) P.partitions.model.dimensions₃ (volumeIndex P a)
      (nontrivial P _) (VolumeCuts.proper P a) P.partitions.model.spaceGeometry.suitable⟩)

end
end WeakUnits.Geometry.Subdivision.StrictComputad
