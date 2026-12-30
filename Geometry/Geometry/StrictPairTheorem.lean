module
public import Geometry.StrictPairCharts
public import WeakUnits.StrictCompositeStrata

@[expose] public section

/-! # Ordinary attaching pairs over strict presentations of every positive nongenerator -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal Sites.PresentationColimits.Weighted
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

def HasPair : Prop :=
  (∃ (a : (Globes.cells 3 1).obj P.L) (h : P.partitions.composite₁ (P.edge a)),
    P.path a = r ∧ Result P.partitions.model.graph.unaryWeights
      ((P.partitions.fresh₁ (P.edge a)).mp h) P.partitions.model.dimensions₁ (wordIndex P a)) ∨
  (∃ (a : (Globes.cells 3 2).obj P.H) (h : P.partitions.composite₂ (P.box a)),
    P.planeArrow a = r ∧ Result P.partitions.model.binaryWeights
      ((P.partitions.fresh₂ (P.box a)).mp h) P.partitions.model.dimensions₂ (planeIndex P a)) ∨
  (∃ (a : (Globes.cells 3 3).obj P.T) (h : P.partitions.composite₃ (P.cube a)),
    P.volume a = r ∧ Result P.partitions.model.ternaryWeights
      ((P.partitions.fresh₃ (P.cube a)).mp h) P.partitions.model.dimensions₃ (volumeIndex P a))

theorem ordinary_pair (pos : ¬ (description 3).HasDimension r 0)
    (ng : ¬ P.Generator r) : HasPair P r := by
  obtain ⟨u,v,w⟩ := computations P.partitions.model
  rcases P.stratify_composite r pos ng with ⟨a,h,z⟩ | ⟨a,h,z⟩ | ⟨a,h,z⟩
  · exact .inl ⟨a,h,z,u.pair _ _⟩
  · exact .inr (.inl ⟨a,h,z,v.pair _ _⟩)
  exact .inr (.inr ⟨a,h,z,w.pair _ _⟩)

end
end WeakUnits.Geometry.Subdivision.StrictComputad
