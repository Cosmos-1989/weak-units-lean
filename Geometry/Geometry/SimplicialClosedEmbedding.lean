module
public import Geometry.ClosedEmbeddings
public import Geometry.Subdivisions
public import Geometry.ConstantNerves
public import Geometry.BoundaryGroupMaps
public import Geometry.GeometricPasting
public import WeakUnits.InclusionImage
public import WeakUnits.InheritedGridMaps

@[expose] public section

/-! # Realization of every degreewise monomorphism as a closed subspace -/

namespace WeakUnits.Geometry.GridBoundary
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Direct.Grid Theta.Direct.Grid.Fibres
open RecognitionTest.LabelMap (weakHomotopy weak_of_equivalence)
variable {n m k : ℕ} {X Y : Pre (theta n)} {U V : Pre (product n)}

variable {K L : Pasting.Simp}

theorem closedEmbedding {f : Pasting.Map K L}
    (h : ∀ k, Function.Injective (f.app (m := k))) :
    Topology.IsClosedEmbedding (realize f) := by
  have e : realize f = realize (f.rangeEquiv h).to ≫ realize f.range.incl :=
    (congrArg realize (Pasting.Map.range_factor h).symm).trans (realize_comp _ _)
  rw [e]
  exact (SupportChart.embedding f.range).comp (homeo (f.rangeEquiv h)).isClosedEmbedding

theorem globe_closed {A : Pre (theta m)} (u : Globes X m A) (t : (product m).Obj) :
    Topology.IsClosedEmbedding (realize (u.incl t)) :=
  closedEmbedding (fun _ => u.mono t)

theorem box_closed {B : Pre (product m)} (v : Boxes U m B) (t : (product m).Obj) :
    Topology.IsClosedEmbedding (realize (v.incl t)) :=
  closedEmbedding (fun _ => v.mono t)

/-- Comparison at the literal map, for every basepoint simultaneously. -/
theorem all_groups {f : Pasting.Map K L} (w : Pasting.HEquiv f) :
    RealizedEquivalence f ∧ weakHomotopy (realize f).hom :=
  ⟨of_hequiv w,weak_of_equivalence _ (of_hequiv w)⟩

end
end WeakUnits.Geometry.GridBoundary
