module
public import Geometry.PositiveNerveEmbedding
public import Geometry.CylinderAsFunctor
public import WeakUnits.MarkedStrictFunctors

@[expose] public section

/-! # Full faithfulness of the marked nerve on the source of realization -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
open CategoryTheory Cells.Native
noncomputable section
def nerveEmbedding (n : ℕ) : (nerve n).FullyFaithful where
  preimage {X Y} u := Decoding.lift (X := X.val) (Y := Y.val) u
  map_preimage {X Y} u := Decoding.marked_lift (X := X.val) (Y := Y.val) u
  preimage_map {X Y} p := Decoding.lift_marked (X := X.val) (Y := Y.val) p

end
end WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
