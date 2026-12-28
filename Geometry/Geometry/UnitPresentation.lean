module
public import Geometry.UnitFibreDetection
public import Geometry.GeometricPairTest

@[expose] public section

/-! # Identifying the two full presentations by the fibres of the coskeleton unit -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Sites.Presented (allTheta)
open Sites.Skeleton (freeTest)
open Cells.Native
noncomputable section

def unitCondition (n : ℕ) (A : Base (allTheta (n+1))) : Prop :=
  ∀ z, Sites.Skeleton.AtShape.ZeroFibres z A.val.obj

theorem unit_eq (n : ℕ) : thetaCondition (n+1) = unitCondition n :=
  funext fun A => propext (Sites.Skeleton.AtShape.criterion
    ((Sites.SegalSpace.local_iff _ _).mpr ((Sites.complete_iff _).mp A.val.property).fibrant))

theorem unit_presentations :
    FullPresentation intrinsicTheta (unitCondition 3) ∧
    FullPresentation ByCylinders.theta (unitCondition 3) := by
  rw [← unit_eq,pair_eq]
  exact free_presentations

theorem unit_representative {X : Sites.Full (Theta.theta 4)} (k : Sites.Complete X) :
    HasRepresentative X ↔ ∀ z, Sites.Skeleton.AtShape.ZeroFibres z X :=
  (represented_iff k).trans (Sites.Skeleton.AtShape.criterion
    ((Sites.SegalSpace.local_iff _ _).mpr ((Sites.complete_iff _).mp k).fibrant))

theorem single_shape {X : Sites.Full (Theta.theta 4)} (k : Sites.Complete X) :
    HasRepresentative X ↔ ∀ v, Small.ZeroType
      (Sites.Skeleton.AtShape.stratum (Theta.Collapse.topGlobe 4).obj X v : SSet) :=
  (represented_iff k).trans (Sites.Skeleton.GlobeBoundary.detection X)

end
end WeakUnits.Geometry.Localization
