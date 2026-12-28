module
public import Geometry.FreeBoundaryLabels
public import Geometry.SphericalRepresentation
public import Geometry.IntrinsicPresentation

@[expose] public section

/-! # Recognizing the full localized image by a single free lower category -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Sites.Presented (allTheta)
open Sites.Skeleton (freeTest)
open Cells.Native
noncomputable section

def pairCondition (n : ℕ) (t : Base (allTheta (n+1))) : Prop :=
  freeTest t.val.obj

theorem pair_eq (n : ℕ) : thetaCondition (n+1) = pairCondition n :=
  funext fun _ => propext Sites.Skeleton.test_iff

theorem free_iff {A : Sites.Full (Theta.theta 4)} (h : Sites.Complete A) :
    HasRepresentative A ↔ freeTest A :=
  (represented_iff h).trans Sites.Skeleton.test_iff

/-- The inverse maps live in the ambient category of complete diagrams. -/
theorem intrinsic_free_iff {A : Sites.Full (Theta.theta 4)} (h : Sites.Complete A) :
    (∃ U : CellModel.Model 4, ∃ f : (intrinsicTheta.obj U).obj ⟶ A,
      Sites.pointwise _ f ∧ ∃ g : A ⟶ (intrinsicTheta.obj U).obj,
        Sites.pointwise _ g ∧ Sites.Inverse f g) ↔ freeTest A := by
  rw [← Sites.Skeleton.test_iff]
  refine ⟨?_, intrinsic_representative A h⟩
  rintro ⟨U,_,_,g,k,_⟩
  let B := (cellRealization 4).obj U
  have w := (Sites.pointwise_fibrant g h.1 B.property.1.1).mp k
  exact (Sites.truncated_iff A).mpr
    (Theta.Positive.Rect.Multi.Top.reflect ((Sites.complete_iff A).mp h)
      ((Sites.complete_iff B.obj).mp B.property.1) (Sites.readMap g) w
      ((Sites.truncated_iff B.obj).mp B.property.2))

theorem free_image :
    ImageTest intrinsicTheta (pairCondition 3) ∧
    ImageTest ByCylinders.theta (pairCondition 3) := by
  rw [← pair_eq]
  exact ⟨intrinsic_theta_test,ByCylinders.theta_image⟩

theorem free_presentations :
    FullPresentation intrinsicTheta (pairCondition 3) ∧
    FullPresentation ByCylinders.theta (pairCondition 3) :=
  ⟨free_image.1.presentation,free_image.2.presentation⟩

end
end WeakUnits.Geometry.Localization
