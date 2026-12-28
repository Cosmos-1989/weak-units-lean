module
public import Geometry.SphericalPresentations
public import Geometry.CylinderPresentationTheorems

@[expose] public section

/-! # Characterizing strict representatives by positive-dimensional sphere tests -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Sites.Presented (allTheta)
open Multi.Global (allComplete)
noncomputable section
variable {n : ℕ}

open Cells.Native ByCylinders

/-- Both arrows are actual maps of presheaves. We take their composites
in the components of the enriched presheaf mapping objects. -/
def HasRepresentative (A : Sites.Full (Theta.theta 4)) : Prop :=
  ∃ U : CellModel.Model 4, ∃ f : ByCylinders.value U ⟶ A,
    Sites.pointwise _ f ∧ ∃ g : A ⟶ ByCylinders.value U,
      Sites.pointwise _ g ∧ Sites.Inverse f g

theorem represented_iff {A : Sites.Full (Theta.theta 4)} (h : Sites.Complete A) :
    HasRepresentative A ↔ Sites.Truncated A := by
  refine ⟨?_, ByCylinders.theorem_1_1 A h⟩
  rintro ⟨U,_,_,g,k,_⟩
  let B := (ByCylinders.realize 4).obj U
  have w := (Sites.pointwise_fibrant g h.1 B.property.1.1).mp k
  exact (Sites.truncated_iff A).mpr
    (Theta.Positive.Rect.Multi.Top.reflect ((Sites.complete_iff A).mp h)
      ((Sites.complete_iff B.obj).mp B.property.1) (Sites.readMap g) w
      ((Sites.truncated_iff B.obj).mp B.property.2))

theorem representative_spheres {A : Sites.Full (Theta.theta 4)} (h : Sites.Complete A) :
    HasRepresentative A ↔ Sites.atTop Small.Spherical A :=
  (represented_iff h).trans (Sites.top_characterization h.1 Small.zero_spheres)

theorem representative_functions {A : Sites.Full (Theta.theta 4)} (h : Sites.Complete A) :
    HasRepresentative A ↔ Sites.atTop Small.OnMaps A :=
  (represented_iff h).trans (Sites.top_characterization h.1 Small.maps_test)

theorem representative_components {A : Sites.Full (Theta.theta 4)} (h : Sites.Complete A) :
    HasRepresentative A ↔ Sites.atTop (fun K => Small.weak (Small.projection K)) A :=
  (represented_iff h).trans (Sites.top_characterization h.1 Small.zero_projection)

/-- The same tests recognize the essential image in the unrestricted
localization, including all choices of that localization. -/
theorem joint_sphere_test :
    (∀ A : Sites.Full (Theta.theta 4), Sites.Complete A →
      (HasRepresentative A ↔ Sites.atTop Small.Spherical A)) ∧
    Presentations Small.Spherical :=
  ⟨fun _ h => representative_spheres h,spherical_presentations⟩

end
end WeakUnits.Geometry.Localization
