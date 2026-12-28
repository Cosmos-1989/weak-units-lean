module
public import Geometry.SphericalTargets
public import Geometry.CylinderLocalization

@[expose] public section

/-! # Recognition and localization by the spherical and internal hom criteria -/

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

def testTheta (Q : SSet.{0} → Prop) (n : ℕ) (t : Base (allTheta n)) : Prop :=
  Sites.atTop Q t.val.obj

def testGrid (Q : SSet.{0} → Prop) (n : ℕ) (t : Base (allComplete n)) : Prop :=
  Sites.inHoms Q (Sites.read (Multi.Global.indexed t.val.obj))

variable {Q : SSet.{0} → Prop}

theorem theta_test_eq (n : ℕ) (e : ∀ {K}, SSet.KanComplex K → (Small.ZeroType K ↔ Q K)) :
    thetaCondition n = testTheta Q n :=
  funext fun t => propext (Sites.top_characterization t.val.property.1 e)

theorem grid_test_eq (n : ℕ) (e : ∀ {K}, SSet.KanComplex K → (Small.ZeroType K ↔ Q K)) :
    gridCondition n = testGrid Q n :=
  funext fun t => propext (Sites.direct_characterization t.val.property e)

def Presentations (Q : SSet.{0} → Prop) :=
  FullPresentation ByCylinders.theta (testTheta Q 4) ∧
  FullPresentation ByCylinders.gridAmbient (testGrid Q 4) ∧
  ∀ n, FullPresentation (tamsamaniGrid n) (testGrid Q n)

theorem presentations_of_test (e : ∀ {K}, SSet.KanComplex K → (Small.ZeroType K ↔ Q K)) :
    Presentations Q := by
  refine ⟨?_,?_,fun n => ?_⟩
  · rw [← theta_test_eq 4 e]
    exact ByCylinders.theorem_1_2.1
  · rw [← grid_test_eq 4 e]
    exact ByCylinders.over_grid
  · rw [← grid_test_eq n e]
    exact proposition_15_1_target n

theorem spherical_presentations : Presentations Small.Spherical :=
  presentations_of_test Small.zero_spheres

theorem mapping_presentations : Presentations Small.OnMaps :=
  presentations_of_test Small.maps_test

theorem weak_presentations : Presentations (fun K => Small.weak (Small.projection K)) :=
  presentations_of_test Small.zero_projection

end
end WeakUnits.Geometry.Localization
