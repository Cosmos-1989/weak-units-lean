module
public import Geometry.ImageByComparison

@[expose] public section

/-! # Theorem 1.2 and Proposition 15.1 with the target given by its top fibres -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

open Sites.Presented (thetaInclusion thetaImage theta_membership allTheta)
open scoped WeakUnits.Geometry.Multi.Global
open Multi.Global (gridInclusion gridImage grid_membership allComplete)
open Theta.Positive.Rect.Direct (TopDiscrete)

def thetaCondition (n : ℕ) (t : Base (allTheta n)) : Prop :=
  Sites.Truncated t.val.obj

def gridCondition (n : ℕ) (t : Base (allComplete n)) : Prop :=
  TopDiscrete n (Sites.read (Multi.Global.indexed t.val.obj))

theorem theta_test (n : ℕ) : ImageTest (thetaInclusion n) (thetaCondition n) :=
  ⟨(thetaImage n).toInverses.categorical,theta_membership n⟩

theorem grid_test (n : ℕ) : ImageTest (gridInclusion n) (gridCondition n) :=
  ⟨(gridImage n).toInverses.categorical,grid_membership n⟩

/-- Compose actual realization with the inclusion in the unrestricted
relative category of complete Segal presheaves. -/
abbrev strictTheta := (Sites.realize 4).follow (thetaInclusion 4)

abbrev strictGrid := (Multi.realize 4).follow (gridInclusion 4)

abbrev tamsamaniGrid (n : ℕ) := (Multi.Global.forward n).follow (gridInclusion n)

theorem strict_theta_test : ImageTest strictTheta (thetaCondition 4) :=
  (theta_test 4).precompose Sites.theorem_1_2.categorical.1

theorem strict_grid_test : ImageTest strictGrid (gridCondition 4) :=
  (grid_test 4).precompose Multi.globular.categorical.1

theorem tamsamani_test (n : ℕ) : ImageTest (tamsamaniGrid n) (gridCondition n) :=
  (grid_test n).precompose (Multi.Global.proposition_15_1 n).categorical.1

theorem theorem_1_2_target : FullPresentation strictTheta (thetaCondition 4) :=
  strict_theta_test.presentation

theorem strict_grid_target : FullPresentation strictGrid (gridCondition 4) :=
  strict_grid_test.presentation

theorem proposition_15_1_target (n : ℕ) :
    FullPresentation (tamsamaniGrid n) (gridCondition n) :=
  (tamsamani_test n).presentation

end
end WeakUnits.Geometry.Localization
