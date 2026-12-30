module
public import Geometry.WreathChoiceComparison
public import Geometry.LabelledTupleCorollary

@[expose] public section

/-! # The full Theta image of the completed Tamsamani sets in every dimension -/
namespace WeakUnits.Geometry.Localization.Wreath.Tuples
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Theta.Direct (spaces space_laws space_ids backward)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels theta_description intrinsic chooseIntrinsic)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells
open Theta.Direct (UniversalRealization)
open Cells.Native
open Joyal.Marked (IsLocalization)
open Ordinary.Relative (Saturated)
open Theta.Direct.Grid
open Tamsamani.Recursive.Essential (tupleSets)
open SimplicialHo (Categorical)
variable {n : ℕ}

abbrev completedSets (n : ℕ) : RelFun (tupleSets.{0} n) (allTheta n) :=
  ((fromSets n).follow (present n)).follow (thetaInclusion n)

theorem sets_image (n : ℕ) : ImageTest (completedSets n) (thetaCondition n) :=
  ((theta_test n).precompose (F := present n)
    (presentation n).equivalence.toInverses.categorical).precompose
      (F := fromSets n) (through_theta n).compare.categorical.2

theorem sets_full (n : ℕ) : FullPresentation (completedSets n) (thetaCondition n) :=
  (sets_image n).presentation

def setsToTheta (n : ℕ) : quasi (tupleSets.{0} n) ⟶ weakTheta n :=
  (inducedQuasi (fromSets n) ≫ inducedQuasi (present n)) ≫
    into (inducedQuasi (thetaInclusion n))

def thetaToSets (n : ℕ) : weakTheta n ⟶ quasi (tupleSets.{0} n) :=
  incl (inducedQuasi (thetaInclusion n)) ≫ inducedQuasi (truncateTheta n) ≫
    inducedQuasi (extract n) ≫ inducedQuasi (toSets n)

theorem sets_pair (n : ℕ) : Pair (setsToTheta n) (thetaToSets n) :=
  (thetaImage n).compose (Joyal.Image.pair_comp
    (through_theta n).localized.equivalence.swap (presentation n).equivalence)

theorem sets_square (n : ℕ) :
    quasiUnit (tupleSets.{0} n) ≫ setsToTheta n ≫ incl (inducedQuasi (thetaInclusion n)) =
      originalMap (completedSets n) ≫ quasiUnit (allTheta n) := by
  rw [setsToTheta,Category.assoc,Joyal.Image.into_incl,Category.assoc,
    ← Category.assoc,quasiUnit_natural,Category.assoc,← Category.assoc (quasiUnit _),
    quasiUnit_natural,Category.assoc,quasiUnit_natural,
    ← Category.assoc,← Category.assoc]
  rfl

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
