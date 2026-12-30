module
public import Geometry.WreathFullTarget
public import Geometry.UniversalLocalizations
public import Geometry.ExactImageArrows

@[expose] public section

/-! # All marked realizations give the same full target and detect exactly DK -/
namespace WeakUnits.Geometry.Localization.Wreath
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
variable (R : UniversalRealization)

/-- The completion used by the independent problem, with its actual
map from the marked nerve and the mapping-space property. -/
def standard : UniversalRealization where
  obj A := FourNerve.real A.val
  map f := FourNerve.action f.property
  one := Theta.Direct.forward.one
  mul := Theta.Direct.forward.mul
  complete A := Theta.Positive.Realization.complete (FourNerve.marks A.val)
  name A := Theta.Positive.Realization.insert (FourNerve.marks A.val)
  natural f := Theta.Positive.Realization.natural (FourNerve.marked f.property)
  marked A := Theta.Positive.Realization.marked (FourNerve.marks A.val)
  universal A := Theta.Positive.Realization.presents (FourNerve.marks A.val)

theorem standard_eq : standard.functor = Theta.Direct.forward := rfl

theorem detects_presentation (n : ℕ) : Tamsamani.DetectsWeak (present n) := by
  intro A B f
  refine ⟨fun h => ?_,(present n).weak f⟩
  exact (extract n).weak _ h

theorem exact_source : ExactMarks Algebraic.source :=
  exact_marks (Saturated.of_detects
    (Saturated.of_detects (saturated_theta 4) _ (detects_presentation 4))
    _ Theta.Direct.detects.1)

theorem marked_image : ImageTest (ambientOf R.functor) (thetaCondition 4) :=
  (theta_test 4).precompose (F := present 4)
    (presentation 4).equivalence.toInverses.categorical |>.precompose
      (F := R.functor) (Cylinders.compare R).categorical.1

theorem marked_full : FullPresentation (ambientOf R.functor) (thetaCondition 4) :=
  (marked_image R).presentation

theorem realizes_dk {A B : Base Algebraic.source} (f : A ⟶ B) {Y : SSet.{1}}
    {j : original (allTheta 4) ⟶ Y} (k : IsLocalization (marked (allTheta 4)) j) :
    weak Algebraic.source f ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer (ambientOf R.functor)).functor.map f))) :=
  LocalizesInto.realized_edge (F := ambientOf R.functor) (P := thetaCondition 4)
    (marked_full R).localizes exact_source k f

end
end WeakUnits.Geometry.Localization.Wreath
