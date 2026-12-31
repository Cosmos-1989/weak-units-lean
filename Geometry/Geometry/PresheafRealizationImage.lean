module
public import Geometry.RawWalkingModels

@[expose] public section

/-! # The full image in the localization of all presheaves at objectwise weak equivalences -/
namespace WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath Fibrant)
open Sites.Presented (topTheta completeTheta presheaves basic_iff fibrantDiagrams)
open scoped WeakUnits.Geometry.Sites.Presented
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Joyal.Marked (IsLocalization)
open Theta (theta)
variable {n : ℕ}
def property (n : ℕ) (X : Base (Raw (n+1))) : Prop :=
  Eligible (n := n) X.val

theorem include_test (n : ℕ) :
    ImageTest (topTheta (n+1)).includeAll (property n) :=
  ⟨(topTheta (n+1)).full_localTypes.toInverses.categorical,
    fun X => ((topTheta (n+1)).range_iff X.val).trans (unit_iff X.val)⟩

abbrev realize : RelFun source (Raw 4) := send.follow (topTheta 4).includeAll
abbrev representative : RelFun (Raw 4) source := (topTheta 4).localize.follow back

theorem raw_test : ImageTest realize (property 3) :=
  (include_test 3).precompose concrete.categorical.1

theorem theorem_1_2 : FullPresentation realize (property 3) :=
  raw_test.presentation

theorem raw_dk {A B : source.Obj} (f : source.Hom A B) {Y : SSet.{1}}
    {j : original (Raw 4) ⟶ Y} (k : IsLocalization (marked (Raw 4)) j) :
    f.property.DwyerKan ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer realize).functor.map
        (show (⟨A⟩ : Base source) ⟶ ⟨B⟩ from f)))) :=
  LocalizesInto.realized_edge (F := realize) (P := property 3)
    theorem_1_2.localizes exact_source k (show (⟨A⟩ : Base source) ⟶ ⟨B⟩ from f)

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
