module
public import Geometry.DefinitionSevenCylinder

@[expose] public section

/-! # Every strict arrow is tested on all four marked mapping comparisons -/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Wreath (present extract presentation)
open Joyal.Marked (IsLocalization)
namespace Positive
open Cells.Native.FourNerve
open Cells.DefinitionSeven.Decode (encode decode)
open Sites.MarkedCompletion (PositiveDiagram)
open Sites.MarkedCompletion.Bivariant (ExactSource)
open Sites.MarkedCompletion.Bivariant
open Sites.MarkedCompletion (Equivalent)
open scoped WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open MonoidalCategory
open SimplicialHo (diagrams)
variable {A B : Base source}
def passes (F : Pairs 4 ⥤ SSet.{0}) (f : A ⟶ B) :=
  ∀ T : Targets 4, Equivalent (F.map (atTarget (markedNerve.map f) T))

theorem mapping_tests (f : A ⟶ B) :
    let u : Cells.DefinitionSeven.Arrow A.val B.val := f
    (u.property.DwyerKan ↔ passes (mappings 4) f) ∧
    (u.property.DwyerKan ↔ passes (labels 4) f) ∧
    (u.property.DwyerKan ↔ passes (positive 4) f) ∧
    (u.property.DwyerKan ↔ passes (onPure 4) f) ∧
    (u.property.DwyerKan ↔ passes (onRows 4) f) :=
  ⟨exact_nerve.detects (mappingTest 4) f,exact_nerve.detects (validTest 4) f,
    exact_nerve.detects (positiveTest 4) f,exact_nerve.detects (pureTest 4) f,
    exact_nerve.detects (gridTest 4) f⟩

theorem composite :
    exact_nerve.positiveIso ≪≫ exact_nerve.pureIso ≪≫ exact_nerve.rowIso =
      exact_nerve.directIso :=
  exact_nerve.composite

end Positive
end
end WeakUnits.Geometry.Localization.RecursiveSource
