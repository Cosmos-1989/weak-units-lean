module
public import WeakUnits.DefinitionSevenDiagrams
public import WeakUnits.UnitPreimageCriterion
public import Geometry.WreathRepresentationTest
public import Geometry.IteratedWreathCorollary

@[expose] public section

/-! # Localization for the recursive source of Definition 7.1 -/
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
open Cells.DefinitionSeven (laws ids inverse localization source_comparison)

scoped instance : (weak source).IsMultiplicative :=
  Strings.multiplicative laws ids

theorem cellular : Comparison toCellular fromCellular :=
  compared (Strings.both source_comparison)

theorem comparison : Comparison Cells.DefinitionSeven.realize choose :=
  compared (Strings.both localization)

def send : RelFun source (thetaModels 4) := Cells.DefinitionSeven.realize.follow (present 4)
def back : RelFun (thetaModels 4) source := (Wreath.extract 4).follow choose

theorem concrete : Comparison send back :=
  compared (Strings.both
    ((Cells.DefinitionSeven.diagrams.comp
        (Cells.Algebraic.theta_diagrams.comp (Sites.theta_description 4).diagrams_inverse)).localize_both laws (Sites.laws _) ids (Sites.identities _)))

abbrev ambient : RelFun source (allTheta 4) := send.follow (thetaInclusion 4)

theorem exact_source : ExactMarks source :=
  exact_marks (Ordinary.Relative.Saturated.of_detects
    (Ordinary.Relative.Saturated.of_detects (saturated_theta 4) _
      (Wreath.detects_presentation 4)) _ Cells.DefinitionSeven.detects.1)

end
end WeakUnits.Geometry.Localization.RecursiveSource
