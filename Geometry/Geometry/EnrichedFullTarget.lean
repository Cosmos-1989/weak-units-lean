module
public import Geometry.EnrichedSectionLocalization
public import Geometry.SphericalPresentations

@[expose] public section

/-! # The realization of recursive enrichments in the unrestricted category of complete theta spaces -/
namespace WeakUnits.Geometry.Localization.Recursive
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global WeakUnits.Geometry.Sites.Presented
open scoped WeakUnits.Geometry.RecursiveEnrichment
open Sites.Presented (allTheta thetaInclusion thetaImage weakTheta truncateTheta)
open Multi.Global (allComplete gridInclusion gridImage weakGrid truncateGrid)
open Sites.Diagrams.Free.Enriched (reconstruct exact_enriched grid gridBack grid_inverses)
open Sites.PrescribedFillers.Tower.Enriched (comparison_on_models)
open Joyal.Marked (IsLocalization)
open Joyal.Image (into incl)
variable {Y : SSet.{1}}

abbrev enrichedReal := Sites.PrescribedFillers.Tower.Enriched.realization
abbrev ambient := enrichedReal.follow (thetaInclusion 4)

def intoTheta : quasi (Enrichment.relative 3) ⟶ weakTheta 4 :=
  inducedQuasi enrichedReal ≫ into (inducedQuasi (thetaInclusion 4))

def fromTheta : weakTheta 4 ⟶ quasi (Enrichment.relative 3) :=
  incl (inducedQuasi (thetaInclusion 4)) ≫ inducedQuasi (truncateTheta 4) ≫
    inducedQuasi reconstruct

theorem pair : SimplicialHo.Pair intoTheta fromTheta :=
  (thetaImage 4).compose comparison_on_models.localizedComparison.equivalence

theorem commutes :
    intoTheta ≫ incl (inducedQuasi (thetaInclusion 4)) =
      inducedQuasi enrichedReal ≫ inducedQuasi (thetaInclusion 4) := by
  rw [intoTheta,Category.assoc,Joyal.Image.into_incl]

theorem theta_image : ImageTest ambient (thetaCondition 4) :=
  (theta_test 4).precompose comparison_on_models.categorical.1

theorem theorem_1_2_full_image : FullPresentation ambient (thetaCondition 4) :=
  theta_image.presentation

theorem detects {A B : Base (Enrichment.relative 3)} (f : A ⟶ B)
    {j : original (allTheta 4) ⟶ Y} (k : IsLocalization (marked (allTheta 4)) j) :
    f.DK ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer ambient).functor.map f))) :=
  LocalizesInto.realized_edge (F := ambient) (P := thetaCondition 4)
    theorem_1_2_full_image.localizes (exact_enriched 3) k f

end
end WeakUnits.Geometry.Localization.Recursive
