module
public import Geometry.EnrichedFullTarget
public import Geometry.IteratedTamsamaniCorollary

@[expose] public section

/-! # The same full subcategory receives both recursive realizations -/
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
open Multi.Iteration.Iterated (Level stages)
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
variable {n : ℕ}

abbrev enrichedGrid := grid.follow (gridInclusion 4)

abbrev iteratedGrid (T : Level n) := T.realize.follow (gridInclusion n)

theorem compare_grid : Comparison grid gridBack :=
  compared (Strings.both (grid_inverses.localize_both
    (Enrichment.Reconstruction.laws 3) (Multi.complete_laws 4)
    (Enrichment.Reconstruction.identities 3) (Multi.complete_ids 4)))

theorem realizes_grid : FullPresentation enrichedGrid (gridCondition 4) :=
  ((grid_test 4).precompose compare_grid.categorical.1).presentation

theorem iterated_image (T : Level n) : ImageTest (iteratedGrid T) (gridCondition n) :=
  (grid_test n).precompose T.comparison.categorical.1

theorem proposition_15_1 (n : ℕ) : FullPresentation (iteratedGrid (stages n)) (gridCondition n) :=
  (iterated_image _).presentation

theorem exact_iterated (T : Level n) : ExactMarks T.relative :=
  exact_marks (Ordinary.Relative.Saturated.of_detects (saturated_complete n) _
    T.detects_completion)

theorem detects_grid {A B : Base (Enrichment.relative 3)} (f : A ⟶ B)
    {j : original (allComplete 4) ⟶ Y} (k : IsLocalization (marked (allComplete 4)) j) :
    f.DK ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer enrichedGrid).functor.map f))) :=
  LocalizesInto.realized_edge (F := enrichedGrid) (P := gridCondition 4)
    realizes_grid.localizes (exact_enriched 3) k f

theorem detects_iterated (T : Level n) {A B : Base T.relative} (f : A ⟶ B)
    {j : original (allComplete n) ⟶ Y} (k : IsLocalization (marked (allComplete n)) j) :
    T.weak f ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer (iteratedGrid T)).functor.map f))) :=
  LocalizesInto.realized_edge (F := iteratedGrid T) (P := gridCondition n)
    (iterated_image T).localizes (exact_iterated T) k f

end
end WeakUnits.Geometry.Localization.Recursive
