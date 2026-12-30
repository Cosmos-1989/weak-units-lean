module
public import Geometry.IteratedCommonTarget

@[expose] public section

/-! # Presentation of the full top-truncated theta category by the iterated Tamsamani construction -/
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
open Theta.Positive.Rect.Multi (truncated)
variable (T : Level n)

theorem reverse_rectangles (n : ℕ) : DiagramInverses (Multi.toTheta n) (Multi.fromTheta n) := by
  have h : DiagramInverses (truncated n).fromFold (truncated n).toFold :=
    ⟨fun _ u => .chain (truncated n).target_chain u,
      .chain (truncated n).source_chain (.identity _)⟩
  exact (Multi.forward (Multi.sites_iso n)).comp
    (((Sites.iterated_description n).reverse.comp h).comp
      (Sites.theta_description n).diagrams_inverse)

abbrev toTheta := T.realize.follow (Multi.toTheta n)
abbrev fromRectangles := (Multi.fromTheta n).follow T.components

theorem iterated_comparison : Comparison (toTheta T) (fromRectangles T) :=
  compared (Strings.both ((T.inverses.comp (reverse_rectangles n)).localize_both
    T.laws (Sites.laws _) T.identities (Sites.identities _)))

abbrev iteratedTheta := (toTheta T).follow (thetaInclusion n)

theorem iterated_theta : FullPresentation (iteratedTheta T) (thetaCondition n) :=
  ((theta_test n).precompose (iterated_comparison T).categorical.1).presentation

theorem detects_on_theta {A B : Base T.relative} (f : A ⟶ B)
    {j : original (allTheta n) ⟶ Y} (k : IsLocalization (marked (allTheta n)) j) :
    T.weak f ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer (iteratedTheta T)).functor.map f))) :=
  LocalizesInto.realized_edge (F := iteratedTheta T) (P := thetaCondition n)
    (iterated_theta T).localizes (exact_iterated T) k f

end
end WeakUnits.Geometry.Localization.Recursive
