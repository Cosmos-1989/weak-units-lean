module
public import Geometry.EnrichedSectionZigzag

@[expose] public section

/-! # Theorem 1.2 for the same strict section, its seven arrows and all marked indices -/
namespace WeakUnits.Geometry.Sites.PrescribedFillers.Tower.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Ordinary (RelFun Change)
open Enrichment.Reconstruction (reverse)
open Diagrams.Free.Enriched (reconstruct)
noncomputable section
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.RecursiveEnrichment
open WeakUnits.Geometry.Localization (LocalizedComparison Independent)
open Ordinary (Relative DiagramSpan DiagramInverses)
open Enrichment.Reconstruction (single_refinement)
abbrev realization := RecursiveEnrichment.Realization.fibrant
theorem round_trip {I : Relative.{0,0}} (A : RelFun I (Enrichment.relative 3)) :
    DiagramSpan A ((A.follow realization).follow reconstruct) :=
  (single_refinement.through Diagrams.Free.Enriched.inverses).mpr
    (section_zigzag.pre (A.follow realization))

theorem inverse_diagrams : DiagramInverses realization reconstruct :=
  ⟨fun _ A => (round_trip A).zigzag,section_zigzag⟩

theorem comparison_on_models : Localization.Comparison realization reconstruct :=
  Localization.compared (Strings.both (inverse_diagrams.localize_both
    (Enrichment.Reconstruction.laws 3) (Sites.laws (spaces 4))
    (Enrichment.Reconstruction.identities 3) (Sites.identities (spaces 4))))

theorem theorem_1_2 :
    Tamsamani.DetectsWeak realization ∧ Tamsamani.DetectsWeak reconstruct ∧
    LocalizedComparison realization reconstruct ∧ Independent realization reconstruct ∧
    Categories.Pair realization reconstruct ∧
    ∀ (I : Relative.{0,0}) (A : RelFun I (Enrichment.relative 3)),
      DiagramSpan A ((A.follow realization).follow reconstruct) :=
  ⟨fun p => (MarkedCompletion.GlobularCylinder.detects 4 ((reverse 3).map p)).trans
      (Enrichment.Reconstruction.detects p),detects,comparison_on_models.localizedComparison,
    comparison_on_models.in_models,comparison_on_models.diagrams.localized.ordinary,
    fun _ A => round_trip A⟩

end
end WeakUnits.Geometry.Sites.PrescribedFillers.Tower.Enriched
