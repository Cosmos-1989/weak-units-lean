module
public import Geometry.EnrichedCylinderSpan
public import Geometry.EnrichedTamsamaniEquivalence
public import Geometry.CylinderDiagramPaths
public import WeakUnits.EnrichedRefinement

@[expose] public section

/-! # Strict enriched spans detected through arbitrary zigzags on the completed realizations -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Categories (Base weak)
open Ordinary (RelFun Relative)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse built onFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open scoped WeakUnits.Geometry.RecursiveEnrichment
open MarkedCompletion.GlobularCylinder (weakUnits marked)
open MarkedCompletion (label)
open Theta.Positive.PureSite
open Ordinary (DiagramInverses)
open Enrichment.Reconstruction (single_refinement)
open WeakUnits.Geometry.RecursiveEnrichment.Realization (backward)
open WeakUnits.Geometry.RecursiveEnrichment
open WeakUnits.Geometry.Multi (fromTheta toTheta)
abbrev reconstruct := Sites.choose.follow (Enrichment.Extraction.functor 3)

theorem inverses : DiagramInverses RecursiveEnrichment.Realization.fibrant reconstruct :=
  (Enrichment.Reconstruction.global 3).swap.diagrams.comp MarkedCompletion.GlobularCylinder.diagrams

abbrev grid := RecursiveEnrichment.Realization.fibrant.follow (fromTheta 4)
abbrev gridBack := (toTheta 4).follow reconstruct
abbrev sets := grid.follow (Multi.D 4)
abbrev setsBack := (Multi.Global.forward 4).follow gridBack

theorem grid_inverses : DiagramInverses grid gridBack :=
  inverses.comp (Multi.from_to 4)

theorem set_inverses : DiagramInverses sets setsBack :=
  grid_inverses.comp (Multi.Global.reverse 4)

variable {A : Fin 2 → J ⥤ Enriched 3}

theorem strict_paths : Span A ↔ Linked (A 0) (A 1) :=
  span_iff.trans (span_iff_linked single_refinement)

theorem strict_models :
    Span A ↔ Linked (A 0 ⋙ fibrant) (A 1 ⋙ fibrant) :=
  span_iff.trans (span_iff_target single_refinement inverses)

theorem strict_grid :
    Span A ↔ Linked (A 0 ⋙ Categories.functor grid.toFun) (A 1 ⋙ Categories.functor grid.toFun) :=
  span_iff.trans (span_iff_target single_refinement grid_inverses)

theorem strict_sets :
    Span A ↔ Linked (A 0 ⋙ Categories.functor sets.toFun) (A 1 ⋙ Categories.functor sets.toFun) :=
  span_iff.trans (span_iff_target single_refinement set_inverses)

theorem strict_recursive :
    Span A ↔ Linked (A 0 ⋙ Categories.functor TamsamaniComparison.forward.toFun)
      (A 1 ⋙ Categories.functor TamsamaniComparison.forward.toFun) :=
  span_iff.trans (span_iff_target single_refinement TamsamaniComparison.diagrams)

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
