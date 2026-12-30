module
public import Geometry.IteratedTamsamaniTheorem
public import Geometry.EnrichedSectionLocalization
public import Geometry.ExplicitGridLocalization
public import Geometry.SaturatedComparison

@[expose] public section

/-! # Completion and the strict comparison through a common four-fold target -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Tamsamani (DetectsWeak)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent
  quasi inducedQuasi)
open scoped WeakUnits.Geometry.RecursiveEnrichment WeakUnits.Geometry.Localization.Diagrams
open WeakUnits.Geometry.Localization (saturated_theta saturated_complete saturated_tamsamani)
open WeakUnits.Geometry.Localization.Wreath.Tuples (Results results)
open Sites.Diagrams.Free.Enriched (sets setsBack)
open Cells.Native
open Ordinary.Relative (Saturated)
namespace Comparison
variable (T : Level 4)
theorem tuple_inverse : DiagramInverses sets setsBack :=
  (Sites.PrescribedFillers.Tower.Enriched.inverse_diagrams.comp (Multi.from_to 4)).comp (Global.reverse 4)

def forward := sets.follow T.readGrid
def backward := T.asGrid.follow setsBack

theorem diagram_criterion : DiagramInverses (forward T) (backward T) :=
  tuple_inverse.comp T.grid_reverse

theorem detects_forward : DetectsWeak (forward T) :=
  comp_detects (Categories.reflects sets
    (Saturated.of_detects (saturated_theta 4) _
      Sites.PrescribedFillers.Tower.Enriched.theorem_1_2.1)
    tuple_inverse.adjoint.some.equivalence) T.detects_read

theorem detects_backward : DetectsWeak (backward T) :=
  comp_detects T.detects_grid
    (Categories.reflects _ (saturated_tamsamani 4) tuple_inverse.adjoint.some.swap.equivalence)

theorem equivalence : Results (forward T) (backward T) :=
  results (detects_forward T) (detects_backward T) (diagram_criterion T)
    (Enrichment.Reconstruction.laws 3) T.laws (Enrichment.Reconstruction.identities 3) T.identities

theorem completion (S : Level n) : Results S.realize S.components :=
  results S.detects_completion S.detects_components S.inverses S.laws (complete_laws n)
    S.identities (complete_ids n)

end Comparison
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
