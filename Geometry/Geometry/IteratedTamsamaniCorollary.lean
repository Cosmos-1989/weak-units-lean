module
public import Geometry.IteratedStrictComparison

@[expose] public section

/-! # Corollary 15.2 with both successive definitions, including the ordinary localizations -/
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
open Sites.Diagrams.Free.Enriched (grid gridBack grid_inverses)
open Ordinary (Zigzag DiagramSpan)
open Enrichment.Reconstruction (single_refinement)
theorem forward_grid : forward T = grid.follow T.components := rfl

theorem backward_grid : backward T = T.realize.follow gridBack := rfl

theorem after_forward : Zigzag grid ((forward T).follow T.realize) :=
  T.inverses.2.pre grid

theorem after_backward : Zigzag T.realize ((backward T).follow grid) :=
  grid_inverses.2.pre T.realize

theorem marked_spans {I : Relative.{0,0}} (A B : RelFun I (Enrichment.relative 3)) :
    DiagramSpan A B ↔ Zigzag (A.follow (forward T)) (B.follow (forward T)) :=
  single_refinement.through (diagram_criterion T)

theorem represents {I : Relative.{0,0}} (Y : RelFun I T.relative) :
    Zigzag Y ((Y.follow (backward T)).follow (forward T)) ∧
    ∀ A : RelFun I (Enrichment.relative 3),
      Zigzag Y (A.follow (forward T)) ↔ DiagramSpan A (Y.follow (backward T)) :=
  single_refinement.represent (diagram_criterion T) Y

end Comparison
open Comparison
open Sites.Diagrams.Free.Enriched (grid)
open Ordinary (Zigzag DiagramSpan)

theorem corollary_15_2 :
    let T := stages 4
    let F := Comparison.forward T
    let G := Comparison.backward T
    LocalizedComparison F G ∧ Independent F G ∧ Categories.Pair F G ∧
    DetectsWeak F ∧ DetectsWeak G ∧
    Zigzag grid (F.follow T.realize) ∧ Zigzag T.realize (G.follow grid) ∧
    ∀ {I : Relative.{0,0}} (A B : RelFun I (Enrichment.relative 3)),
      DiagramSpan A B ↔ Zigzag (A.follow F) (B.follow F) := by
  intro T F G
  have e := Comparison.equivalence T
  exact ⟨e.localized,e.any,e.ordinary,e.detects,e.reflects,
    after_forward T,after_backward T,fun A B => marked_spans T A B⟩

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
