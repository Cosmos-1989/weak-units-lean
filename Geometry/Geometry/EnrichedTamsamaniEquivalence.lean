module
public import Geometry.EnrichedLocalizations
public import Geometry.RecursiveCellComparison

@[expose] public section

/-! # Corollary 15.2 with the two recursive definitions as the source and target -/
namespace WeakUnits.Geometry.RecursiveEnrichment.TamsamaniComparison
open CategoryTheory Cells.Native
open Ordinary (Relative RelFun DiagramInverses)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.RecursiveEnrichment
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open WeakUnits.Geometry.Multi.Iteration.RecursiveModel
open Tamsamani (DetectsWeak)
noncomputable section
abbrev toIntrinsic := (Enrichment.Reconstruction.reverse 3).follow
  (CellModel.ofGlobular (n := 4))

abbrev fromIntrinsic := (CellModel.toGlobular (n := 4)).follow
  (Enrichment.Extraction.functor 3)

theorem intrinsic : DiagramInverses toIntrinsic fromIntrinsic := by
  have e : DiagramInverses (CellModel.ofGlobular (n := 4)) CellModel.toGlobular := by
    unfold DiagramInverses
    rw [CellModel.of_to,CellModel.to_of]
    exact ⟨fun _ _ => .refl _,.refl _⟩
  exact (Enrichment.Reconstruction.global 3).swap.diagrams.comp e

abbrev forward := toIntrinsic.follow toRecursive
abbrev backward := toCells.follow fromIntrinsic

theorem detects_forward : DetectsWeak forward :=
  fun p => (detects_recursive (toIntrinsic.map p)).trans
    ((Tower.Strict.dk_cells (Enrichment.Reconstruction.built _).property
      (Enrichment.Reconstruction.onFunctor p).read).symm.trans (Enrichment.Reconstruction.detects p))

theorem detects_backward : DetectsWeak backward :=
  fun p => (Enrichment.Extraction.dk ((CellModel.toGlobular (n := 4)).map (toCells.map p))).symm.trans
    ((Tower.Strict.dk_cells (CellModel.recursive (n := 4) _) (toCells.map p).read).trans (detects_cells p))

theorem diagrams : DiagramInverses forward backward :=
  intrinsic.comp cell_inverses

theorem comparison : Comparison forward backward :=
  compared (Strings.both (diagrams.localize_both (Enrichment.Reconstruction.laws 3)
    (laws 4) (Enrichment.Reconstruction.identities 3) (ids 4)))

theorem corollary_15_2 :
    LocalizedComparison forward backward ∧ Independent forward backward ∧
      Categories.Pair forward backward :=
  ⟨comparison.localizedComparison,comparison.in_models,comparison.diagrams.localized.ordinary⟩

end
end WeakUnits.Geometry.RecursiveEnrichment.TamsamaniComparison
