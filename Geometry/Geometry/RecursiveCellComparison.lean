module
public import Geometry.RecursiveGridImage
public import Geometry.CellBoundaryTest

@[expose] public section

/-! # Corollary 15.2 on the cell source and the recursive Tamsamani category -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace RecursiveModel
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent
  quasi inducedQuasi)
open Cells.Native

/-- The first functor starts with the chosen cylinder realization.
Its inverse starts with the discrete grid diagram. -/
abbrev toRecursive := Global.Models.toSets.follow (readGrid 4)
abbrev toCells := (asGrid 4).follow Global.Models.toCells

theorem detects_recursive : DetectsWeak toRecursive :=
  comp_detects Global.Models.detects_sets (detects_read 4)

theorem detects_cells : DetectsWeak toCells :=
  comp_detects (detects_grid 4) Global.Models.detects_cells

theorem cell_inverses : DiagramInverses toRecursive toCells :=
  Global.Models.cell_diagrams.comp (reverse 4)

theorem cell_comparison : Comparison toRecursive toCells :=
  compared (Strings.both (cell_inverses.localize_both CellModel.cell_laws
    (laws 4) CellModel.cell_ids (ids 4)))

/-- Both ordinary and infinity-categorical localization, with the
same pair of relative functors in both statements. -/
theorem corollary_15_2 :
    LocalizedComparison toRecursive toCells ∧ Independent toRecursive toCells ∧
      Categories.Pair toRecursive toCells :=
  ⟨cell_comparison.localizedComparison,cell_comparison.in_models,
    cell_comparison.diagrams.localized.ordinary⟩

end RecursiveModel
end
end WeakUnits.Geometry.Multi.Iteration
