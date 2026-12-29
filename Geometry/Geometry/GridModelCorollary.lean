module
public import Geometry.ThetaGridModels

@[expose] public section

/-! # Corollary 15.2 through both full model categories -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open ObjectProperty (homMk)
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
open Sites.Presented (topTheta)

open Cells.Native
open WeakUnits.Geometry.Localization.ByCylinders

abbrev toSets := (Model.forward.follow (fromThetaModel 4)).follow (back 4)
abbrev toCells := ((discrete 4).follow (toThetaModel 4)).follow Model.backward

theorem cell_diagrams : DiagramInverses toSets toCells :=
  (Model.diagrams.comp (diagrams 4)).comp (back_inverses 4)

theorem cell_comparison : Comparison toSets toCells :=
  compared (Strings.both (cell_diagrams.localize_both CellModel.cell_laws
    (tamsamani_laws 4) CellModel.cell_ids (tamsamani_ids 4)))

/-- The inverse starts with the discrete presheaf on the grid. The forward
functor starts with the cylinder construction in dimension four. -/
theorem corollary_15_2 :
    LocalizedComparison toSets toCells ∧ Independent toSets toCells ∧
      Categories.Pair toSets toCells :=
  ⟨cell_comparison.localizedComparison,cell_comparison.in_models,
    cell_comparison.diagrams.localized.ordinary⟩

end Models
end
end WeakUnits.Geometry.Multi.Global
