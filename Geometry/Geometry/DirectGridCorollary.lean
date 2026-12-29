module
public import Geometry.DirectZigzag

@[expose] public section

/-! # Corollary 15.2 using the literal diagonal of the complete cylinder model -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
open WeakUnits.Geometry.Multi (Diagrams diagrams)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid indexed indexedMap)
open WeakUnits.Geometry.Multi.Global.Models (structureOn)
open Presented (completeTheta topTheta)
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented

/-- The original inverse agrees with the derived right Kan extension.
Both sides of this comparison are defined on every grid. -/
theorem reverse_zigzag (n : ℕ) : Zigzag (inverse n) (Models.toThetaModel n) :=
  .join ((Models.diagrams n).2.post (inverse n)) (.rev (.join
    ((Zigzag.step (into (top n))).pre (Models.toThetaModel n))
    (((forward_zigzag n).pre (Models.toThetaModel n)).post (inverse n))))

open Cells.Native
open WeakUnits.Geometry.Localization.ByCylinders

abbrev toSets := (Model.forward.follow (direct 4)).follow (Models.back 4)
abbrev toCells := ((Models.discrete 4).follow (inverse 4)).follow Model.backward

theorem uses_same_functors :
    Zigzag toSets Models.toSets ∧ Zigzag toCells Models.toCells :=
  ⟨((forward_zigzag 4).pre Model.forward).post (Models.back 4),
    ((reverse_zigzag 4).pre (Models.discrete 4)).post Model.backward⟩

theorem cell_diagrams : DiagramInverses toSets toCells :=
  (Model.diagrams.comp (direct_diagrams (top 4))).comp (Models.back_inverses 4)

theorem cell_comparison : Comparison toSets toCells :=
  compared (Strings.both (cell_diagrams.localize_both CellModel.cell_laws
    (Multi.tamsamani_laws 4) CellModel.cell_ids (Multi.tamsamani_ids 4)))

theorem corollary_15_2 :
    LocalizedComparison toSets toCells ∧ Independent toSets toCells ∧
      Categories.Pair toSets toCells :=
  ⟨cell_comparison.localizedComparison,cell_comparison.in_models,
    cell_comparison.diagrams.localized.ordinary⟩

end
end WeakUnits.Geometry.Sites.Rectangular
