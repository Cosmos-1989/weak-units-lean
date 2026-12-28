module
public import Geometry.CylinderCellModel

@[expose] public section

/-! # Theorem 1.2 for the specified completed cylinder map -/

namespace WeakUnits.Geometry.Localization.ByCylinders
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan hiding pre post
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Sites.Presented (allTheta thetaInclusion)
open Multi.Global (allComplete gridInclusion)
open Sites.MarkedCompletion.GlobularCylinder
open Joyal.Marked (IsLocalization)
variable {n : ℕ} {Y : SSet.{1}}

theorem theta_image : ImageTest theta (thetaCondition 4) :=
  (theta_test 4).precompose theta_comparison.categorical.1

theorem theorem_1_2 :
    FullPresentation theta (thetaCondition 4) ∧ Independent (realize 4) choose ∧
      Categories.Pair (realize 4) choose :=
  ⟨theta_image.presentation,theta_comparison.in_models,theta_comparison.diagrams.localized.ordinary⟩

theorem detect_theta {u v : CellsFour} (f : u ⟶ v)
    {j : original (allTheta 4) ⟶ Y} (d : IsLocalization (marked (allTheta 4)) j) :
    (CellModel.Arrow.read (X := u.val) (Y := v.val) f).cellDK ↔
      Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((localizer theta).functor.map f))) :=
  LocalizesInto.realized_edge (F := theta) (P := thetaCondition 4)
    theorem_1_2.1.localizes (exact_cells 4) d f

abbrev grid := (realize 4).follow (Multi.fromTheta 4)
abbrev fromGrid := (Multi.toTheta 4).follow choose
abbrev gridAmbient := grid.follow (gridInclusion 4)

theorem grid_inverse : DiagramInverses grid fromGrid :=
  theta_inverse.comp (Multi.from_to 4)

theorem grid_comparison : Comparison grid fromGrid :=
  compared (Strings.both (grid_inverse.localize_both CellModel.cell_laws
    (Multi.complete_laws _) CellModel.cell_ids (Multi.complete_ids _)))

theorem over_grid : FullPresentation gridAmbient (gridCondition 4) :=
  ((grid_test 4).precompose grid_comparison.categorical.1).presentation

theorem detect_grid {u v : CellsFour} (f : u ⟶ v)
    {j : original (allComplete 4) ⟶ Y} (d : IsLocalization (marked (allComplete 4)) j) :
    (CellModel.Arrow.read (X := u.val) (Y := v.val) f).cellDK ↔
      Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((localizer gridAmbient).functor.map f))) :=
  LocalizesInto.realized_edge (F := gridAmbient) (P := gridCondition 4)
    over_grid.localizes (exact_cells 4) d f

end
end WeakUnits.Geometry.Localization.ByCylinders
