module
public import Geometry.FunctorCategoryLocalization
public import Geometry.IndependentTheorems

@[expose] public section

/-! # The cylinder functor on every relative functor category -/

namespace WeakUnits.Geometry.Localization.Diagrams
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses SingleRefinement LocalizedInverses)
open Rezk.Kan (RelativeIso)
open Sites.Diagrams (sourceData sourceFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {I : Relative.{0,0}} {C D E : Relative.{1,0}}

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Cells.Native ByCylinders

variable (W : MorphismProperty J)

abbrev real := applyTo W (ByCylinders.realize 4)
abbrev sectionFunctor := applyTo W ByCylinders.choose
abbrev completeGrid := applyTo W ByCylinders.grid
abbrev gridSection := applyTo W ByCylinders.fromGrid
abbrev sets := applyTo W ByCylinders.toTamsamani
abbrev setsSection := applyTo W ByCylinders.ofTamsamani

theorem theta_comparison : Comparison (real W) (sectionFunctor W) :=
  compare W theta_inverse CellModel.cell_laws (Sites.laws _)
    CellModel.cell_ids (Sites.identities _)

theorem grid_comparison : Comparison (completeGrid W) (gridSection W) :=
  compare W grid_inverse CellModel.cell_laws (Multi.complete_laws _)
    CellModel.cell_ids (Multi.complete_ids _)

theorem sets_comparison : Comparison (sets W) (setsSection W) :=
  compare (F := toTamsamani) (G := ofTamsamani) W
    (grid_inverse.comp (Multi.Global.reverse 4)) CellModel.cell_laws (Multi.tamsamani_laws _)
    CellModel.cell_ids (Multi.tamsamani_ids _)

theorem strict_refinement : SingleRefinement (relative W (CellModel.source 4)) :=
  refinement W CellModel.single_refinement

theorem real_detects : Tamsamani.DetectsWeak (real W) :=
  detects W (ByCylinders.detect 4)

/-- The inverse comparisons here concern the localizations of the strict
diagram categories. The extensions work in every model of each localization. -/
theorem all_presentations :
    Independent (real W) (sectionFunctor W) ∧
    Independent (completeGrid W) (gridSection W) ∧
    Independent (sets W) (setsSection W) :=
  ⟨(theta_comparison W).in_models,(grid_comparison W).in_models,(sets_comparison W).in_models⟩

end
end WeakUnits.Geometry.Localization.Diagrams
