module
public import Geometry.WeakSpanCriterion
public import Geometry.JointPureTarget
public import Geometry.CylinderTamsamani

@[expose] public section

/-! # A single strict span detected by actual cylinders or by either comparison model -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Cells Cells.Native
open Categories (Base weak)
open Ordinary (Relative RelFun SingleRefinement DiagramInverses)
variable {C D : Relative.{1,0}}

open WeakUnits.Geometry.Localization.ByCylinders
open scoped WeakUnits.Geometry.Localization.Intrinsic
variable {A : Fin 2 → J ⥤ Base cellSource}

/-- The test uses the specified realization, including all chosen cylinders and completion. -/
abbrev cylinders (P : J ⥤ Base cellSource) :=
  P ⋙ Categories.functor (WeakUnits.Geometry.Localization.ByCylinders.realize 4).toFun

abbrev onGrid (P : J ⥤ Base cellSource) :=
  P ⋙ Categories.functor grid.toFun

abbrev onSets (P : J ⥤ Base cellSource) :=
  P ⋙ Categories.functor toTamsamani.toFun

theorem strict_iff_paths : StrictSpan A ↔ Linked (A 0) (A 1) :=
  strict_iff.trans (span_iff_linked CellModel.single_refinement)

theorem strict_iff_cylinders :
    StrictSpan A ↔ Linked (cylinders (A 0)) (cylinders (A 1)) :=
  strict_iff.trans (span_iff_target CellModel.single_refinement theta_inverse)

theorem strict_iff_grid : StrictSpan A ↔ Linked (onGrid (A 0)) (onGrid (A 1)) :=
  strict_iff.trans (span_iff_target CellModel.single_refinement grid_inverse)

theorem strict_iff_sets : StrictSpan A ↔ Linked (onSets (A 0)) (onSets (A 1)) :=
  strict_iff.trans (span_iff_target CellModel.single_refinement
    (F := toTamsamani) (G := ofTamsamani) (grid_inverse.comp (Multi.Global.reverse 4)))

/-- A single middle diagram works for every arrow class on the index at once. -/
theorem joint_criterion : StrictSpan A ↔
    Linked (cylinders (A 0)) (cylinders (A 1)) ∨
    Linked (onGrid (A 0)) (onGrid (A 1)) ∨ Linked (onSets (A 0)) (onSets (A 1)) :=
  ⟨fun h => .inl (strict_iff_cylinders.mp h),
    fun h => h.elim strict_iff_cylinders.mpr
      (fun b => b.elim strict_iff_grid.mpr strict_iff_sets.mpr)⟩

end
end WeakUnits.Geometry.Sites.Diagrams
