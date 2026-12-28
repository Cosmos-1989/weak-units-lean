module
public import Geometry.TupleFibreComparison
public import Geometry.IndependentCylinderTheorem

@[expose] public section

/-! # The fixed section and Corollary 15.2 for every marked realization -/

namespace WeakUnits.Geometry.Localization.Wreath.Tuples
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Localization.Diagrams
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (UniversalRealization Presentation backward spaces space_laws space_ids)
open Theta.Direct.Grid
open Theta.Positive.Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets)
open Cells.Algebraic (source)
noncomputable section
open Joyal.Marked (IsLocalization)
open SimplicialHo (Related)

variable (R : UniversalRealization)

theorem corollary_15_2 : Results (tuples R.functor) (sectionOf backward) :=
  results (detects_both R.presentation).1 (detects_both R.presentation).2
    (tuple_diagrams R.presentation) Cells.Algebraic.laws (Tamsamani.tuple_laws 4)
    Cells.Algebraic.ids (Tamsamani.tuple_ids 4)

theorem joint :
    Presentation R.functor backward ∧
    Results R.functor backward ∧
    Results (tuples R.functor) (sectionOf backward) ∧
    Triangle (tuples R.functor) (fromSets 4) R.functor ∧
    Triangle (tuples R.functor) (completeGrid 4) (R.functor.follow (restrictGrid 4)) ∧
    Triangle (toSets 4) (sectionOf backward) backward :=
  ⟨R.presentation,results R.presentation.2.1 R.presentation.2.2.1 R.compared
    Cells.Algebraic.laws (space_laws 4) Cells.Algebraic.ids (space_ids 4),
    corollary_15_2 R,via_sets R,via_grid R,via_section⟩

theorem cylinders :
    Results (tuples Cylinders.functor) (sectionOf backward) ∧
    Triangle (tuples Cylinders.functor) (fromSets 4) Cylinders.functor ∧
    Triangle (tuples Cylinders.functor) (completeGrid 4)
      (Cylinders.functor.follow (restrictGrid 4)) ∧
    Triangle (toSets 4) (sectionOf backward) backward :=
  (joint Cylinders.model).2.2

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
