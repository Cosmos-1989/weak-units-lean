module
public import Geometry.UniversalCylinderRealization
public import Geometry.IndependentTheorems
public import Geometry.CylinderFunctorCategories

@[expose] public section

/-! # Both localization comparisons for every realization of the fixed markings -/

namespace WeakUnits.Geometry.Localization.Wreath.Cylinders
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Change)
open Theta Theta.Site Theta.Positive
open Theta.Direct (spaces space_laws space_ids backward)
open WeakUnits.Cells WeakUnits.Cells.Algebraic WeakUnits.Cells.Native
open Sites.MarkedCompletion
open scoped WeakUnits.Geometry.Strings
open Pasting.Fillers (basepoint terminate)
open Direct (UniversalRealization)
open Bisimplicial
open scoped WeakUnits.Geometry.Localization.Diagrams
variable (R : UniversalRealization)

theorem compare : Comparison R.functor backward :=
  compared (Strings.both R.localization)

theorem theorem_1_2 : LocalizedComparison R.functor backward :=
  (compare R).localizedComparison

theorem independent : Independent R.functor backward :=
  (compare R).in_models

theorem ordinary : Categories.Pair R.functor backward :=
  Categories.from_localized R.localization

theorem diagram_categories {J : Type} [Category.{0} J] (W : MorphismProperty J) :
    Comparison (Diagrams.applyTo W R.functor) (Diagrams.applyTo W backward) :=
  Diagrams.compare W R.compared laws (space_laws _) ids (space_ids _)

theorem joint :
    Direct.Presentation R.functor backward ∧ Comparison R.functor backward ∧
    LocalizedComparison R.functor backward ∧ Independent R.functor backward ∧
    Categories.Pair R.functor backward :=
  ⟨R.presentation,compare R,theorem_1_2 R,independent R,ordinary R⟩

end
end WeakUnits.Geometry.Localization.Wreath.Cylinders
