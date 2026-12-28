module
public import Geometry.UniversalLocalizations
public import Geometry.CompositeLifts
public import WeakUnits.ComparisonOnTuples

@[expose] public section

/-! # The two explicit presentations of complete grids and all their localizations -/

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

section
variable {C D : Relative.{1,0}} [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
    {F : RelFun C D} {G : RelFun D C}

structure Results (F : RelFun C D) (G : RelFun D C) : Prop where
  detects : Tamsamani.DetectsWeak F
  reflects : Tamsamani.DetectsWeak G
  diagrams : DiagramInverses F G
  compare : Comparison F G
  localized : LocalizedComparison F G
  ordinary : Categories.Pair F G
  any : Independent F G
  categories : ∀ {J : Type} [Category.{0} J] (W : MorphismProperty J),
    Independent (Diagrams.applyTo W F) (Diagrams.applyTo W G)

theorem results (f : Tamsamani.DetectsWeak F) (g : Tamsamani.DetectsWeak G)
    (a : DiagramInverses F G) (c : Rezk.WeakLaws C) (d : Rezk.WeakLaws D)
    (x : Rezk.Kan.MG.Ids C) (y : Rezk.Kan.MG.Ids D) : Results F G := by
  have l := a.localize_both c d x y
  have b := compared (Strings.both l)
  exact ⟨f,g,a,b,b.localizedComparison,Categories.from_localized l,b.in_models,
    fun W => (Diagrams.compare W a c d x y).in_models⟩

theorem global (h : Global F G) (c : Rezk.WeakLaws C) (d : Rezk.WeakLaws D)
    (x : Rezk.Kan.MG.Ids C) (y : Rezk.Kan.MG.Ids D) : Results F G :=
  results h.detects h.reflects h.diagrams c d x y
end

variable (n : ℕ)

theorem through_grid : Results (restrictGrid n) (extendGrid n) :=
  global (Theta.Direct.Grid.theta_grid n) (space_laws n) (Tamsamani.direct_laws n)
    (space_ids n) (Tamsamani.direct_ids n)

theorem proposition_15_1 : Results (completeGrid n) (components n) :=
  global (Theta.Direct.Grid.proposition_15_1 n) (Tamsamani.tuple_laws n) (Tamsamani.direct_laws n)
    (Tamsamani.tuple_ids n) (Tamsamani.direct_ids n)

theorem through_theta : Results (toSets n) (fromSets n) :=
  global (theta_sets n) (space_laws n) (Tamsamani.tuple_laws n)
    (space_ids n) (Tamsamani.tuple_ids n)

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
