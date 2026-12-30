module
public import Geometry.DefinitionSevenRepresentatives

@[expose] public section

/-! # A strict functor of representatives with natural inverse homotopies -/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Wreath (present extract presentation)
open Joyal.Marked (IsLocalization)
abbrev realized (X : (thetaModels 4).Obj) := (ambient.obj (back.obj X)).obj

theorem natural_models :
    ∃ (p : ∀ X : (thetaModels 4).Obj, realized X ⟶ X.obj)
      (q : ∀ X : (thetaModels 4).Obj, X.obj ⟶ realized X),
      (∀ X, pointwise _ (p X) ∧ pointwise _ (q X) ∧
        SinglePath (p X ≫ q X) (𝟙 _) ∧ SinglePath (q X ≫ p X) (𝟙 _)) ∧
      ∀ {X Y} (f : (thetaModels 4).Hom X Y),
        SinglePath ((ambient.map (back.map f)).hom ≫ p Y) (p X ≫ f.hom) ∧
        SinglePath (f.hom ≫ q Y) (q X ≫ (ambient.map (back.map f)).hom) := by
  obtain ⟨p,q,h,k⟩ := Wreath.natural_representatives _ Theta.Direct.diagrams
  exact ⟨p,q,fun X => (h X).2,k⟩

theorem realizes_dk {A B : source.Obj} (f : source.Hom A B) {Y : SSet.{1}}
    {j : original (allTheta 4) ⟶ Y} (k : IsLocalization (marked (allTheta 4)) j) :
    f.property.DwyerKan ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer ambient).functor.map
        (show (⟨A⟩ : Base source) ⟶ ⟨B⟩ from f)))) :=
  LocalizesInto.realized_edge (F := ambient) (P := thetaCondition 4)
    image.presentation.localizes exact_source k (show (⟨A⟩ : Base source) ⟶ ⟨B⟩ from f)

end
end WeakUnits.Geometry.Localization.RecursiveSource
