module
public import Geometry.RawDKDetection
public import Geometry.LocalDiagonalCriterion

@[expose] public section

/-! # Two endpoint tests and a diagonal on the chosen strict representatives -/
namespace WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath Fibrant)
open Sites.Presented (topTheta completeTheta presheaves basic_iff fibrantDiagrams)
open scoped WeakUnits.Geometry.Sites.Presented
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Joyal.Marked (IsLocalization)
open Theta (theta)
variable {n : ℕ}
open Sites.Presented (TwoTests)
open Sites (pre)
variable {X Y : Shape}

theorem value_model (X : Shape) : P.models (value X) :=
  (send.obj (representative.obj X)).property

/-- The same family works for every map, even for source and target
outside the essential image of realization. -/
theorem endpoints :
    ∃ u : ∀ X : Shape, X ⟶ value X,
      (∀ X, P.tested (u X)) ∧ (∀ X, Eligible X ↔ pointwise _ (u X)) ∧
      ∀ {X Y : Shape} (f : X ⟶ Y), SinglePath (f ≫ u Y) (u X ≫ action f) ∧
        ((representative.map f).property.DwyerKan ↔ TwoTests f (value X) (value Y)) ∧
        ((representative.map f).property.DwyerKan ↔
          ∃ d : Y ⟶ value X, SinglePath (f ≫ d) (u X) ∧ SinglePath (d ≫ action f) (u Y)) := by
  obtain ⟨u,b,w,s⟩ := universal_family
  refine ⟨u,b,w,fun {X Y} f => ⟨s f,?_⟩⟩
  rw [← tested_dk]
  exact P.diagonal_criterion f (u X) (u Y) (action f) (b X) (b Y)
    (value_model X) (value_model Y) (s f)

theorem two_tests (f : X ⟶ Y) :
    (representative.map f).property.DwyerKan ↔
      Function.Surjective (SSet.mapπ₀ (pre f (value X))) ∧
      Function.Injective (SSet.mapπ₀ (pre f (value Y))) := by
  obtain ⟨_,_,_,e⟩ := endpoints
  exact (e f).2.1

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
