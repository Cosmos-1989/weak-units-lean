module
public import Geometry.StrictComparisonOfModels
public import Geometry.RecursiveLocalizedChain
public import WeakUnits.PointRefinement

@[expose] public section

/-! # Arbitrary ambient vertices and strict common representatives -/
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
open Joyal.Image (Linked)
open Sites.Presented (completeTheta)
open Ordinary (CommonObject)
variable {Y : SSet.{1}} {j : original (allTheta 4) ⟶ Y}
abbrev vertex (j : original (allTheta 4) ⟶ Y) (A : source.Obj) :=
  j.app (op ⦋0⦌) (nerveEquiv.symm ((localizer ambient).functor.obj ⟨A⟩))

theorem vertices (a : IsLocalization (marked (allTheta 4)) j) (y : Y _⦋0⦌) :
    RepresentsProperty j (thetaCondition 4) y ↔
      ∃ A : source.Obj, Linked (X := Y) (vertex j A) y := by
  rw [image.vertices a]
  exact ⟨fun ⟨x,e⟩ => ⟨x.val,e⟩,fun ⟨x,e⟩ => ⟨⟨x⟩,e⟩⟩

theorem realized_link (a : IsLocalization (marked (allTheta 4)) j)
    (A B : source.Obj) :
    Linked (X := Y) (vertex j A) (vertex j B) ↔
      ∃ f : (thetaModels 4).Hom (send.obj A) (send.obj B), (thetaModels 4).weak f := by
  rw [show Linked (X := Y) (vertex j A) (vertex j B) ↔ _ from
    StrictTest.linked_iff (completeTheta 4) a
      (A := (localizer ambient).functor.obj ⟨A⟩) (B := (localizer ambient).functor.obj ⟨B⟩)]
  exact ⟨fun ⟨f,k⟩ => ⟨ObjectProperty.homMk f.hom,k⟩,
    fun ⟨f,k⟩ => ⟨ObjectProperty.homMk f.hom,k⟩⟩

theorem natural_inverse : DiagramInverses send back :=
  Cells.DefinitionSeven.diagrams.comp
    (Cells.Algebraic.theta_diagrams.comp (Sites.theta_description 4).diagrams_inverse)

end
end WeakUnits.Geometry.Localization.RecursiveSource
