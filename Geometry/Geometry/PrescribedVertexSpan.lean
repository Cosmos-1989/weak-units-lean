module
public import WeakUnits.PrescribedRealizationSpans
public import Geometry.ChosenModelClasses
public import Geometry.RecursiveVertexSpans

@[expose] public section

/-! # Representing the prescribed isomorphism by one strict DK span -/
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
abbrev actualModel (A : source.Obj) := (localizer ambient).functor.obj ⟨A⟩
abbrev after (j : original (allTheta 4) ⟶ Y) :=
  (localizer ambient).functor ⋙ chosenHo j
variable {A B : source.Obj}

theorem over_arrow (a : IsLocalization (marked (allTheta 4)) j)
    (p : actualModel A ⟶ actualModel B) (e : weak (allTheta 4) p) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      source.weak u ∧ source.weak v ∧
      (after j).map (X := ⟨C⟩) (Y := ⟨A⟩) u ≫ (chosenHo j).map p =
        (after j).map (X := ⟨C⟩) (Y := ⟨B⟩) v := by
  let f : (thetaModels 4).Hom (send.obj A) (send.obj B) := ObjectProperty.homMk p.hom
  have w : (thetaModels 4).weak f := e
  obtain ⟨C,u,v,l,r,t⟩ := Cells.DefinitionSeven.realizes_arrow (A := A) (B := B)
    ((Wreath.extract 4).map f) ((Sites.theta_description 4).parse.weak f w)
  refine ⟨C,u,v,l,r,?_⟩
  let x : actualModel C ⟶ actualModel A := ambient.map u
  let y : actualModel C ⟶ actualModel B := ambient.map v
  change (chosenHo j).map x ≫ (chosenHo j).map p = (chosenHo j).map y
  rw [← Functor.map_comp]
  exact (StrictTest.map_iff (completeTheta 4) a _ _).mpr (Sites.same.mpr t)

theorem prescribed (a : IsLocalization (marked (allTheta 4)) j)
    (e : (after j).obj ⟨A⟩ ≅ (after j).obj ⟨B⟩) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      source.weak u ∧ source.weak v ∧
      (after j).map (X := ⟨C⟩) (Y := ⟨A⟩) u ≫ e.hom =
        (after j).map (X := ⟨C⟩) (Y := ⟨B⟩) v := by
  obtain ⟨f,w,l⟩ := StrictTest.representative (completeTheta 4) a
    (A := actualModel A) (B := actualModel B) e
  obtain ⟨C,u,v,h,k,s⟩ := over_arrow a f w
  exact ⟨C,u,v,h,k,l ▸ s⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
