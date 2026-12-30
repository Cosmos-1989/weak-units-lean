module
public import Geometry.RealizedRoofWords

@[expose] public section

/-! # Realization embeds the roof category fully faithfully into every complete target -/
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
open Sites.Presented (topTheta)
open Theta.Indexed (CoversAll)
open Ordinary (UnitArrow)
variable {A B C : source.Obj}
open Cells.DefinitionSeven (Roof dk_of_cover)
variable {Y : SSet.{1}} {j : original (allTheta 4) ⟶ Y}

abbrev toComplete (n : IsLocalization (marked (allTheta 4)) j) :
    Words source ⥤ Y.HomotopyCategory := functor ambient.induced ⋙ chosenWords n

theorem fully_faithful_on_words (n : IsLocalization (marked (allTheta 4)) j) :
    (toComplete n).Full ∧ (toComplete n).Faithful := by
  let _ := chosen_equivalence n
  let _ : (functor ambient.induced).Full := ⟨fun {x y} => (ambient_fully_faithful x.val y.val).2⟩
  let _ : (functor ambient.induced).Faithful := ⟨fun {x y} => (ambient_fully_faithful x.val y.val).1⟩
  exact ⟨inferInstance,inferInstance⟩

abbrev realizedRoofs (n : IsLocalization (marked (allTheta 4)) j) :
    RoofCategory ⥤ Y.HomotopyCategory := roofWords ⋙ toComplete n

theorem roof_full (n : IsLocalization (marked (allTheta 4)) j) :
    (realizedRoofs n).Full ∧ (realizedRoofs n).Faithful := by
  let _ := words_equivalence
  obtain ⟨h,l⟩ := fully_faithful_on_words n
  exact ⟨inferInstance,inferInstance⟩

def roof_realization (n : IsLocalization (marked (allTheta 4)) j) :
    roofFunctor ⋙ realizedRoofs n ≅ after j :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight words_iso (toComplete n)

end
end WeakUnits.Geometry.Localization.RecursiveSource
