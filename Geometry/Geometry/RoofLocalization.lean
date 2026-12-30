module
public import Geometry.ChosenRoofClasses

@[expose] public section

/-! # The strict roof category is a mathlib localization of the actual source -/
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
variable {X : SSet.{1}} {i : original source ⟶ X}

abbrev RoofCategory := Categories.Object Roof.category
abbrev roofFunctor : Base source ⥤ RoofCategory := functor Roof.fromSource
abbrev roofWords : RoofCategory ⥤ Words source := functor Roof.toWords

theorem words_equivalence : roofWords.IsEquivalence :=
  Categories.equivalence Roof.equivalence

def words_iso : roofFunctor ⋙ roofWords ≅ includeWords source :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b f
    exact (Category.comp_id ((roofFunctor ⋙ roofWords).map f)).trans
      ((Roof.commutes (A := a.val) (B := b.val) f).trans
        (Category.id_comp ((includeWords source).map f)).symm))

theorem roof_localization : roofFunctor.IsLocalization (weak source) := by
  let _ := words_equivalence
  let E := roofWords.asEquivalence
  exact Functor.IsLocalization.of_equivalence_target (includeWords source) (weak source)
    roofFunctor E.symm
    (Functor.isoWhiskerRight words_iso.symm E.inverse ≪≫
      Functor.associator roofFunctor E.functor E.inverse ≪≫
      Functor.isoWhiskerLeft roofFunctor E.unitIso.symm ≪≫ roofFunctor.rightUnitor)

/-- The comparison with the homotopy category of any localization is
an equivalence even when objects are chosen outside the original image. -/
def roofComparison (m : IsLocalization (marked source) i) :
    RoofCategory ⥤ X.HomotopyCategory :=
  roofWords ⋙ chosenWords m

theorem roof_equivalence (m : IsLocalization (marked source) i) :
    (roofComparison m).IsEquivalence := by
  let _ := words_equivalence
  let _ := chosen_equivalence m
  unfold roofComparison
  infer_instance

def roof_factor (m : IsLocalization (marked source) i) :
    roofFunctor ⋙ roofComparison m ≅ chosenHo i :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight words_iso (chosenWords m) ≪≫
    eqToIso (chosen_factor m)

end
end WeakUnits.Geometry.Localization.RecursiveSource
