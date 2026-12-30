module
public import Geometry.RoofLocalization

@[expose] public section

/-! # The arrow comparison with all complete theta models respects units and products -/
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

def ambientWords (A B : source.Obj) :
    source.loc.Hom A B ≃ (allTheta 4).loc.Hom (ambient.obj A) (ambient.obj B) :=
  (classes A B).trans ((completeTheta 4).modelWords (ambient.obj A) (ambient.obj B))

theorem ambient_map (u : source.Hom A B) :
    ambientWords A B (source.embed.map u) = (allTheta 4).embed.map (ambient.map u) :=
  (congrArg ((completeTheta 4).modelWords (ambient.obj A) (ambient.obj B)) (strict_class u)).trans
    ((completeTheta 4).modelWords_map (ambient.map u))

theorem ambient_mul (u : source.loc.Hom A B) (v : source.loc.Hom B C) :
    ambientWords A C (source.loc.mul u v) =
      (allTheta 4).loc.mul (ambientWords A B u) (ambientWords B C v) :=
  (congrArg ((completeTheta 4).modelWords (ambient.obj A) (ambient.obj C)) (comp_class u v)).trans
    ((completeTheta 4).modelWords_comp (U := ambient.obj A) (V := ambient.obj B)
      (W := ambient.obj C) (classes A B u) (classes B C v))

def onWords : Ordinary.Fun source.loc (allTheta 4).loc where
  obj A := ambient.obj A
  map {A B} := ambientWords A B
  one A := (ambient_map (source.one A)).trans (congrArg (allTheta 4).embed.map (ambient.one A))
  mul := ambient_mul

theorem ambient_action (z : source.loc.Hom A B) :
    ambientWords A B z = ambient.induced.map z :=
  Ordinary.Relative.lift_unique ambient.downstairs ambient.inverted
    (fun {_ _} u => onWords.map u) (fun f => ambient_map f)
    (fun u v => ambient_mul u v) z

theorem ambient_fully_faithful : Ordinary.FullyFaithful ambient.induced := by
  intro A B
  have h : (fun z : source.loc.Hom A B => ambient.induced.map z) = ambientWords A B :=
    funext fun z => (ambient_action z).symm
  change Function.Bijective (fun z : source.loc.Hom A B => ambient.induced.map z)
  rw [h]
  exact (ambientWords A B).bijective

end
end WeakUnits.Geometry.Localization.RecursiveSource
