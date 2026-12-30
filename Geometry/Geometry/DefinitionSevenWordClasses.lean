module
public import Geometry.PrescribedVertexSpan
public import Geometry.SourceMappingClasses
public import Geometry.LocalizedArrowAction

@[expose] public section

/-! # Representatives of words in the localization of Definition 7.1 -/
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
theorem fully_faithful : Ordinary.FullyFaithful send.induced :=
  concrete.diagrams.localized.higher.ordinary.1

def classes (A B : source.Obj) :
    source.loc.Hom A B ≃ SSet.π₀ (Sites.Mapping (send.obj A).obj (send.obj B).obj) :=
  (topTheta 4).sourceWords fully_faithful A B

theorem strict_class (u : source.Hom A B) :
    classes A B (source.embed.map u) = Sites.component (send.map u).hom :=
  (topTheta 4).sourceWords_map fully_faithful u

theorem comp_class (u : source.loc.Hom A B) (v : source.loc.Hom B C) :
    classes A C (source.loc.mul u v) = Sites.compose (classes A B u) (classes B C v) :=
  (topTheta 4).sourceWords_comp fully_faithful u v

theorem weak_representative (z : source.loc.Hom A B) (h : UnitArrow (A := source.loc) z) :
    ∃ f : (thetaModels 4).Hom (send.obj A) (send.obj B),
      (thetaModels 4).weak f ∧ classes A B z = Sites.component f.hom := by
  obtain ⟨g,k⟩ := Sites.component_surjective _ _ (classes A B z)
  let f : (thetaModels 4).Hom (send.obj A) (send.obj B) := ObjectProperty.homMk g
  have p : (thetaModels 4).embed.map f = send.induced.map z :=
    ((topTheta 4).modelWords_map f).symm.trans
      ((congrArg ((topTheta 4).modelWords (send.obj A) (send.obj B)) k).trans
        ((topTheta 4).model_source fully_faithful z))
  refine ⟨f,saturated_theta 4 f ?_,k.symm⟩
  unfold Ordinary.Relative.BecomesUnit
  rw [p]
  exact h.map send.induced

end
end WeakUnits.Geometry.Localization.RecursiveSource
