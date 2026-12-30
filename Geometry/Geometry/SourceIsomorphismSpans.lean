module
public import Geometry.DefinitionSevenWordClasses

@[expose] public section

/-! # A prescribed invertible word is a span of strict cellular covers -/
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
/-- Keep the equality with the original word, including its direction.
Both legs lift cells relative to their boundaries, uniquely at the top. -/
theorem covers_of_unit (z : source.loc.Hom A B) (h : UnitArrow (A := source.loc) z) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      CoversAll u.val ∧ CoversAll v.val ∧
      source.loc.mul (source.embed.map u) z = source.embed.map v := by
  obtain ⟨f,w,t⟩ := weak_representative z h
  obtain ⟨C,u,v,l,r,q⟩ := Cells.DefinitionSeven.covers_arrow (A := A) (B := B)
    ((Wreath.extract 4).map f) ((Sites.theta_description 4).parse.weak f w)
  refine ⟨C,u,v,l,r,(classes C B).injective ?_⟩
  erw [comp_class (source.embed.map u) z,strict_class u,strict_class v,t,Sites.compose_components]
  exact Sites.same.mpr q

theorem covers_of_iso {X : SSet.{1}} {i : original source ⟶ X}
    (a : IsLocalization (marked source) i)
    (e : (chosenHo i).obj ⟨A⟩ ≅ (chosenHo i).obj ⟨B⟩) :
    ∃ C : source.Obj, ∃ (u : source.Hom C A) (v : source.Hom C B),
      CoversAll u.val ∧ CoversAll v.val ∧
      (chosenHo i).map (X := ⟨C⟩) (Y := ⟨A⟩) u ≫ e.hom =
        (chosenHo i).map (X := ⟨C⟩) (Y := ⟨B⟩) v := by
  let _ := chosen_equivalence a
  let t := (chosenWords a).preimageIso (X := (includeWords source).obj ⟨A⟩)
    (Y := (includeWords source).obj ⟨B⟩) e
  obtain ⟨C,u,v,l,r,q⟩ := covers_of_unit (A := A) (B := B) t.hom
    ⟨t.inv,t.hom_inv_id,t.inv_hom_id⟩
  refine ⟨C,u,v,l,r,?_⟩
  have m := congrArg ((chosenWords a).map (X := (includeWords source).obj ⟨C⟩)
    (Y := (includeWords source).obj ⟨B⟩)) q
  change (chosenWords a).map ((includeWords source).map (X := ⟨C⟩) (Y := ⟨A⟩) u ≫ t.hom) =
    (chosenWords a).map ((includeWords source).map (X := ⟨C⟩) (Y := ⟨B⟩) v) at m
  rw [Functor.map_comp] at m
  have l : (chosenWords a).map t.hom = e.hom := by
    exact (chosenWords a).map_preimage e.hom
  erw [l] at m
  exact m

end
end WeakUnits.Geometry.Localization.RecursiveSource
