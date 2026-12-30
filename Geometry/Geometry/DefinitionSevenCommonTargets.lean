module
public import Geometry.PrecomposeLocalizationUnit
public import Geometry.DefinitionSevenTuples

@[expose] public section

/-! # Localization units of the recursive presentations over each full subcategory -/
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
open scoped WeakUnits.Geometry.Multi WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Multi.Iteration.Iterated (Level stages)
open Wreath.Tuples (Results results)
open Cells.DefinitionSeven (laws ids diagrams)
variable (T : Level 4)
open Multi.Global (gridInclusion allComplete)
open Wreath.Successive (onTheta onGrid)
variable {X Y : SSet.{1}} {i : original (allTheta 4) ⟶ X}
    {j : original (allComplete 4) ⟶ Y}
abbrev grid : RelFun source (allComplete 4) :=
  (send.follow (Multi.fromTheta 4)).follow (gridInclusion 4)

theorem common_theta (a : IsLocalization (marked (allTheta 4)) i) :
    let W := Wreath.Tuples.commonTheta i
    ∃ (c : original source ⟶ W) (s : original T.relative ⟶ W),
      c ≫ forgetProperty i (thetaCondition 4) = originalMap ambient ≫ i ∧
      s ≫ forgetProperty i (thetaCondition 4) = originalMap (onTheta T) ≫ i ∧
      OverTarget (toSets T) (ofSets T) c s := by
  intro W
  obtain ⟨c,s,e,k,l⟩ := Wreath.Successive.common_theta T Wreath.standard a
  refine ⟨originalMap toCellular ≫ c,s,?_,k,(l Wreath.standard).precompose_iso
    cellular.categorical.1 Cells.DefinitionSeven.from_to⟩
  rw [Category.assoc,e]
  rfl

theorem common_grid (b : IsLocalization (marked (allComplete 4)) j) :
    let V := targetOf j (gridCondition 4)
    ∃ (d : original source ⟶ V) (t : original T.relative ⟶ V),
      d ≫ forgetProperty j (gridCondition 4) = originalMap grid ≫ j ∧
      t ≫ forgetProperty j (gridCondition 4) = originalMap (onGrid T) ≫ j ∧
      OverTarget (toSets T) (ofSets T) d t := by
  intro V
  obtain ⟨d,t,e,k,l⟩ := Wreath.Successive.common_grid T Wreath.standard b
  refine ⟨originalMap toCellular ≫ d,t,?_,k,(l Wreath.standard).precompose_iso
    cellular.categorical.1 Cells.DefinitionSeven.from_to⟩
  rw [Category.assoc,e]
  rfl

end
end WeakUnits.Geometry.Localization.RecursiveSource
