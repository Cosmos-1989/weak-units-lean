module
public import Geometry.DefinitionSevenCommonTargets

@[expose] public section

/-! # The two full targets are equivalent under both source nerves -/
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
theorem simultaneous
    (a : IsLocalization (marked (allTheta 4)) i)
    (b : IsLocalization (marked (allComplete 4)) j) :
    let W := Wreath.Tuples.commonTheta i
    let V := targetOf j (gridCondition 4)
    ∃ (c : original source ⟶ W) (s : original T.relative ⟶ W)
      (d : original source ⟶ V) (t : original T.relative ⟶ V)
      (p : W ⟶ V) (q : V ⟶ W),
      c ≫ forgetProperty i (thetaCondition 4) = originalMap ambient ≫ i ∧
      s ≫ forgetProperty i (thetaCondition 4) = originalMap (onTheta T) ≫ i ∧
      d ≫ forgetProperty j (gridCondition 4) = originalMap grid ≫ j ∧
      t ≫ forgetProperty j (gridCondition 4) = originalMap (onGrid T) ≫ j ∧
      OverTarget (toSets T) (ofSets T) c s ∧ OverTarget (toSets T) (ofSets T) d t ∧
      Pair p q ∧ Related (c ≫ p) d ∧ Related (s ≫ p) t ∧
      Related (d ≫ q) c ∧ Related (t ≫ q) s := by
  intro W V
  obtain ⟨c,s,e,k,l⟩ := common_theta T a
  obtain ⟨d,t,m,n,r⟩ := common_grid T b
  obtain ⟨p,q,h⟩ := Wreath.Successive.both_targets l r
  exact ⟨c,s,d,t,p,q,e,k,m,n,l,r,h⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
