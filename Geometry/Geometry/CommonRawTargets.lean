module
public import Geometry.RawModelTriangles
public import Geometry.TwoPresentations

@[expose] public section

/-! # The two full targets in the localizations of all presheaves -/
namespace WeakUnits.Geometry.Localization.GridCriterion
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta.Positive.Rect (product)
open Ordinary (Relative RelFun)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global WeakUnits.Geometry.Sites.Presented
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Sites.Presented (fibrantDiagrams)
open Sites.RezkTests (Grid grid_iff)
open Multi.Iteration.Iterated (Level stages)
open Multi.Global (allDiagrams includeAll indexed truncatedGrid)
noncomputable section
variable {n : ℕ}
open scoped WeakUnits.Geometry.Localization.RecursiveSource
open RecursiveSource (send concrete toSets ofSets ambient)
open Cells.DefinitionSeven (source toCellular)
open Wreath (standard)
open Wreath.Successive (forward_triangle backward_triangle across_theta back_theta same_image both_targets)
open RecursiveSource.Unrestricted (Raw)
open Sites.Presented (topTheta completeTheta)
open Joyal.Marked (IsLocalization)
open SimplicialHo (Pair Related)
variable (T : Level 4)
abbrev thetaImage := RecursiveSource.Unrestricted.property 3

/-- Work in any two localizations of the full presheaf categories at
objectwise weak equivalences. Identify the two full subcategories, with
the same maps out of both original nerves on either side. -/
theorem simultaneous {X Y : SSet.{1}} {i : original (Raw 4) ⟶ X}
    {j : original (allDiagrams 4) ⟶ Y}
    (a : IsLocalization (marked (Raw 4)) i)
    (b : IsLocalization (marked (allDiagrams 4)) j) :
    let W := targetOf i thetaImage
    let V := targetOf j (property 4)
    ∃ (c : original source ⟶ W) (s : original T.relative ⟶ W)
      (d : original source ⟶ V) (t : original T.relative ⟶ V)
      (p : W ⟶ V) (q : V ⟶ W),
      c ≫ forgetProperty i thetaImage = originalMap RecursiveSource.Unrestricted.realize ≫ i ∧
      s ≫ forgetProperty i thetaImage = originalMap (onTheta T) ≫ i ∧
      d ≫ forgetProperty j (property 4) = originalMap fromStrict ≫ j ∧
      t ≫ forgetProperty j (property 4) = originalMap (fromSets T) ≫ j ∧
      OverTarget (toSets T) (ofSets T) c s ∧ OverTarget (toSets T) (ofSets T) d t ∧
      Pair p q ∧ Related (c ≫ p) d ∧ Related (s ≫ p) t ∧
      Related (d ≫ q) c ∧ Related (t ≫ q) s := by
  intro W V
  obtain ⟨c,s,e,k,l⟩ := common_from_changes
    RecursiveSource.Unrestricted.theorem_1_2 (recursive_image T) (to_theta T) (from_theta T) a
  obtain ⟨d,t,m,n,r⟩ := common_from_changes from_strict.presentation (from_sets T).presentation
    (to_grid T) (from_grid T) b
  obtain ⟨p,q,h⟩ := both_targets l r
  exact ⟨c,s,d,t,p,q,e,k,m,n,l,r,h⟩

end
end WeakUnits.Geometry.Localization.GridCriterion
