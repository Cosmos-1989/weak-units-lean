module
public import Geometry.RectangularUnits

@[expose] public section

/-! # Strict identification of the four units after precomposition -/
namespace WeakUnits.Geometry.Localization.Recursive
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global WeakUnits.Geometry.Sites.Presented
open scoped WeakUnits.Geometry.RecursiveEnrichment
open Sites.Presented (allTheta thetaInclusion thetaImage weakTheta truncateTheta)
open Multi.Global (allComplete gridInclusion gridImage weakGrid truncateGrid)
open Sites.Diagrams.Free.Enriched (reconstruct exact_enriched grid gridBack grid_inverses)
open Sites.PrescribedFillers.Tower.Enriched (comparison_on_models)
open Joyal.Marked (IsLocalization)
open Joyal.Image (into incl)
variable {Y : SSet.{1}}
open Multi.Iteration.Iterated (Level stages)
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
variable {n : ℕ}
open SimplicialHo (Pair Related)
variable {Z : SSet.{1}} {j : original (allTheta 4) ⟶ Y} {k : original (allComplete 4) ⟶ Z}
namespace Compatible
variable {T : Level 4} (K : Compatible j k T) (R : Rectangle j k)

theorem restrict_theta : originalMap enrichedReal ≫ R.theta = K.strictTheta := by
  apply (cancel_mono (forgetProperty j (thetaCondition 4))).mp
  rw [Category.assoc,R.theta_eq,K.strict_theta]
  rfl

theorem restrict_rect : originalMap enrichedReal ≫ R.rect = K.strictGrid := by
  apply (cancel_mono (forgetProperty k (gridCondition 4))).mp
  rw [Category.assoc,R.rect_eq,K.strict_grid]
  rfl

theorem restrict_ext : originalMap T.realize ≫ R.ext = K.stagesTheta := by
  apply (cancel_mono (forgetProperty j (thetaCondition 4))).mp
  rw [Category.assoc,R.ext_eq,K.stages_theta]
  rfl

theorem restrict_grid : originalMap T.realize ≫ R.grid = K.stagesGrid := by
  apply (cancel_mono (forgetProperty k (gridCondition 4))).mp
  rw [Category.assoc,R.grid_eq,K.stages_grid]
  rfl

theorem restrict_forward {r : W j ⟶ gridTarget k}
    (h : Related (R.theta ≫ r) R.rect) : Related (K.strictTheta ≫ r) K.strictGrid := by
  rw [← K.restrict_theta R,← K.restrict_rect R,Category.assoc]
  exact Joyal.related_pre h (originalMap enrichedReal)

theorem restrict_backward {s : gridTarget k ⟶ W j}
    (h : Related (R.grid ≫ s) R.ext) : Related (K.stagesGrid ≫ s) K.stagesTheta := by
  rw [← K.restrict_grid R,← K.restrict_ext R,Category.assoc]
  exact Joyal.related_pre h (originalMap T.realize)

end Compatible

end
end WeakUnits.Geometry.Localization.Recursive
