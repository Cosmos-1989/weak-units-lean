module
public import Geometry.CommonLocalizationMaps

@[expose] public section

/-! # Agreement of both localization maps under the comparison of complete models -/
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
variable (T : Level 4) {j : original (allTheta 4) ⟶ Y}
open SimplicialHo (Pair Related)
variable {Z : SSet.{1}} {k : original (allComplete 4) ⟶ Z}

structure Compatible (j : original (allTheta 4) ⟶ Y) (k : original (allComplete 4) ⟶ Z)
    (T : Level 4) where
  strictTheta : original (Enrichment.relative 3) ⟶ W j
  stagesTheta : original T.relative ⟶ W j
  strictGrid : original (Enrichment.relative 3) ⟶ gridTarget k
  stagesGrid : original T.relative ⟶ gridTarget k
  strict_theta : strictTheta ≫ forgetProperty j (thetaCondition 4) = originalMap ambient ≫ j
  stages_theta : stagesTheta ≫ forgetProperty j (thetaCondition 4) = originalMap (iteratedTheta T) ≫ j
  strict_grid : strictGrid ≫ forgetProperty k (gridCondition 4) = originalMap enrichedGrid ≫ k
  stages_grid : stagesGrid ≫ forgetProperty k (gridCondition 4) = originalMap (iteratedGrid T) ≫ k
  theta : OverTarget (strictToT T) (tToStrict T) strictTheta stagesTheta
  grid : OverTarget (strictToT T) (tToStrict T) strictGrid stagesGrid

theorem compatible_presentations (a : IsLocalization (marked (allTheta 4)) j)
    (b : IsLocalization (marked (allComplete 4)) k) :
    Nonempty (Compatible j k T) := by
  obtain ⟨f,g,e,h,d⟩ := over_theta T a
  obtain ⟨r,s,u,v,w⟩ := common T b
  exact ⟨⟨f,g,r,s,e,h,u,v,d,w⟩⟩

namespace Compatible
variable {T : Level 4} (K : Compatible j k T)

theorem equivalence :
    ∃ (r : W j ⟶ gridTarget k) (s : gridTarget k ⟶ W j), Pair r s ∧
      Related (K.strictTheta ≫ r) K.strictGrid ∧ Related (K.stagesTheta ≫ r) K.stagesGrid ∧
      Related (K.strictGrid ≫ s) K.strictTheta ∧ Related (K.stagesGrid ≫ s) K.stagesTheta :=
  K.theta.compare K.grid

theorem unique {r s : W j ⟶ gridTarget k}
    (a : Related (K.strictTheta ≫ r) K.strictGrid)
    (b : Related (K.stagesTheta ≫ s) K.stagesGrid) :
    Related r s :=
  K.theta.unique_up_to_equivalence K.grid a b

end Compatible

end
end WeakUnits.Geometry.Localization.Recursive
