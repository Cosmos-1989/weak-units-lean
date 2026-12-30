module
public import Geometry.RectangularRestrictions

@[expose] public section

/-! # Characterization of the comparison by rectangular restriction and extension -/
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
include K R

theorem forward_iff {r : W j ⟶ gridTarget k} :
    Related (R.theta ≫ r) R.rect ↔ Related (K.strictTheta ≫ r) K.strictGrid := by
  let _ := K.grid.left.target
  refine ⟨K.restrict_forward R,fun h => ?_⟩
  obtain ⟨p,_,e⟩ := target_equivalence R.over_theta.left R.over_grid.left
  have c : Related r p := K.theta.left.uniqueness (h.trans (K.restrict_forward R e).symm)
  exact (Joyal.related_pre c R.theta).trans e

theorem backward_iff {s : gridTarget k ⟶ W j} :
    Related (R.grid ≫ s) R.ext ↔ Related (K.stagesGrid ≫ s) K.stagesTheta := by
  let _ := K.theta.right.target
  refine ⟨K.restrict_backward R,fun h => ?_⟩
  obtain ⟨p,_,e⟩ := target_equivalence R.over_grid.right R.over_theta.right
  have c : Related s p := K.grid.right.uniqueness (h.trans (K.restrict_backward R e).symm)
  exact (Joyal.related_pre c R.grid).trans e

/-- Restriction and extension determine the simultaneous comparison. Each
of the two commutation relations on the recursive sources suffices to
recover the corresponding map up to natural equivalence. -/
theorem by_rectangles :
    ∃ (r : W j ⟶ gridTarget k) (s : gridTarget k ⟶ W j), Pair r s ∧
      Related (R.theta ≫ r) R.rect ∧ Related (R.grid ≫ s) R.ext ∧
      Related (K.strictTheta ≫ r) K.strictGrid ∧ Related (K.stagesTheta ≫ r) K.stagesGrid ∧
      Related (K.strictGrid ≫ s) K.strictTheta ∧ Related (K.stagesGrid ≫ s) K.stagesTheta := by
  obtain ⟨r,s,e,l,h,u,v⟩ := K.equivalence
  exact ⟨r,s,e,(K.forward_iff R).mpr l,(K.backward_iff R).mpr v,l,h,u,v⟩

end Compatible

end
end WeakUnits.Geometry.Localization.Recursive
