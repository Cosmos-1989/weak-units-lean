module
public import Geometry.IteratedThetaTarget

@[expose] public section

/-! # Both triangles of the corollary over the actual target of Theorem 1.2 -/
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

abbrev W (j : original (allTheta 4) ⟶ Y) := targetOf j (thetaCondition 4)

theorem over_theta (h : IsLocalization (marked (allTheta 4)) j) :
    ∃ (c : original (Enrichment.relative 3) ⟶ W j)
      (t : original T.relative ⟶ W j),
      c ≫ forgetProperty j (thetaCondition 4) = originalMap ambient ≫ j ∧
      t ≫ forgetProperty j (thetaCondition 4) = originalMap (iteratedTheta T) ≫ j ∧
      OverTarget (strictToT T) (tToStrict T) c t := by
  obtain ⟨c,⟨a,v⟩,_⟩ := theorem_1_2_full_image.localizes h
  obtain ⟨t,⟨b,w⟩,_⟩ := (iterated_theta T).localizes h
  refine ⟨c,t,v,w,a,b,?_,?_⟩
  · exact common_triangle (A := enrichedReal) (I := thetaInclusion 4)
      (iterated_comparison T) h v w
  exact common_triangle (A := toTheta T) (I := thetaInclusion 4)
    comparison_on_models h w v

theorem recognize (h : IsLocalization (marked (allTheta 4)) j)
    (A : Base (allTheta 4)) :
    RepresentsProperty j (thetaCondition 4)
      (j.app _ (CategoryTheory.nerveEquiv.symm A)) ↔ Sites.Truncated A.val.obj :=
  theorem_1_2_full_image.recognizes h A

theorem compare_on_theta (h : IsLocalization (marked (allTheta 4)) j) :
    Independent (strictToT (stages 4)) (tToStrict (stages 4)) := by
  obtain ⟨_,_,_,_,e⟩ := over_theta (stages 4) h
  exact e.independent

end
end WeakUnits.Geometry.Localization.Recursive
