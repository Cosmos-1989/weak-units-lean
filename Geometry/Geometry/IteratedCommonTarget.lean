module
public import Geometry.RecursiveGridTargets
public import Geometry.CorollaryOverGrid

@[expose] public section

/-! # Corollary 15.2 for the two recursive categories over one full subquasicategory -/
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
abbrev strictToT := Multi.Iteration.Iterated.Comparison.forward
abbrev tToStrict := Multi.Iteration.Iterated.Comparison.backward
variable (T : Level 4) {u : original (allComplete 4) ⟶ Y}

/-- The two localizations use the same target and the same inclusion.
They restrict to the specified nerves of the strict and iterated realizations. -/
theorem common (h : IsLocalization (marked (allComplete 4)) u) :
    ∃ (c : original (Enrichment.relative 3) ⟶ gridTarget u)
      (t : original T.relative ⟶ gridTarget u),
      c ≫ forgetProperty u (gridCondition 4) = originalMap enrichedGrid ≫ u ∧
      t ≫ forgetProperty u (gridCondition 4) = originalMap (iteratedGrid T) ≫ u ∧
      OverTarget (strictToT T) (tToStrict T) c t := by
  obtain ⟨c,⟨a,v⟩,_⟩ := realizes_grid.localizes h
  obtain ⟨t,⟨b,w⟩,_⟩ := (iterated_image T).localizes h
  refine ⟨c,t,v,w,a,b,?_,?_⟩
  · exact common_triangle (A := grid) (I := gridInclusion 4) T.comparison h v w
  exact common_triangle (A := T.realize) (I := gridInclusion 4) compare_grid h w v

theorem corollary_15_2_full_image (h : IsLocalization (marked (allComplete 4)) u) :
    let A := stages 4
    Independent (strictToT A) (tToStrict A) ∧ Categories.Pair (strictToT A) (tToStrict A) ∧
    ∃ (c : original (Enrichment.relative 3) ⟶ gridTarget u)
      (t : original A.relative ⟶ gridTarget u), OverTarget (strictToT A) (tToStrict A) c t := by
  obtain ⟨c,t,_,_,e⟩ := common (stages 4) h
  exact ⟨e.independent,(Multi.Iteration.Iterated.corollary_15_2).2.2.1,c,t,e⟩

end
end WeakUnits.Geometry.Localization.Recursive
