module
public import Geometry.RecursiveTargetCompatibility

@[expose] public section

/-! # The rectangular comparison acting on the full subcategories in arbitrary ambient localizations -/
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
variable {Z : SSet.{1}} {j : original (allTheta n) ⟶ Y} {k : original (allComplete n) ⟶ Z}

abbrev thetaTarget (j : original (allTheta n) ⟶ Y) := targetOf j (thetaCondition n)
abbrev completeTarget (k : original (allComplete n) ⟶ Z) := targetOf k (gridCondition n)

abbrev rectangles (n : ℕ) := (Multi.fromTheta n).follow (gridInclusion n)
abbrev extendRect (n : ℕ) := (Multi.toTheta n).follow (thetaInclusion n)

theorem compare_reverse (n : ℕ) : Comparison (Multi.toTheta n) (Multi.fromTheta n) :=
  compared (Strings.both ((reverse_rectangles n).localize_both
    (Multi.complete_laws n) (Sites.laws _) (Multi.complete_ids n) (Sites.identities _)))

theorem rect_image (n : ℕ) : ImageTest (rectangles n) (gridCondition n) :=
  (grid_test n).precompose (Multi.theta_comparison n).categorical.1

theorem ext_image (n : ℕ) : ImageTest (extendRect n) (thetaCondition n) :=
  (theta_test n).precompose (compare_reverse n).categorical.1

/-- The same four factorizations specify both comparison functors. -/
structure Rectangle (j : original (allTheta n) ⟶ Y) (k : original (allComplete n) ⟶ Z) where
  theta : original (Sites.thetaModels n) ⟶ thetaTarget j
  ext : original (Multi.complete n) ⟶ thetaTarget j
  rect : original (Sites.thetaModels n) ⟶ completeTarget k
  grid : original (Multi.complete n) ⟶ completeTarget k
  theta_eq : theta ≫ forgetProperty j (thetaCondition n) = originalMap (thetaInclusion n) ≫ j
  ext_eq : ext ≫ forgetProperty j (thetaCondition n) = originalMap (extendRect n) ≫ j
  rect_eq : rect ≫ forgetProperty k (gridCondition n) = originalMap (rectangles n) ≫ k
  grid_eq : grid ≫ forgetProperty k (gridCondition n) = originalMap (gridInclusion n) ≫ k
  over_theta : OverTarget (Multi.fromTheta n) (Multi.toTheta n) theta ext
  over_grid : OverTarget (Multi.fromTheta n) (Multi.toTheta n) rect grid

theorem rectangle (a : IsLocalization (marked (allTheta n)) j)
    (b : IsLocalization (marked (allComplete n)) k) : Nonempty (Rectangle j k) := by
  obtain ⟨c,⟨u,v⟩,_⟩ := (theta_test n).localizes a
  obtain ⟨e,⟨p,q⟩,_⟩ := (ext_image n).localizes a
  obtain ⟨r,⟨l,h⟩,_⟩ := (rect_image n).localizes b
  obtain ⟨d,⟨s,t⟩,_⟩ := (grid_test n).localizes b
  refine ⟨⟨c,e,r,d,v,q,h,t,⟨u,p,?_,?_⟩,⟨l,s,?_,?_⟩⟩⟩
  · exact common_triangle (A := RelFun.identity _) (I := thetaInclusion n)
      (compare_reverse n) a v q
  · suffices e = originalMap (Multi.toTheta n) ≫ c by rw [this]; exact Related.refl _
    apply (cancel_mono (forgetProperty j (thetaCondition n))).mp
    rw [q,Category.assoc,v]
    rfl
  · suffices r = originalMap (Multi.fromTheta n) ≫ d by rw [this]; exact Related.refl _
    apply (cancel_mono (forgetProperty k (gridCondition n))).mp
    rw [h,Category.assoc,t]
    rfl
  exact common_triangle (A := RelFun.identity _) (I := gridInclusion n)
    (Multi.theta_comparison n) b t h

end
end WeakUnits.Geometry.Localization.Recursive
