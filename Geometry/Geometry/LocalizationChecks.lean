module
public import Geometry.LocalizationClaims

@[expose] public section

/-! # Comparison with the localization statements of §§1, 13 and 15 -/
namespace WeakUnits.Paper
open Geometry Geometry.Localization
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Localization.Wreath
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Multi WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open Geometry.Localization.RecursiveSource
open Geometry.Multi.Iteration.Iterated (stages)
open Geometry.DiagramCriterion (twoSided_iff localizes_iff)
noncomputable section

theorem check_1_2 : item_1_2 := by
  refine ⟨Positive.strict_agreement, original_square,
    isLocalization _, isLocalization _, pair.source, pair.target,
    (twoSided_iff _ _).mpr pair.toInverses, ?_⟩
  intro Y j hj
  exact ⟨image.presentation.localizes hj, image.presentation.recognizes hj⟩

theorem check_13_1 : item_13_1 := by
  obtain ⟨H, p, q, hp, hq, _⟩ := lemma_13_1
  exact ⟨back, H, p, q, hp, hq⟩

theorem check_15_1 : item_15_1 := by
  intro n
  let T := stages n
  have e := T.equivalence_on_image
  exact ⟨T.factorization, T.detects_completion, T.detects_components,
    isLocalization _, isLocalization _, e.source, e.target,
    (twoSided_iff _ _).mpr e.toInverses, T.commutes, Multi.Global.grid_membership n⟩

theorem check_15_2 : item_15_2 := by
  obtain ⟨⟨_, h, k, e⟩, r⟩ := DiagramCriterion.corollary_15_2
  exact ⟨r, (localizes_iff.mpr ⟨h, k⟩).1, e⟩

end
end WeakUnits.Paper
