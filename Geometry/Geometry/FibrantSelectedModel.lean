module
public import Geometry.PrescribedRepresentation
public import Geometry.EnrichedModelRepresentation

@[expose] public section

/-! # The prescribed representative in the model category of truncated complete theta spaces -/
namespace WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
open CategoryTheory HomotopicalAlgebra Cells.Native
open MarkedCompletion
open WeakUnits.Geometry.RecursiveEnrichment.Realization (image)
open WeakUnits.Geometry.Localization.ByCylinders.Model (P Space)
noncomputable section
local instance : ModelCategory Space := Recognition.model P
variable {X : Space} (h : IsFibrant X)

abbrev model := (Localization.ByCylinders.Model.objects _).mp h
abbrev selectedInput := data (model h).1 (model h).2

theorem weak_iff (f : image (selectedInput h) ⟶ X) :
    WeakEquivalence f ↔
      RecognitionTest.ExactCells (Enrichment.Reconstruction.built (selectedInput h)).val
        (Enriched.transported (selectedInput h) f) :=
  (Recognition.on_fibrants P f
    (RecursiveEnrichment.Realization.values (selectedInput h)) h).trans
      (Enriched.exact_iff (model h).1 (model h).2 f).symm

theorem fibrant_selection :
    let c := (model h).1
    let t := (model h).2
    PrescribedRealization c t ∧
    (∃ f : image (selectedInput h) ⟶ X, Matching c t f) ∧
    ∀ f : image (selectedInput h) ⟶ X, Matching c t f → WeakEquivalence f ∧
      ∃ g : X ⟶ image (selectedInput h), WeakEquivalence g ∧ Inverse f g := by
  let c := (model h).1
  let t := (model h).2
  obtain ⟨f,e,_⟩ := selected_map c t
  refine ⟨prescribed_realization c t,⟨f,e⟩,fun u k => ?_⟩
  obtain ⟨_,w,g,v,z⟩ := every_map c t k
  exact ⟨(weak_iff h u).mpr w,g,(Recognition.on_fibrants P g h
    (RecursiveEnrichment.Realization.values (selectedInput h))).mpr v,z⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
