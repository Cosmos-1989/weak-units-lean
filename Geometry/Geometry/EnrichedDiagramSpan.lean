module
public import Geometry.EnrichedDiagramTests

@[expose] public section

/-! # Lemma 12.1 and Proposition 12.3 for the pure restriction of the enriched realization input -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Categories (Base weak)
open Ordinary (RelFun Relative)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse built onFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open scoped WeakUnits.Geometry.RecursiveEnrichment
open WeakUnits.Geometry.Localization (ExactMarks exact_marks saturated_strict)
open Ordinary.Relative (Saturated)
variable (A : Fin 2 → J ⥤ Enriched 3) (p : ∀ j, A j ⋙ pure ⟶ T)

abbrev Paths := All (fun j => A j ⋙ raw) (fun j => as_map (A j) (p j))

theorem simultaneous (h : PositiveFibrant T)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (T.obj x))
    (c : ∀ j, Tested (A j) h (p j) (u j)) :
    Paths A p ∧ Span A := by
  have k (j) : Compares h (as_map (A j) (p j)) (u 0) :=
    (compares_iff h _ (u 0)).mpr ((compares_iff h _ (u j)).mp (c j))
  exact ⟨Free.lemma_12_1 _ _ h (u 0) k, span_iff.mpr (restore_span
    (Diagrams.proposition_12_3 _ _ h (u 0) k))⟩

theorem of_components (h : PositiveFibrant T) (u : ∀ x, ObjectPresentation (T.obj x))
    (k : ∀ j x, Theta.Indexed.ComponentComparison
      ((naturalLabels (A j ⋙ raw) T (as_map (A j) (p j))).mark x)) :
    Paths A p ∧ Span A :=
  simultaneous A p h (fun _ => u) (fun j => (compares_iff h _ u).mpr (k j))

theorem common (D : J ⥤ ThetaModels) (p : ∀ j, A j ⋙ pure ⟶ commonTarget D)
    (c : ∀ j, Tested (A j) (target_injective D) (p j) (commonModel D)) :
    Paths A p ∧ Span A :=
  simultaneous A p (target_injective D) (fun _ => commonModel D) c

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
