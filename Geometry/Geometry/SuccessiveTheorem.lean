module
public import Geometry.SuccessiveDiscreteEquivalence

@[expose] public section

/-! # Theorem 1.2 for the successive realization with its mapping spaces and strict values -/
namespace WeakUnits.Geometry.Localization.VertexTracks.Successive
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open MG.Edges (Admissible Prescribes)
open Cells.Native.Enrichment renaming Category → Input, Functor → Strict
open Cells.Native.Enrichment.Reconstruction (onFunctor built)
open Cells.Native.Enrichment.Reconstruction renaming identities → enrichedIds
open Cells.Native.Enrichment.Reconstruction.Successive (presentations successive
  value Lift lift Assigned entry ByLabels preferred preferred_labels)
open Cells.Native.Globular (Display)
open Theta.Positive (Related Theory)
open Theta.Positive.Rect.Multi (truncated)
variable {n : ℕ} {A B C : Input n} {P : presentations n}
open Bisimplicial.SegalFibre (Detected)
open Cells.Native.Enrichment.Reconstruction.Successive renaming equivalence → successiveEquivalence
open MG.Edges
variable (M : Assigned P) (h : ByLabels M)
namespace Complete

theorem theorem_1_2 :
    let P := successive 3
    let M := preferred P
    let t : ByLabels M := preferred_labels P
    let T := realized 3
    Invertible T.sent ∧ MG.DK T.sent ∧ Prescribes T M ∧
      (∀ A : Input 3, T.sent.app (MG.objectOf (enrichedIds 3) A) =
        MG.objectOf (MG.globular_ids 4) (value P A)) ∧
      (∀ {m : ℕ} (x : Fin (m+1) → Input 3), Detected (Large.induced (T.strings x))) ∧
      ∀ A B : Input 3, Detected (compareMap M t A B) ∧
        (∀ F : Strict A B, (Theta.Positive.Realization.Pointwise (entry M F) ↔ F.DK) ∧
          ∀ k : ℕ, ((compareMap M t A B).app (op ⦋k⦌)
            ((MG.localizedPoints (enrichedIds 3) A B).app (p := ()) (k := k) F)).down =
            Theta.Positive.Parameters.const (Pasting.simplex k) (entry M F)) ∧
        ∀ C : Input 3,
          Homotopic ((Comparison.compose (enrichedIds 3) A B C).comp (hom M t A C))
            ((prodMap (hom M t A B) (hom M t B C)).comp
              (Enriched.multiply (value P A) (value P B) (value P C))) := by
  intro P M t T
  exact ⟨T.invertible successiveEquivalence,T.dk successiveEquivalence,prescribes M t,
    T.on_objects,fun x => Bisimplicial.SegalFibre.detect (T.tuple_test successiveEquivalence x),
    fun A B => ⟨detected M t A B,fun F => ⟨t.detect F,all_parameters M t F⟩,composition M t A B⟩⟩

end Complete

end
end WeakUnits.Geometry.Localization.VertexTracks.Successive
