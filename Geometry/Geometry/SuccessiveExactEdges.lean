module
public import Geometry.SuccessiveImageCriterion
public import Geometry.SelectedRecursiveTheorem

@[expose] public section

/-! # The localized functor with all recursively realized edges fixed on the enriched source -/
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
open Cells.Native.Enrichment.Reconstruction.Successive renaming equivalence → successiveEquivalence
variable (M : Assigned P) (h : ByLabels M)

theorem exact_image (F : Strict A B) :
    (exactLift M h).image (a := A) (b := B) F =
      point (MG.globular_ids (n+1)) (a := value P A) (b := value P B) (entry M F) :=
  prescribes M h (a := A) (b := B) F

theorem on_arrow (F : Strict A B) :
    (exactLift M h).sent.app (p := MG.edge) (k := 0)
      ((MG.localize (enrichedIds n)).app (p := MG.edge) (k := 0)
        (MG.segment (A := Cells.Native.Enrichment.relative n) (a := A) (b := B) F)) =
      (MG.localize (MG.globular_ids (n+1))).app (p := MG.edge) (k := 0)
        (MG.segment (A := (truncated (n+1)).source)
          (a := value P A) (b := value P B) (entry M F)) :=
  congrArg Subtype.val (exact_image M h F)

abbrev realized (n : ℕ) :=
  exactLift (preferred (successive n)) (preferred_labels (successive n))

/-- The object used in representation is the value of this same localized map. -/
theorem selected_vertex {X : Sites.Full (Theta.theta 4)}
    (c : Sites.Complete X) (t : Sites.Truncated X) :
    let A := Sites.Skeleton.Selection.Recursive.data c t
    let Y := Sites.Skeleton.Selection.Recursive.display c t
    (realized 3).sent.app (MG.objectOf (enrichedIds 3) A) =
      MG.objectOf (MG.globular_ids 4) ⟨Y.obj,Y.truncated_obj⟩ :=
  (realized 3).on_objects _

theorem theorem_1_2 {P : presentations 3} (M : Assigned P) (h : ByLabels M) :
    let T := exactLift M h
    Invertible T.sent ∧ MG.DK T.sent ∧ Prescribes T M ∧
      (∀ A : Input 3, T.sent.app (MG.objectOf (enrichedIds 3) A) =
        MG.objectOf (MG.globular_ids 4) (value P A)) ∧
      (∀ {A B : Input 3} (F : Strict A B), Theta.Positive.Realization.Pointwise (entry M F) ↔ F.DK) ∧
      ∀ {m : ℕ} (x : Fin (m+1) → Input 3), Invertible (T.strings x) ∧
        ∀ T' : Lift P, Homotopic (T.strings x) (T'.strings x) := by
  intro T
  exact ⟨T.invertible successiveEquivalence,T.dk successiveEquivalence,prescribes M h,T.on_objects,
    fun F => h.detect F,fun x => ⟨T.tuple_test successiveEquivalence x,fun T' => T.independent T' x⟩⟩

end
end WeakUnits.Geometry.Localization.VertexTracks.Successive
