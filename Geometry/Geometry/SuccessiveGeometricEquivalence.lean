module
public import Geometry.SuccessiveHomSpaces

@[expose] public section

/-! # Induced isomorphisms on every homotopy group and the values on all constant simplices -/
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
abbrev source (A B : Input n) := Large.nerve (MG.maps (enrichedIds n) A B)

def compareMap (A B : Input n) :
    source A B ⟶ Enrichment.complex (value P A) (value P B) :=
  Large.induced ((hom M h A B).comp (TupleFrame.enter _))

theorem detected {P : presentations 3} (M : Assigned P) (h : ByLabels M) (A B : Input 3) :
    Detected (compareMap M h A B) := by
  have j : Invertible (TupleFrame.enter (actual P A B)) :=
    ⟨TupleFrame.leave _,.refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect ((invertible M h A B).comp j)

theorem strict_value (F : Strict A B) :
    ((compareMap M h A B).app (op ⦋0⦌) (point (enrichedIds n) (a := A) (b := B) F)).down =
      (entry M F).plain :=
  Comparison.point (Theory.truncated (n+1)) (Enrichment.presents (Theory.truncated (n+1)))
    (exactLift M h) M (prescribes M h) (x := A) (y := B) F

theorem all_parameters (F : Strict A B) (k : ℕ) :
    ((compareMap M h A B).app (op ⦋k⦌)
      ((MG.localizedPoints (enrichedIds n) A B).app (p := ()) (k := k) F)).down =
      Theta.Positive.Parameters.const (Pasting.simplex k) (entry M F) :=
  Comparison.all_parameters (Theory.truncated (n+1)) (Enrichment.presents (Theory.truncated (n+1)))
    (exactLift M h) M (prescribes M h) (x := A) (y := B) F k

end
end WeakUnits.Geometry.Localization.VertexTracks.Successive
