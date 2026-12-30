module
public import Geometry.PrescribedArrowLabels
public import WeakUnits.SuccessiveRestriction

@[expose] public section

/-! # Recognizing localized images on the original enriched source by their positive labels -/
namespace WeakUnits.Geometry.Localization.VertexTracks.Successive
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open MG.Edges (Admissible Prescribes)
open Cells.Native.Enrichment renaming Category → Input, Functor → Strict
open Cells.Native.Enrichment.Reconstruction (onFunctor built identities)
open Cells.Native.Enrichment.Reconstruction.Successive (presentations successive
  value Lift lift Assigned entry ByLabels preferred preferred_labels)
open Cells.Native.Globular (Display)
open Theta.Positive (Related Theory)
open Theta.Positive.Rect.Multi (truncated)
variable {n : ℕ} {A B C : Input n} {P : presentations n}
variable (T : Lift P) (F : Strict A B)

def image (u : Theta.Transform (P A).obj (P B).obj) :=
  represents T (a := A) (b := B) F u

theorem represents_iff (u : Theta.Transform (P A).obj (P B).obj) :
    image T F u ↔ (P A).Represents (P B) (onFunctor F) u :=
  (image_iff T (a := A) (b := B) F u).trans
    (classes (Theory.truncated (n+1))
      (A := (Cells.Native.Enrichment.Reconstruction.Successive.realization n).obj A) (B := value P B)
      ((P A).compare.thenMap u) ((onFunctor F).send.thenMap (P B).compare))

theorem labels (u : Theta.Transform (P A).obj (P B).obj) :
    image T F u ↔ (Display.labels (built A) (P B)).cls ((P A).selected (P B) u) =
      (Display.labels (built A) (P B)).cls ((P B).specified (onFunctor F)) :=
  (represents_iff T F u).trans ((P A).represents_iff (P B) (onFunctor F) u)

variable (M : Assigned P)

theorem test : Admissible T M ↔ ByLabels M := by
  constructor
  · intro h A B f
    exact (labels T f (entry M f)).mp (h (a := A) (b := B) f)
  intro h A B f
  exact (labels T (A := A) (B := B) f (entry M (A := A) (B := B) f)).mpr (h f)

theorem criterion : (∃ T : Lift P, Prescribes T M) ↔ ByLabels M :=
  (MG.Edges.criterion (lift P) M).trans (test (lift P) M)

def exactLift (h : ByLabels M) : Lift P := ((criterion M).mpr h).choose

theorem prescribes (h : ByLabels M) : Prescribes (exactLift M h) M :=
  ((criterion M).mpr h).choose_spec

end
end WeakUnits.Geometry.Localization.VertexTracks.Successive
