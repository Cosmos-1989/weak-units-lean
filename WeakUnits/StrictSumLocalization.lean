module
public import WeakUnits.StrictSourceSums
public import WeakUnits.StrictProductLocalization

@[expose] public section

/-! # Mapping out of strict sums in the infinity-categorical localization -/
namespace WeakUnits.Cells.Native.Union.Real
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Recognition (LabelSquare Covers)
open Pasting (Partition)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open WeakUnits.Cells.Native.Globular (Model)
noncomputable section
variable {I : Type} {n : Nat}
variable (F : I → Model n)
open WeakUnits.Cells.Native.Globular (Arrow)
open Tower.Tensor (original)
variable {Y : Model n} (u : ∀ i, Arrow (F i) Y)

open Rezk.Kan (Invertible)
open Rezk.Kan.Enriched (via)
open Rezk.Kan.Enriched.ViaModels (cocone testCocone sum_test)
open Pasting (HEquiv)
open Rect.Multi (truncated)

theorem maps_out (Y : Model n) :
    Invertible (cocone (A := Globular.source n) (M := (truncated n).contains)
      (X := obj F) (I := I) (Globular.realization n) (R := F) (inc F) Y) := by
  have w := (Entire.into_equiv (pointwise F)
    (Y.val.complete PUnit.unit).fibrant.injective).comp
    (HEquiv.of_iso (Assembly.fullMaps (part F) (Y.val.real PUnit.unit)))
  exact Rezk.Kan.Basis.hom_equiv w

theorem localized (F : I → Model 4) (Y : Model 4)
    (p : Rezk.Kan.MG.Presents (via (truncated 4).contains)) :
    Invertible (testCocone (A := Globular.source 4) (X := obj F) (I := I)
      (Globular.identities 4) (R := F) (inc F) Y) :=
  (sum_test (M := (truncated 4).contains) (A := Globular.source 4) (F := Globular.realization 4)
    (h := Globular.identities 4) (X := obj F) (R := F)
    (Theory.truncated 4) (Rezk.Kan.MG.globular_ids 4) p
    Globular.theta_inverses.infinity (inc F) Y).mpr (maps_out F Y)

end
end WeakUnits.Cells.Native.Union.Real
