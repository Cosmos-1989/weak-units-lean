module
public import WeakUnits.SuccessiveLocalization
public import WeakUnits.RecursiveAssignments

@[expose] public section

/-! # Detect strict enriched functors and composition by their positive labels after realization -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan Tamsamani Transfer
open Ordinary (Relative RelFun)
open Cells.Native.Globular (Display recursive)
open Realization (Pointwise)
noncomputable section
variable {n : Nat} {A B C : Category n}
open MG.Edges (Assignment Prescribes)
variable {P : presentations n}
abbrev Assigned (P : presentations n) :=
  Assignment (relative n) (truncated (n+1)).source (value P)
variable (M : Assigned P)

abbrev entry (F : Functor A B) : Transform (P A).obj (P B).obj :=
  M.map (a := A) (b := B) F

def ByLabels :=
  ∀ {A B : Category n} (F : Functor A B),
    (Display.labels (built A) (P B)).cls ((P A).selected (P B) (entry M F)) =
      (Display.labels (built A) (P B)).cls ((P B).specified (onFunctor F))

variable {M}
theorem ByLabels.commutes (h : ByLabels M) (F : Functor A B) :
    (P A).Represents (P B) (onFunctor F) (entry M F) :=
  ((P A).represents_iff (P B) _ _).mpr (h F)

theorem ByLabels.detect (h : ByLabels M) (F : Functor A B) :
    Pointwise (entry M F) ↔ F.DK :=
  ((P A).detects (P B) (h.commutes F)).trans (detects F)

theorem ByLabels.compose (h : ByLabels M) (F : Functor A B) (G : Functor B C) :
    Related (entry M (F.seq G)) ((entry M F).thenMap (entry M G)) := by
  refine (P A).unique (P C) (h.commutes (F.seq G)) ?_
  rw [maps_seq]
  exact (P A).compose (P B) (P C) (h.commutes F) (h.commutes G)

theorem ByLabels.agrees {M' : Assigned P} (h : ByLabels M) (k : ByLabels M') (F : Functor A B) :
    Related (entry M F) (entry M' F) :=
  (P A).unique (P B) (h.commutes F) (k.commutes F)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
