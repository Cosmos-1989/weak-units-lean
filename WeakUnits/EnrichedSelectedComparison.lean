module
public import WeakUnits.EnrichedStageLaws
public import WeakUnits.EnrichedAssemblyUnit
public import WeakUnits.RecursiveRepresentatives

@[expose] public section

/-! # Realize the enrichment of the selected four-dimensional cell system by successive unitalization -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Rewriting.Construction (Representative)
open Cells.Native.Globular (Model Arrow Display selected recursive)
open Realization (Pointwise)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Theta.Direct (Interval)
open Extraction (enriched)
noncomputable section
variable {X : Pre (theta 4)} (c : CompleteSegal X) (t : Top X)
abbrev strict := selected c t
abbrev input := enriched (strict c t)
abbrev rebuilt := built (input c t)
abbrev stages := recursive (rebuilt c t)

theorem into_weak : Pointwise (into (strict c t)).send :=
  (into (strict c t)).criterion.mpr (dk_iso _ _ (into_out _) (out_into _))

theorem out_weak : Pointwise (out (strict c t)).send :=
  (out (strict c t)).criterion.mpr (dk_iso _ _ (out_into _) (into_out _))

def extend (f : Transform ((strict c t).val.real .unit) X) :=
  (out (strict c t)).send.thenMap f

theorem restrict (f : Transform ((strict c t).val.real .unit) X) :
    (into (strict c t)).send.thenMap (extend c t f) = f := by
  unfold extend
  rw [← rearrange,← Globular.Arrow.compose,into_out,Globular.Arrow.identity]
  rfl

theorem comparison (f : Transform ((strict c t).val.real .unit) X) (h : Pointwise f) :
    Pointwise (extend c t f) :=
  fun a => (out_weak c t a).comp (h a)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction.Selection
