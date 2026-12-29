module
public import Geometry.EnrichedPresentation
public import WeakUnits.ChosenComparisonTheorem

@[expose] public section

/-! # The localization test directly on the nerve of the actual mapping complexes -/
namespace WeakUnits.Geometry.Localization.Recursive
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (truncated)
open Cells.Native.Globular
open Cells.Native.Globular.Replacement.Chosen
variable {n : ℕ} {Z : Tamsamani.Space.{1} 1}

abbrev spaceOfModels (n : ℕ) := Enrichment.completion (truncated n).contains

variable (R : Choice n)

theorem accepts (Z : Tamsamani.Space.{1} 1) (d : CSS.Complete Z) :
    Lands (MG.selected (dk R) Z) (restrict (value R) Z) := by
  intro p k t x w v
  let U := Enriched.strings (truncated n).contains
  let j : Tamsamani.Hom U (Rezk.Kan.prod U (Rezk.Kan.simplex MG.obj k)) :=
    ⟨fun y => (y,Tamsamani.Op.drop _,(Tamsamani.Delta.drop _).comp (Tamsamani.Delta.point v)),
      fun _ _ _ => rfl⟩
  exact Enrichment.weak (Theory.truncated n) d (j.comp t) _ ((reflects R x).mpr w)

theorem mapping_test (c : Invertible (CSS.induced (Cells.Native.Globular.realization n))) (d : CSS.Complete Z) :
    Invertible (MG.markedPre (accepts R Z d)) := by
  apply (Enrichment.restriction (Theory.truncated n) d).invertible.cancel_left
  exact Replacement.Chosen.universal R c d

abbrev realized := (value R).comp (CSS.unit _)

theorem presents (c : Invertible (CSS.induced (Cells.Native.Globular.realization n))) :
    Presents (dk R) (realized R) where
  complete := CSS.complete _
  lands Z := MG.into (realized R) (dk R) Z
    (fun x t => Enrichment.weak (Theory.truncated n) (CSS.complete _) (CSS.unit _) _
      ((reflects R x).mpr t))
  test d := (CSS.universal _ d).invertible.comp (mapping_test R c d)

theorem compatible :
    (realized R).comp (CSS.map (Enriched.includeStrings (truncated n).contains)) = shown R :=
  rfl

end
end WeakUnits.Geometry.Localization.Recursive
