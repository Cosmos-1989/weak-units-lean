module
public import Geometry.ExtractedAdmissibility
public import WeakUnits.EnrichedRelativeFunctor

@[expose] public section

/-! # The relative functor to strict enrichments is fully faithful and reflects equivalences -/
namespace WeakUnits.Geometry.RecursiveEnrichment
open CategoryTheory Cells.Native Categories
open Cells.Native.Enrichment.Extraction (onMap revertMap)
open StrictProducts (Source)
noncomputable section
variable {n : ℕ}
abbrev Enriched (n : ℕ) := Base (Enrichment.relative n)

def compare (n : ℕ) : Source (n+1) ⥤ Enriched n :=
  Categories.functor (Enrichment.Extraction.functor n).toFun

def fullyFaithful (n : ℕ) : (compare n).FullyFaithful where
  preimage {X Y} f := revertMap (X := X.val) (Y := Y.val) f
  map_preimage {X Y} f := Enrichment.Extraction.on_revert (X := X.val) (Y := Y.val) f
  preimage_map {X Y} f := Enrichment.Extraction.revert_on (X := X.val) (Y := Y.val) f

theorem detects {X Y : Source (n+1)} (p : X ⟶ Y) :
    weak (Globular.source (n+1)) p ↔ weak (Enrichment.relative n) ((compare n).map p) :=
  Enrichment.Extraction.dk (X := X.val) (Y := Y.val) p

end
end WeakUnits.Geometry.RecursiveEnrichment
