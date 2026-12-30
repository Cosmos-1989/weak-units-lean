module
public import Geometry.EnrichedEmbedding
public import WeakUnits.ReassembledIsomorphism

@[expose] public section

/-! # Equivalence of strict towers and weakly unital strict enrichments -/
namespace WeakUnits.Geometry.RecursiveEnrichment
open CategoryTheory Cells.Native Categories
open Cells.Native.Enrichment.Extraction (onMap revertMap)
open StrictProducts (Source)
noncomputable section
variable {n : ℕ}
open Enrichment.Reconstruction (built iso)

theorem equivalence (n : ℕ) : (compare n).IsEquivalence :=
  Categories.equivalence (Enrichment.Reconstruction.equivalence n)

def strictEquivalence (n : ℕ) : Source (n+1) ≌ Enriched n :=
  letI := equivalence n
  (compare n).asEquivalence

def unitIso (C : Enriched n) : C ≅ (compare n).obj ⟨built C.val⟩ :=
  Categories.iso (iso C.val)

end
end WeakUnits.Geometry.RecursiveEnrichment
