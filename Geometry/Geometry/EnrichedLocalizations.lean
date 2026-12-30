module
public import Geometry.EnrichedCategoryEquivalence
public import Geometry.UniversalComparison
public import Geometry.IndependentComparison
public import Geometry.TerminalWalkingPoint
public import WeakUnits.EnrichedLocalization

@[expose] public section

/-! # Localization of weakly unital enrichments in every positive dimension -/
namespace WeakUnits.Geometry.RecursiveEnrichment
open CategoryTheory Cells.Native Categories
open Cells.Native.Enrichment.Extraction (onMap revertMap)
open StrictProducts (Source)
noncomputable section
variable {n : ℕ}
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Terminal
open Cells.Native.Enrichment (relative)
open Cells.Native.Enrichment.Reconstruction (laws identities reverse)
open WeakUnits.Geometry.Localization (Comparison LocalizedComparison Independent)
scoped instance multiplicative (n : ℕ) : (Categories.weak (relative n)).IsMultiplicative :=
  Strings.multiplicative (laws n) (identities n)

theorem comparison (n : ℕ) : Localization.Comparison (Enrichment.Extraction.functor n) (reverse n) :=
  Localization.compared (Strings.both (Enrichment.Reconstruction.localized n))

theorem localizations (n : ℕ) :
    LocalizedComparison (Enrichment.Extraction.functor n) (reverse n) ∧
      Independent (Enrichment.Extraction.functor n) (reverse n) ∧
      Categories.Pair (Enrichment.Extraction.functor n) (reverse n) :=
  ⟨(comparison n).localizedComparison,(comparison n).in_models,
    (comparison n).diagrams.localized.ordinary⟩

end
end WeakUnits.Geometry.RecursiveEnrichment
