module
public import Geometry.DescendedComparisons
public import Geometry.CompletedEnrichedTheorem
public import Geometry.EnrichedLocalizations

@[expose] public section

/-! # All three derived sites detect the recursive Dwyer–Kan condition on strict arrows -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
open Cells.Native Bivariant Categories
open RecursiveEnrichment (Enriched)
open scoped WeakUnits.Geometry.RecursiveEnrichment
variable {A B : Enrichment.Category n}

abbrev enriched (n : ℕ) := MarkedCompletion.Enriched.nerve n

theorem exact_enriched (n : ℕ) :
    ExactSource (enriched n) (weak (Enrichment.relative n)) :=
  fun {X Y} f => (MarkedCompletion.Enriched.criterion (A := X.val) (B := Y.val) f).symm

def testsArrow (F : Pairs (n+1) ⥤ SSet.{0}) (f : Enrichment.Functor A B) :=
  ∀ T : Targets (n+1), Equivalent (F.map (atTarget
    ((enriched n).map (X := ⟨A⟩) (Y := ⟨B⟩) f) T))

theorem detects_DK (f : Enrichment.Functor A B) :
    (f.DK ↔ testsArrow (mappings (n+1)) f) ∧
    (f.DK ↔ testsArrow (labels (n+1)) f) ∧
    (f.DK ↔ testsArrow (positive (n+1)) f) ∧
    (f.DK ↔ testsArrow (onPure (n+1)) f) ∧
    (f.DK ↔ testsArrow (onRows (n+1)) f) := by
  have w {F : Pairs (n+1) ⥤ SSet.{0}} (t : Test F) : f.DK ↔ testsArrow F f :=
    (exact_enriched n).detects t (X := ⟨A⟩) (Y := ⟨B⟩) f
  exact ⟨w (mappingTest _),w (validTest _),w (positiveTest _),w (pureTest _),w (gridTest _)⟩

theorem enriched_factorization (n : ℕ) :
    let d := exact_enriched n
    d.positiveIso ≪≫ d.pureIso ≪≫ d.rowIso = d.directIso :=
  (exact_enriched n).composite

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
