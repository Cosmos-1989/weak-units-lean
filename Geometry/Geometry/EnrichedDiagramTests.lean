module
public import Geometry.RestoreEnrichedDiagrams
public import Geometry.EnrichedLocalizations
public import Geometry.ExactLocalization
public import Geometry.CompletedEnrichedNaturality

@[expose] public section

/-! # Detecting DK equivalences on the index arrows and on the span legs -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Categories (Base weak)
open Ordinary (RelFun Relative)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse built onFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open scoped WeakUnits.Geometry.RecursiveEnrichment
open WeakUnits.Geometry.Localization (ExactMarks exact_marks saturated_strict)
open Ordinary.Relative (Saturated)
theorem detects (n : ℕ) : Tamsamani.DetectsWeak (reverse n) :=
  fun f => Enrichment.Reconstruction.detects f

theorem exact_enriched (n : ℕ) : ExactMarks (Enrichment.relative n) :=
  exact_marks (Saturated.of_detects (saturated_strict (n+1)) _ (detects n))

variable {n : ℕ} {A B : J ⥤ Enriched n}

theorem same_arrows (s : A ⟶ B) (k : ∀ x, weak (Enrichment.relative n) (s.app x))
    {x y : J} (f : x ⟶ y) :
    weak (Enrichment.relative n) (A.map f) ↔ weak (Enrichment.relative n) (B.map f) :=
  WeakLeg.detects (A := A) (B := B) ⟨s,k⟩ (exact_enriched n) f

abbrev realize (A : J ⥤ Enriched n) := A ⋙ MarkedCompletion.Enriched.realizationFunctor n

def on_leg (s : A ⟶ B) : realize A ⟶ realize B :=
  CategoryTheory.Functor.whiskerRight s (MarkedCompletion.Enriched.realizationFunctor n)

theorem criterion (s : A ⟶ B) (x : J) :
    pointwise (theta (n+1)) ((on_leg s).app x) ↔ weak (Enrichment.relative n) (s.app x) :=
  MarkedCompletion.Enriched.criterion (A := (A.obj x).val) (B := (B.obj x).val) (s.app x)

def Span (A : Fin 2 → J ⥤ Enriched n) : Prop :=
  ∃ M : J ⥤ Enriched n, ∀ j, ∃ s : M ⟶ A j,
    (∀ x, weak (Enrichment.relative n) (s.app x) ∧ pointwise _ ((on_leg s).app x)) ∧
      ∀ {x y : J} (f : x ⟶ y),
        weak (Enrichment.relative n) (M.map f) ↔ weak (Enrichment.relative n) ((A j).map f)

theorem span_iff {A : Fin 2 → J ⥤ Enriched n} : Span A ↔ WeakSpan A := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M,fun j => ?_⟩
    obtain ⟨s,k,_⟩ := h j
    exact ⟨s,fun x => (k x).1⟩
  rintro ⟨M,h⟩
  refine ⟨M,fun j => ?_⟩
  obtain ⟨s,k⟩ := h j
  exact ⟨s,fun x => ⟨k x,(criterion s x).mpr (k x)⟩,fun f => same_arrows s k f⟩

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
