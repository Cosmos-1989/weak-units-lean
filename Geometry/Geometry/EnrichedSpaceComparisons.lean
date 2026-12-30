module
public import Geometry.CoherentMappingChain

@[expose] public section

/-! # The mapping-space comparison on the localized weakly unital categories -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

open Joyal.Marked (Inverts IsLocalization ExtensionTest boxes)
open Joyal.Nerves (mark)
open MonoidalCategory
open SimplicialHo (Related)
open scoped Simplicial
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {F G : Pairs n ⥤ SSet.{0}}
    {A B T : SSet.{1}} {i : nerve Jᵒᵖ ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T}
open SimplicialHo (diagrams)
open CategoryTheory.ComposableArrows (mk₀ mk₁ mk₄)
open MonoidalClosed
open Cells.Native Categories
open scoped WeakUnits.Geometry.RecursiveEnrichment
abbrev inputMarks (n : ℕ) := weak (Enrichment.relative n)
abbrev pairDomain (n : ℕ) := parameters (inputMarks n) (n+1)
abbrev targetDiagrams (n : ℕ) := diagrams (pairDomain n) Spaces

/-- All restriction maps, their composite and the indicated higher simplex
belong to one diagram of functors of both localized inputs. -/
structure SpaceComparison (n : ℕ) where
  family : nerve (Tests (n+1)) ⟶ targetDiagrams n
  agrees : ExtendsTests (enriched n) (Joyal.Nerves.unit (inputMarks n).op)
    (Joyal.Nerves.unit (targetWeak (n+1))) (Joyal.Nerves.unit Small.weak) family
  coherence : Chain.Coherent (K := targetDiagrams n) (Chain.mapped family)

def spaceComparison (n : ℕ) : SpaceComparison n := by
  let _ := (Joyal.Nerves.test Small.weak).target
  have h := (exact_enriched n).coherent (Joyal.Nerves.test (inputMarks n).op)
    (Joyal.Nerves.test (targetWeak (n+1))) (Joyal.Nerves.test Small.weak).arrows
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.2⟩

theorem space_restrict {F : Pairs (n+1) ⥤ SSet.{0}} (s : Test F) :
    both (inputMarks n) (n+1) ≫ entry (spaceComparison n).family s =
      unlocalized (enriched n) F :=
  (spaceComparison n).agrees.entry_at s

theorem proposition_7_4_coherent (n : ℕ) :
    Nonempty (SpaceComparison n) ∧
    ∀ {A B : Enrichment.Category n} (f : Enrichment.Functor A B),
      (f.DK ↔ testsArrow (mappings (n+1)) f) ∧
      (f.DK ↔ testsArrow (labels (n+1)) f) ∧
      (f.DK ↔ testsArrow (positive (n+1)) f) ∧
      (f.DK ↔ testsArrow (onPure (n+1)) f) ∧
      (f.DK ↔ testsArrow (onRows (n+1)) f) :=
  ⟨⟨spaceComparison n⟩,fun {_ _} => detects_DK⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
