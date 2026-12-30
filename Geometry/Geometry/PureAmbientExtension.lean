module
public import Geometry.PureEssentialImage
public import Geometry.UniversalRelativeTheorem
public import Geometry.FreeTowerHomotopies

@[expose] public section

/-! # From essential image membership to the comparison on an augmented pure target -/
namespace WeakUnits.Geometry.Sites.Prescribed.Universal
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (Pure ObjectPresentation restrictFull)
open Theta.Indexed Theta.Indexed.Computads
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
noncomputable section
variable {n : ℕ} {Z : Pure}
    {K : SSet.{1}} {j : original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
/-- An objectwise equivalence suffices here. Its components need
not be monomorphisms. -/
def presentation {Y : PositiveDiagram (PureSite.arrows n)}
    (h : Inert.Injective Y) (p : ObjectPresentation Y) :
    Presents (Sites.read p.model) (extend Y) where
  fibrant := augmented h
  compare := Augmented.map (readPositiveMap p.map)
  equivalence t :=
    Pasting.KanTest.detect ((Small.weak_iff _).mp (p.weak (op t)))
      (Site.object_kan ((Sites.fibrant_iff _).mp p.complete.1) t.val)
      (Site.object_kan (augmented h) (some t))

theorem test {P : Four.{0}} (h : Inert.Injective Z) (u : ObjectPresentation Z)
    (p : plain P ⟶ Z) :
    PureRows.Comparison (presentation h u) (label p) ↔ ComponentComparison (label p) :=
  PureRows.section_nine ((complete_iff _).mp u.complete)
    ((truncated_iff _).mp u.top) (presentation h u)

theorem lemma_9_2 (m : IsLocalization (marked _) j) (h : Inert.Injective Z)
    (d : PureAmbient.PresentedAt j Z) : FreeTowers.WithMaps (extend Z) := by
  obtain ⟨u⟩ := (PureAmbient.presented_iff m h).mp d
  exact FreeTowers.with_maps (presentation h u) ((complete_iff _).mp u.complete)
    ((truncated_iff _).mp u.top)

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
