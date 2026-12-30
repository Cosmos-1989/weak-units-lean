module
public import Geometry.LocalizedDKTest
public import Geometry.FourArrowTest

@[expose] public section

/-! # Derived mapping spaces reflect arbitrary equivalences of localized four-categories -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

open Joyal.Marked (Inverts IsLocalization ExtensionTest boxes)
open Joyal.Nerves (mark)
open Joyal.Reversal (oppositeUnit nerve_localizes nerve_test)
open MonoidalCategory
open SimplicialHo (Related diagrams)
open scoped Simplicial
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {F G : Pairs n ⥤ SSet.{0}}
    {A B T : SSet.{1}} {p : nerve J ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T}
open Cells.Native
open WeakUnits.Geometry.Localization
open scoped WeakUnits.Geometry.RecursiveEnrichment
open Joyal (IsoEdge transpose)
theorem all_arrows {A B T : SSet.{1}} {p : nerve (Categories.Base (Enrichment.relative 3)) ⟶ A}
    {j : nerve (Targets 4) ⟶ B} {l : nerve SSet.{0} ⟶ T}
    {F : Pairs 4 ⥤ SSet.{0}} (s : Test F)
    (a : IsLocalization (mark (inputMarks 3)) p)
    (b : IsLocalization (mark (targetWeak 4)) j)
    (d : IsLocalization (mark Small.weak) l)
    {g : A.op ⊗ B ⟶ T} (r : Lifts (enriched 3) F (oppositeUnit p) j l g) :
    StrictTest.Conservative (Joyal.transpose g) := by
  let _ := d.target
  apply StrictTest.contravariant (i := p) a
  intro x y f h
  have w := detect_transformation (p := p) (exact_enriched 3) s b d r f
  rw [opposite_value] at w
  exact w.mpr h

abbrev Source := Joyal.Nerves.localized (inputMarks 3)

theorem conservative {F : Pairs 4 ⥤ SSet.{0}} (s : Test F) :
    StrictTest.Conservative (represents (realizedDiagram 3) s) :=
  all_arrows s (Joyal.Nerves.localization (inputMarks 3))
    (Joyal.Nerves.localization (targetWeak 4)) (Joyal.Nerves.localization Small.weak)
    (g := entry (realizedDiagram 3).family s)
    (by rw [Lifts,(realizedDiagram 3).restrict]; exact SimplicialHo.Related.refl _)

theorem all_edges {F : Pairs 4 ⥤ SSet.{0}} (s : Test F) (e : Source _⦋1⦌) :
    IsoEdge (X := Source) e ↔
      IsoEdge (X := diagrams (localTargets 4) Spaces)
        ((represents (realizedDiagram 3) s).app _ (SSet.opObjEquiv.symm e)) := by
  let _ := (Joyal.Nerves.test (inputMarks 3)).target
  exact (show IsoEdge (X := Source) e ↔
      IsoEdge (X := Source.op) (SSet.opObjEquiv.symm e) from
    ⟨Joyal.Reversal.reverse_edge,Joyal.Reversal.restore_edge⟩).trans
      ((conservative s).iff _).symm

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
