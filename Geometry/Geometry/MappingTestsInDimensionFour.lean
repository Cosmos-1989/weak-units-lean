module
public import Geometry.ConservativeMappingSpaces

@[expose] public section

/-! # Pointwise tests and a common conservative bifunctor for any localization choices -/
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
theorem all_targets {F : Pairs 4 ⥤ SSet.{0}} (s : Test F) (e : Source _⦋1⦌) :
    IsoEdge (X := Source) e ↔
      ∀ t : Targets 4, IsoEdge (X := Spaces)
        ((entry (realizedDiagram 3).family s).app (op ⦋1⦌)
          (SSet.opObjEquiv.symm e,(Joyal.Nerves.unit (targetWeak 4)).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (𝟙 t)))) := by
  let _ := (Joyal.Nerves.test Small.weak).target
  exact (all_edges s e).trans (target_test (Joyal.Nerves.localization (targetWeak 4)) _ _)

theorem arbitrary_models
    {p : nerve (Categories.Base (Enrichment.relative 3)) ⟶ A}
    {j : nerve (Targets 4) ⟶ B} (a : IsLocalization (mark (inputMarks 3)) p)
    (b : IsLocalization (mark (targetWeak 4)) j)
    (d : IsLocalization (mark Small.weak) l) :
    ∃ g : A.op ⊗ B ⟶ T, StrictTest.Conservative (transpose g) ∧
      (∀ {F : Pairs 4 ⥤ SSet.{0}}, Test F → Lifts (enriched 3) F (oppositeUnit p) j l g) ∧
      ∀ {F : Pairs 4 ⥤ SSet.{0}} (_ : Test F) (h : A.op ⊗ B ⟶ T),
        Lifts (enriched 3) F (oppositeUnit p) j l h → Related g h := by
  let _ := d.target
  obtain ⟨⟨g,r⟩,v⟩ := (exact_enriched 3).bifunctor a b d.arrows
  have h := r (mappingTest 4)
  exact ⟨g,all_arrows (mappingTest 4) a b d h,r,fun {_} s _ => v (mappingTest 4) s h⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
