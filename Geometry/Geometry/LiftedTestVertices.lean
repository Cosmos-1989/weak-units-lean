module
public import Geometry.LiftedMarkedTests

@[expose] public section

/-! # All vertices compute the intended mapping spaces for arbitrary localizations -/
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
variable {r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T}
variable [T.Quasicategory]

theorem LiftedTests.at_test (h : LiftedTests E i j l r) (s : Test F) :
    Lifts E F i j l (entry r s) := by
  apply (Joyal.equivalent_vertices _ _).mp
  rw [← Joyal.vertices_pre,entry,Equiv.apply_symm_apply,← indexed_at E l s]
  exact Joyal.Image.link h (mk₀ s.name)

theorem LiftedTests.any_entry (h : LiftedTests E i j l r) (s : Test F) (t : Test G)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) :
    Related (entry r s) (entry r t) :=
  Lifts.compare s t a b d (h.at_test s) (h.at_test t)

theorem LiftedTests.agrees (h : LiftedTests E i j l r) (s : Test F) (t : Test G)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) {q : A ⊗ B ⟶ T} (k : Lifts E G i j l q) :
    Related (entry r s) q :=
  Lifts.compare s t a b d (h.at_test s) k

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
