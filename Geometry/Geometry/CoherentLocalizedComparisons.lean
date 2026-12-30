module
public import Geometry.LiftedComparisonEdges

@[expose] public section

/-! # The entire chain descends through any two independent localizations -/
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
theorem ExactSource.localized_chain [T.Quasicategory] [V.ContainsIdentities]
    (v : ExactSource E V)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) :
    ∃ r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T, LiftedTests E i j l r ∧
      (∀ s, LiftedTests E i j l s → Related r s) ∧
      (∀ {F : Pairs n ⥤ SSet.{0}} (s : Test F), Lifts E F i j l (entry r s)) ∧
      Chain.AllEdges (K := diagrams (A ⊗ B) T) (Chain.five r) := by
  obtain ⟨s,h⟩ := v.lift_tests a b d
  exact ⟨s,h,fun _ k => h.unique k a b,fun s => h.at_test s,Chain.all_edges h a b d⟩

theorem chain_on_parameters {K L : SSet.{1}} {s : K _⦋5⦌}
    (h : Chain.AllEdges (K := K) s) (u : K ⟶ L) :
    Chain.AllEdges (K := L) (u.app (op ⦋5⦌) s) := by
  intro z
  have e := (h z).map u
  exact (ConcreteCategory.congr_hom (u.naturality z.op) s) ▸ e

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
