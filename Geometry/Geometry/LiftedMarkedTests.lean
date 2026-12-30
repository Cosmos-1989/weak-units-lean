module
public import Geometry.UnrestrictedFamilyDescent
public import Geometry.PrescribedComparisonCoherence

@[expose] public section

/-! # Existence and uniqueness up to natural equivalence for all tests at once -/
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
def LiftedTests (E : J ⥤ PositiveDiagram n) (i : nerve Jᵒᵖ ⟶ A)
    (j : nerve (Targets n) ⟶ B) (l : nerve SSet.{0} ⟶ T)
    (r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T) :=
  Related (r ≫ (MonoidalClosed.pre (i ⊗ₘ j)).app T) (indexed E l)

variable [T.Quasicategory] [V.ContainsIdentities]

theorem ExactSource.lift_tests (u : ExactSource E V)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) : ∃ r, LiftedTests E i j l r := by
  refine Joyal.Nerves.lift_tests (allTests E) a b l ?_
  rintro ⟨F,⟨s⟩⟩
  exact u.inverts_raw s d

theorem LiftedTests.unique {s : nerve (Tests n) ⟶ diagrams (A ⊗ B) T}
    (h : LiftedTests E i j l r) (k : LiftedTests E i j l s)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j) :
    Related r s :=
  (a.product b (Joyal.Nerves.reflexive _) (Joyal.Nerves.reflexive _)).unique_family
    (Related.trans h (Related.symm k))

theorem LiftedTests.edge (h : LiftedTests E i j l r)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l)
    {x y : Tests n} (p : x ⟶ y) (w : ∀ z, Small.weak (p.hom.app z)) :
    Joyal.IsoEdge (X := diagrams (A ⊗ B) T) (r.app (op ⦋1⦌) (mk₁ p)) :=
  Joyal.Nerves.edge_of_lift (allTests E) a b d h p (fun z => w ((arguments E).obj z))

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
