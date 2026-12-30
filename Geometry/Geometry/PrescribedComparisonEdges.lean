module
public import Geometry.PrescribedComparisonSimplex

@[expose] public section

/-! # Both outer edges are equivalences after localization of the two inputs -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
open scoped Simplicial
open CategoryTheory.ComposableArrows (mk₀ mk₁ mk₅)
namespace Chain
open Joyal.Marked (Inverts IsLocalization ExtensionTest)
open Joyal.Nerves (mark)
open MonoidalCategory
open SimplicialHo (diagrams)
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {A B T : SSet.{1}}
    {i : nerve Jᵒᵖ ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T} {r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T}
theorem equivalent_initial (z : Pairs n) : Equivalent ((fromPrescribed n).hom.app z) :=
  equivalent (Small.equivalence.mp (Small.iso ((prescribedIso n).symm.app z)))

theorem equivalent_across (z : Pairs n) : Equivalent ((across n).hom.app z) :=
  equivalent ((Small.equivalence.mp (equivalent_initial z).simplicial).comp
    (Small.equivalence.mp (comparisons z).grid.simplicial))

def five (r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T) :=
  r.app (op ⦋5⦌) (extended n)

theorem zero_five :
    (diagrams (A ⊗ B) T).δ 0 (five r) = mapped r := by
  have e := ConcreteCategory.congr_hom
    (r.naturality (SimplexCategory.δ (0 : Fin 6)).op) (extended n)
  exact e.symm.trans (congrArg (r.app (op ⦋4⦌)) (face_zero n))

theorem edge_five {x y : Tests n} (p : x ⟶ y) (u : ⦋1⦌ ⟶ ⦋5⦌)
    (h : (nerve (Tests n)).map u.op (extended n) = mk₁ p) :
    (diagrams (A ⊗ B) T).map u.op (five r) = r.app (op ⦋1⦌) (mk₁ p) := by
  rw [← h]
  exact (ConcreteCategory.congr_hom (r.naturality u.op) (extended n)).symm

end Chain
end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
