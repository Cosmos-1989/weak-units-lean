module
public import Geometry.MarkedComparisonSimplex

@[expose] public section

/-! # Five prescribed edges of the marked comparison simplex -/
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
namespace Chain

def edgeOf {T : SSet.{1}} (t : T _⦋4⦌) (u : ⦋1⦌ ⟶ ⦋4⦌) := T.map u.op t
variable (n : ℕ)

theorem face_project :
    edgeOf (T := nerve (Tests n)) (simplex n) (SimplexCategory.mkOfSucc (n := 4) 0) = mk₁ (project n) := by
  rw [← ComposableArrows.mk₁_hom (edgeOf (T := nerve (Tests n)) (simplex n) _)]
  rfl

theorem face_derive :
    edgeOf (T := nerve (Tests n)) (simplex n) (SimplexCategory.mkOfSucc (n := 4) 1) = mk₁ (derive n) := by
  rw [← ComposableArrows.mk₁_hom (edgeOf (T := nerve (Tests n)) (simplex n) _)]
  rfl

theorem face_pure :
    edgeOf (T := nerve (Tests n)) (simplex n) (SimplexCategory.mkOfSucc (n := 4) 2) = mk₁ (pure n) := by
  rw [← ComposableArrows.mk₁_hom (edgeOf (T := nerve (Tests n)) (simplex n) _)]
  rfl

theorem face_rows :
    edgeOf (T := nerve (Tests n)) (simplex n) (SimplexCategory.mkOfSucc (n := 4) 3) = mk₁ (rows n) := by
  rw [← ComposableArrows.mk₁_hom (edgeOf (T := nerve (Tests n)) (simplex n) _)]
  rfl

theorem face_direct :
    edgeOf (T := nerve (Tests n)) (simplex n) (SimplexCategory.mkOfLe (n := 4) 0 4 (by decide)) = mk₁ (direct n) := by
  rw [← ComposableArrows.mk₁_hom (edgeOf (T := nerve (Tests n)) (simplex n) _)]
  exact congrArg mk₁ (long_edge n)

end Chain

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
