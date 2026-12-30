module
public import Geometry.LiftedTestVertices

@[expose] public section

/-! # Every subinterval of the comparison simplex is an objectwise weak equivalence -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
open scoped Simplicial
open CategoryTheory.ComposableArrows (mk₀ mk₁ mk₅)
namespace Chain
theorem weak_subinterval {m : ℕ} (S : ComposableArrows (Tests n) m)
    (step : ∀ k (h : k < m) (z : Pairs n), Small.weak ((S.map' k (k+1)).hom.app z))
    (i j : ℕ) (h : i ≤ j) (l : j ≤ m) (z : Pairs n) :
    Small.weak ((S.map' i j).hom.app z) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [S.map'_self i l]
    exact Small.weak.id_mem _
  | succ j h ih =>
    rw [S.map'_comp i j (j+1)]
    exact Small.weak.comp_mem _ _ (ih (Nat.le_of_succ_le l)) (step j l z)

theorem weak_extended (i j : ℕ) (h : i ≤ j) (l : j ≤ 5) (z : Pairs n) :
    Small.weak (((extended n).map' i j).hom.app z) := by
  apply weak_subinterval (extended n) _ i j h l z
  intro k hk t
  change k < 5 at hk
  have options : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl
  · exact (equivalent_initial t).weak
  · exact (comparisons t).project.weak
  · exact (comparisons t).derived.weak
  · exact (comparisons t).pureSite.weak
  · exact (comparisons t).rectangle.weak

end Chain
end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
