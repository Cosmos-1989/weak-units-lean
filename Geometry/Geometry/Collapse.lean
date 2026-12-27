module
public import Geometry.Weights

@[expose] public section

/-! # Continuous retraction onto a topological horn -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace HornGeometry
variable {n : ℕ} {i j : Fin (n+2)}

def others (i : Fin (n+2)) := Finset.univ.erase i

theorem mem_others : j ∈ others i ↔ j ≠ i := by simp [others]

theorem present (i : Fin (n+2)) : (others i).Nonempty := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨j,mem_others.mpr hj⟩

def height (i : Fin (n+2)) (w : Point (n+1)) : ℝ :=
  (others i).inf' (present i) w.weights

theorem height_nonneg (i : Fin (n+2)) (w : Point (n+1)) : 0 ≤ height i w :=
  Finset.le_inf' _ _ fun j _ => w.nonneg j

theorem height_le (hj : j ≠ i) (w : Point (n+1)) : height i w ≤ w.weights j :=
  Finset.inf'_le _ (mem_others.mpr hj)

theorem continuous_height (i : Fin (n+2)) : Continuous (height i) :=
  Continuous.finset_inf'_apply (f := fun j (w : Point (n+1)) => w.weights j)
    (present i) (fun j _ => StdSimplex.continuous_weights_apply ℝ j)

def shifted (i : Fin (n+2)) (w : Point (n+1)) (j : Fin (n+2)) : ℝ :=
  (if j = i then ((n+2 : ℕ) : ℝ) * height i w else 0) + w.weights j - height i w

theorem shifted_nonneg (i : Fin (n+2)) (w : Point (n+1)) (j : Fin (n+2)) :
    0 ≤ shifted i w j := by
  unfold shifted
  split
  · have a : (1 : ℝ) ≤ ↑(n+2 : ℕ) := by exact_mod_cast (show 1 ≤ n+2 by omega)
    have b := mul_le_mul_of_nonneg_right a (height_nonneg i w)
    linarith [show 0 ≤ w.weights j from w.nonneg j]
  · rename_i ne
    simpa using height_le ne w

theorem shifted_total (i : Fin (n+2)) (w : Point (n+1)) :
    ∑ j, shifted i w j = 1 := by
  simp only [shifted,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,StdSimplex.total_of_fintype,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Radial collapse onto all faces except the one opposite i. -/
def collapse (i : Fin (n+2)) (w : Point (n+1)) : Point (n+1) :=
  distribution _ (shifted_nonneg i w) (shifted_total i w)

theorem continuous_collapse (i : Fin (n+2)) : Continuous (collapse i) := by
  apply continuous_weights
  intro j
  change Continuous fun w => shifted i w j
  unfold shifted
  apply Continuous.sub _ (continuous_height i)
  apply Continuous.add _ (StdSimplex.continuous_weights_apply ℝ j)
  by_cases h : j = i
  · simp only [h,ite_true]
    exact continuous_const.mul (continuous_height i)
  simp only [h,↓reduceIte]
  exact continuous_const

theorem lands (i : Fin (n+2)) (w : Point (n+1)) :
    ∃ j, j ≠ i ∧ (collapse i w).weights j = 0 := by
  obtain ⟨j,h,e⟩ := Finset.exists_mem_eq_inf' (present i) w.weights
  refine ⟨j,mem_others.mp h,?_⟩
  change shifted i w j = 0
  simp [shifted,mem_others.mp h,height,e]

theorem fixes {w : Point (n+1)} (hj : j ≠ i) (h : w.weights j = 0) :
    collapse i w = w := by
  have e := le_antisymm ((height_le hj w).trans_eq h) (height_nonneg i w)
  ext k
  change shifted i w k = w.weights k
  simp [shifted,e]

end HornGeometry

end
end WeakUnits.Geometry
