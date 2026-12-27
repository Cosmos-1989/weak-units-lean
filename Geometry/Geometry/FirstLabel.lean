module
public import Geometry.InitialMass

@[expose] public section

/-! # The first occupied label provides an evenly covered neighborhood -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Holonomy

variable {G : Type} {m n k : ℕ}

open Prism
variable (l : Fin (n+1) → G)

def after (i : Fin (n+1)) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => if j ≤ i then 0 else 1,by
      intro j k e
      dsimp only
      split_ifs with h t
      · exact le_rfl
      · exact show (0 : Fin 2) ≤ 1 by decide
      · exact (h (le_trans e (by assumption))).elim
      · exact le_rfl⟩

theorem before_cut (i j : Fin (n+1)) : 0 = after i j ↔ j ≤ i := by
  change (0 : Fin 2) = (if j ≤ i then 0 else 1) ↔ _
  split_ifs <;> simp_all

theorem initial_id [DecidableEq G] (p : Point n) (t : ⦋n⦌ ⟶ ⦋1⦌) (g : G) :
    initial l p (StdSimplex.map t p) g =
      ∑ j, if (g,(0 : Fin 2)) = (l j,t j) then p.weights j else 0 := by
  have h : StdSimplex.map (R := ℝ) (𝟙 ⦋n⦌) p = p := StdSimplex.map_id p
  exact (congrArg (fun z => initial l z (StdSimplex.map t p) g) h.symm).trans
    (initial_grid l (𝟙 ⦋n⦌) t p g)

theorem majority (p : Point n) : ∃ q g, q.weights 0 < 2 * initial l p q g := by
  classical
  let i := p.weights.support.min' p.support_weights_nonempty
  have pi : 0 < p.weights i :=
    lt_of_le_of_ne (p.nonneg _) (Ne.symm <| Finsupp.mem_support_iff.mp
      (Finset.min'_mem _ _))
  have lower (j : Fin (n+1)) (h : j ≠ i) (e : j ≤ i) : p.weights j = 0 := by
    by_contra b
    exact h (le_antisymm e (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr b)))
  refine ⟨StdSimplex.map (after i) p,l i,?_⟩
  have top : (StdSimplex.map (after i) p).weights 0 = p.weights i := by
    rw [weight,Finset.sum_eq_single i]
    · simp [before_cut]
    · intro j _ hj
      simp only [before_cut]
      split_ifs with e
      · exact lower _ hj e
      rfl
    simp
  rw [top,initial_id,Finset.sum_eq_single i]
  · simp only [Prod.mk.injEq,before_cut,le_refl,and_self,ite_true]
    linarith
  · intro j _ hj
    simp only [Prod.mk.injEq,before_cut]
    split_ifs with e
    · exact lower _ hj e.2
    rfl
  simp

def chart : C(Point n,Profile G) where
  toFun p := ⟨initial l p,unique_majority l p,majority l p⟩
  continuous_toFun := continuous_induced_rng.mpr (initial_continuous l)

theorem chart_map (a : ⦋m⦌ ⟶ ⦋n⦌) (p : Point m) :
    chart l (StdSimplex.map a p) = chart (fun i => l (a i)) p :=
  Profile.ext (initial_map l a p)

end Holonomy

end
end WeakUnits.Geometry
