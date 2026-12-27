module
public import Geometry.ProfileCover

@[expose] public section

/-! # Natural continuous mass coordinates from the ordered prism triangulation -/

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

def labelled : Family n (StdSimplex ℝ (G × Fin 2)) where
  val a t := ⟨StdSimplex.map (fun i => (l (a i),t i)),StdSimplex.continuous_map _ _⟩
  natural a t v w := StdSimplex.map_comp w v (fun i => (l (a i),t i))

def initial (p : Point n) (q : Point 1) (g : G) : ℝ :=
  (assemble (labelled l) (p,q)).weights (g,0)

theorem initial_continuous : Continuous (initial l) := by
  apply continuous_pi_iff.mpr
  intro q
  apply continuous_pi_iff.mpr
  intro g
  exact (StdSimplex.continuous_weights_apply ℝ (g,0)).comp
    ((assemble (labelled l)).continuous.comp (continuous_id.prodMk continuous_const))

theorem initial_grid [DecidableEq G] (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (z : Point m) (g : G) :
    initial l (StdSimplex.map a z) (StdSimplex.map t z) g =
      ∑ i, if (g,(0 : Fin 2)) = (l (a i),t i) then z.weights i else 0 := by
  rw [initial,assembly]
  exact weight (fun i => (l (a i),t i)) z (g,0)

theorem initial_map (a : ⦋m⦌ ⟶ ⦋n⦌) (p : Point m) :
    initial l (StdSimplex.map a p) = initial (fun i => l (a i)) p := by
  funext q g
  obtain ⟨⟨i,w⟩,e⟩ := covers m (p,q)
  change (StdSimplex.map (base i) w,StdSimplex.map (tick i) w) = (p,q) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have h : StdSimplex.map a (StdSimplex.map (base i) w) =
      StdSimplex.map (base i ≫ a) w := (StdSimplex.map_comp w (base i) a).symm
  rw [h,initial,initial,assembly,assembly]
  rfl

theorem unique_majority (p : Point n) (q : Point 1) (g h : G)
    (x : q.weights 0 < 2 * initial l p q g) (y : q.weights 0 < 2 * initial l p q h) :
    g = h := by
  classical
  by_contra ne
  suffices b : initial l p q g + initial l p q h ≤ q.weights 0 by linarith
  obtain ⟨⟨i,w⟩,e⟩ := covers n (p,q)
  change (StdSimplex.map (base i) w,StdSimplex.map (tick i) w) = (p,q) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [initial_grid,initial_grid,weight,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have v : 0 ≤ w.weights j := w.nonneg _
  simp only [Prod.mk.injEq]
  split_ifs <;> grind

end Holonomy

end
end WeakUnits.Geometry
