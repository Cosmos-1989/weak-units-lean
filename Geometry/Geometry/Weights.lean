module
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Finite closed covers and coordinates on the topological simplex -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

abbrev Point (n : ℕ) := StdSimplex ℝ (Fin (n+1))

/-- The closed pieces may be degenerate. Compatibility on overlaps suffices
with no separation assumption on the target. -/
theorem paste {ι A B : Type*} [Finite ι] [TopologicalSpace A] [TopologicalSpace B]
    {s : ι → Set A} (closed : ∀ i, IsClosed (s i)) (cover : ∀ x, ∃ i, x ∈ s i)
    (f : ι → A → B) (cont : ∀ i, ContinuousOn (f i) (s i))
    (agree : ∀ i j x, x ∈ s i → x ∈ s j → f i x = f j x) :
    ∃ g : C(A,B), ∀ i x, x ∈ s i → g x = f i x := by
  choose k h using cover
  let g (x : A) := f (k x) x
  have eq (i : ι) (x : A) (hx : x ∈ s i) : g x = f i x := agree _ _ _ (h x) hx
  have hc : Continuous g :=
    (locallyFinite_of_finite s).continuous
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨k x,h x⟩) closed
      (fun i => (cont i).congr (fun x hx => eq i x hx))
  exact ⟨⟨g,hc⟩,eq⟩

def distribution {A : Type*} [Fintype A] (w : A → ℝ)
    (pos : ∀ k, 0 ≤ w k) (tot : ∑ k, w k = 1) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := fun k => pos k
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact tot

theorem continuous_weights {A B : Type*} [TopologicalSpace A] [Finite B]
    (f : A → StdSimplex ℝ B) (h : ∀ i, Continuous fun x => (f x).weights i) :
    Continuous f :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ B).continuous_iff.mpr
    (continuous_pi fun i => h i)

/-- Every point comes from the ordered list of its positive vertices. -/
theorem supported {n : ℕ} (w : Point n) : ∃ (m : ℕ) (a : ⦋m⦌ ⟶ ⦋n⦌) (z : Point m),
    StdSimplex.map a z = w ∧ ∀ j, w.weights (a j) ≠ 0 := by
  let s := w.weights.support
  have hs := Finset.card_pos.mpr w.support_weights_nonempty
  let m := s.card - 1
  have e : s.card = m + 1 := (Nat.sub_add_cancel hs).symm
  let a : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (s.orderEmbOfFin e).toOrderHom
  have ha : Set.range a = (s : Set _) := Finset.range_orderEmbOfFin s e
  have hw : w ∈ Set.range (StdSimplex.map a) := by
    apply (StdSimplex.mem_range_map_iff a w).mpr
    intro j hj
    rw [ha] at hj
    exact not_ne_iff.mp (fun h => hj (Finsupp.mem_support_iff.mpr h))
  obtain ⟨z,hz⟩ := hw
  exact ⟨m,a,z,hz,fun j => Finsupp.mem_support_iff.mp
    (show a j ∈ (s : Set _) from ha ▸ Set.mem_range_self j)⟩

end
end WeakUnits.Geometry
