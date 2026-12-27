module
public import Geometry.Weights
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne

@[expose] public section

/-! # Marginals of an ordered coupling on a simplex and an interval -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

abbrev Grid (n : ℕ) := Fin (n+1) × Fin 2
abbrev Law (n : ℕ) := StdSimplex ℝ (Grid n)

def grid (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (j : Fin (m+1)) : Grid n := (a j,t j)

theorem mono_grid (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) : Monotone (grid a t) :=
  fun _ _ e => ⟨a.toOrderHom.monotone e,t.toOrderHom.monotone e⟩

def joint (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (z : Point m) : Law n :=
  StdSimplex.map (grid a t) z

theorem first (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (z : Point m) :
    StdSimplex.map Prod.fst (joint a t z) = StdSimplex.map a z :=
  (StdSimplex.map_comp z (grid a t) Prod.fst).symm

theorem second (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (z : Point m) :
    StdSimplex.map Prod.snd (joint a t z) = StdSimplex.map t z :=
  (StdSimplex.map_comp z (grid a t) Prod.snd).symm

theorem weight {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B)
    (s : StdSimplex ℝ A) (b : B) :
    (StdSimplex.map f s).weights b = ∑ i, if b = f i then s.weights i else 0 := by
  rw [StdSimplex.weights_map,Finsupp.mapDomain_fintype,sum_apply]
  simp only [Finsupp.single_apply]

theorem marginal (p : Law n) (i : Fin (n+1)) :
    (StdSimplex.map Prod.fst p).weights i = p.weights (i,0) + p.weights (i,1) := by
  rw [weight,Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,Finset.sum_add_distrib]

theorem time (p : Law n) (x : Fin 2) :
    (StdSimplex.map Prod.snd p).weights x = ∑ i, p.weights (i,x) := by
  rw [weight,Fintype.sum_prod_type]
  simp

theorem positive {A B : Type*} (f : A → B) (s : StdSimplex ℝ A) {a : A}
    (h : s.weights a ≠ 0) : (StdSimplex.map f s).weights (f a) ≠ 0 := by
  classical
  rw [StdSimplex.weights_map,Finsupp.mapDomain_apply_eq_sum]
  exact ne_of_gt ((lt_of_le_of_ne (show 0 ≤ s.weights a from s.nonneg a) h.symm).trans_le
    (Finset.single_le_sum (f := fun x => s.weights x) (fun x _ => s.nonneg x)
      (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,rfl⟩)))

end Prism

end
end WeakUnits.Geometry
