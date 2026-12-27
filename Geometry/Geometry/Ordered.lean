module
public import Geometry.Margins

@[expose] public section

/-! # Uniqueness of a coupling supported on a chain -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

/-- Any lower vertex with positive mass precedes every upper vertex with
positive mass. -/
def Ordered (p : Law n) : Prop :=
  ∀ i j, p.weights (i,0) ≠ 0 → p.weights (j,1) ≠ 0 → i ≤ j

theorem ordered (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (z : Point m) :
    Ordered (joint a t z) := by
  intro i j hi hj
  have r (x) (f : (joint a t z).weights x ≠ 0) : x ∈ Set.range (grid a t) :=
    Classical.byContradiction fun h =>
      f ((StdSimplex.mem_range_map_iff (grid a t) _).mp ⟨z,rfl⟩ x h)
  obtain ⟨u,hu⟩ := r _ hi
  obtain ⟨v,hv⟩ := r _ hj
  rcases le_total u v with e|e
  · have d := mono_grid a t e
    rw [hu,hv] at d
    exact d.1
  have d := mono_grid a t e
  rw [hu,hv] at d
  exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) d.2)

variable {p q : Law n}

theorem lower_le (hp : Ordered p) (hq : Ordered q)
    (x : StdSimplex.map Prod.fst p = StdSimplex.map Prod.fst q)
    (y : StdSimplex.map Prod.snd p = StdSimplex.map Prod.snd q)
    (i : Fin (n+1)) : p.weights (i,0) ≤ q.weights (i,0) := by
  have row (k : Fin (n+1)) :
      p.weights (k,0) + p.weights (k,1) = q.weights (k,0) + q.weights (k,1) := by
    rw [← marginal,← marginal,x]
  have col : ∑ k, p.weights (k,0) = ∑ k, q.weights (k,0) := by rw [← time,← time,y]
  by_contra! e
  have d (j : Fin (n+1)) : q.weights (j,0) ≤ p.weights (j,0) := by
    by_contra! b
    have v := hp i j (ne_of_gt ((q.nonneg (i,0) : 0 ≤ q.weights (i,0)).trans_lt e))
      (ne_of_gt (by linarith [row j, show 0 ≤ q.weights (j,1) from q.nonneg _]))
    have w := hq j i (ne_of_gt ((p.nonneg (j,0) : 0 ≤ p.weights (j,0)).trans_lt b))
      (ne_of_gt (by linarith [row i, show 0 ≤ p.weights (i,1) from p.nonneg _]))
    exact (not_lt_of_ge e.le) ((le_antisymm v w).symm ▸ b)
  exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => d j) ⟨i,Finset.mem_univ i,e⟩)) col.symm

theorem unique (hp : Ordered p) (hq : Ordered q)
    (x : StdSimplex.map Prod.fst p = StdSimplex.map Prod.fst q)
    (y : StdSimplex.map Prod.snd p = StdSimplex.map Prod.snd q) : p = q := by
  apply StdSimplex.ext
  apply Finsupp.ext
  rintro ⟨i,t⟩
  have e := le_antisymm (lower_le hp hq x y i) (lower_le hq hp x.symm y.symm i)
  rcases show t = 0 ∨ t = 1 from by omega with rfl|rfl
  · exact e
  apply add_left_cancel (a := p.weights (i,0))
  rw [← marginal,x,marginal,e]

theorem joint_eq {a : ⦋m⦌ ⟶ ⦋n⦌} {t : ⦋m⦌ ⟶ ⦋1⦌} {b : ⦋k⦌ ⟶ ⦋n⦌}
    {u : ⦋k⦌ ⟶ ⦋1⦌} {z : Point m} {w : Point k}
    (h : StdSimplex.map a z = StdSimplex.map b w) (g : StdSimplex.map t z = StdSimplex.map u w) :
    joint a t z = joint b u w := by
  apply unique (ordered _ _ _) (ordered _ _ _)
  · rw [first,first,h]
  rw [second,second,g]

end Prism

end
end WeakUnits.Geometry
