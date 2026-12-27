module
public import Geometry.PrismSplit

@[expose] public section

/-! # Surjectivity of the prism triangulation onto the product of topological simplices -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

def splitMass (p : Point n) (q : Point 1) (i : Fin (n+1)) (v : Grid n) : ℝ :=
  if v.2 = 0 then lower p q i v.1 else p.weights v.1 - lower p q i v.1

theorem split_total (p : Point n) (q : Point 1) (i : Fin (n+1)) :
    ∑ x, splitMass p q i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,splitMass]

variable {p : Point n} {q : Point 1} {i : Fin (n+1)}

def coupling (x : before p i ≤ q.weights 0) (y : q.weights 0 ≤ before p i + p.weights i) :
    Law n := distribution (splitMass p q i)
      (fun v => by
        unfold splitMass
        split
        · exact (lower_range x y v.1).1
        exact sub_nonneg.mpr (lower_range x y v.1).2)
      (split_total p q i)

theorem projections (x : before p i ≤ q.weights 0)
    (y : q.weights 0 ≤ before p i + p.weights i) :
    StdSimplex.map Prod.fst (coupling x y) = p ∧ StdSimplex.map Prod.snd (coupling x y) = q := by
  constructor
  · ext j
    rw [marginal]
    change splitMass p q i (j,0) + splitMass p q i (j,1) = _
    simp [splitMass]
  have e : (StdSimplex.map Prod.snd (coupling x y)).weights 0 = q.weights 0 := by
    rw [time]
    exact lower_total p q i
  ext t
  rcases show t = 0 ∨ t = 1 from by omega with rfl|rfl
  · exact e
  have h := (StdSimplex.map Prod.snd (coupling x y)).total_of_fintype
  have k := q.total_of_fintype
  rw [Fin.sum_univ_two,e] at h
  rw [Fin.sum_univ_two] at k
  exact add_left_cancel (h.trans k.symm)

open SSet.prodStdSimplex₁

def base (i : Fin (n+1)) : ⦋n+1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ i

def tick (i : Fin (n+1)) : ⦋n+1⦌ ⟶ ⦋1⦌ :=
  stdSimplex.objEquiv (nonDegenerateEquiv.{0} i).val.2

theorem represents (x : before p i ≤ q.weights 0)
    (y : q.weights 0 ≤ before p i + p.weights i) :
    ∃ z : Point (n+1), joint (base i) (tick i) z = coupling x y := by
  apply (StdSimplex.mem_range_map_iff (grid (base i) (tick i)) (coupling x y)).mpr
  rintro ⟨j,t⟩ h
  change splitMass p q i (j,t) = 0
  rcases show t = 0 ∨ t = 1 from by omega with rfl|rfl
  · have e : i < j := lt_of_not_ge fun k =>
      h ((prod_zero_mem_range_objEquiv_nonDegenerateEquiv_iff.{0} i j).mpr k)
    simp [splitMass,lower,e.not_gt,e.ne']
  have e : j < i := lt_of_not_ge fun k =>
    h ((prod_one_mem_range_objEquiv_nonDegenerateEquiv_iff.{0} i j).mpr k)
  simp [splitMass,lower,e,e.ne]

def projection (z : Fin (n+1) × Point (n+1)) : Point n × Point 1 :=
  (StdSimplex.map (base z.1) z.2,StdSimplex.map (tick z.1) z.2)

theorem covers (n : ℕ) : Function.Surjective (projection (n := n)) := by
  rintro ⟨p,q⟩
  obtain ⟨i,x,y⟩ := pivot p q
  obtain ⟨z,e⟩ := represents x y
  refine ⟨(i,z),Prod.ext ?_ ?_⟩
  · exact (first _ (tick i) z).symm.trans (e ▸ (projections x y).1)
  exact (second (base i) _ z).symm.trans (e ▸ (projections x y).2)

end Prism

end
end WeakUnits.Geometry
