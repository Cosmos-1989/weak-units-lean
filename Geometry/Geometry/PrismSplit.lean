module
public import Geometry.Margins

@[expose] public section

/-! # Splitting a weight at the first vertex where the time threshold is reached -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

def before (p : Point n) (i : Fin (n+1)) : ℝ :=
  ∑ j, if j < i then p.weights j else 0

theorem through (p : Point n) (i : Fin (n+1)) :
    before p i + p.weights i = ∑ j, if j ≤ i then p.weights j else 0 := by
  have e : ∑ j, (if j = i then p.weights j else 0) = p.weights i := by simp
  unfold before
  conv_lhs => rhs; rw [← e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with a|a|a
  · simp [a,a.ne,a.le]
  · simp [a]
  simp [a.not_ge,a.not_gt,a.ne']

theorem pivot (p : Point n) (q : Point 1) :
    ∃ i, before p i ≤ q.weights 0 ∧ q.weights 0 ≤ before p i + p.weights i := by
  let s := Finset.univ.filter (fun i => q.weights 0 ≤ before p i + p.weights i)
  have mem (i) : i ∈ s ↔ q.weights 0 ≤ before p i + p.weights i := by simp [s]
  have h : s.Nonempty := by
    refine ⟨Fin.last n,(mem _).mpr ?_⟩
    rw [through]
    simp only [Fin.le_last,↓reduceIte,StdSimplex.total_of_fintype]
    exact q.weights_apply_le_one _
  let i := s.min' h
  refine ⟨i,?_,(mem i).mp (Finset.min'_mem s h)⟩
  by_cases hi : i.val = 0
  · have v (j : Fin (n+1)) : ¬ j < i := by omega
    simp only [before,v,↓reduceIte,Finset.sum_const_zero]
    exact q.nonneg _
  let j : Fin (n+1) := ⟨i.val - 1,by omega⟩
  have r : j < i := by change i.val - 1 < i.val; omega
  have b : j ∉ s := fun m => r.not_ge (Finset.min'_le s j m)
  have t : before p j + p.weights j = before p i := by
    rw [through,before]
    apply Finset.sum_congr rfl
    intro k _
    have e : k ≤ j ↔ k < i := by change k.val ≤ i.val - 1 ↔ k.val < i.val; omega
    simp [e]
  rw [← t]
  exact le_of_not_ge (fun v => b ((mem j).mpr v))

def lower (p : Point n) (q : Point 1) (i j : Fin (n+1)) : ℝ :=
  (if j < i then p.weights j else 0) + if j = i then q.weights 0 - before p i else 0

theorem lower_total (p : Point n) (q : Point 1) (i : Fin (n+1)) :
    ∑ j, lower p q i j = q.weights 0 := by
  simp only [lower,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold before
  ring

theorem lower_range {p : Point n} {q : Point 1} {i : Fin (n+1)}
    (x : before p i ≤ q.weights 0) (y : q.weights 0 ≤ before p i + p.weights i)
    (j : Fin (n+1)) : 0 ≤ lower p q i j ∧ lower p q i j ≤ p.weights j := by
  rcases lt_trichotomy j i with e|rfl|e
  · simp [lower,e,e.ne]
  · simp only [lower,lt_self_iff_false,↓reduceIte,zero_add]
    constructor <;> linarith
  simp [lower,e.not_gt,e.ne']

end Prism

end
end WeakUnits.Geometry
