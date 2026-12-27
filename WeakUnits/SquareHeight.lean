module
public import WeakUnits.SquareStrand
public import WeakUnits.DivisionOrder

@[expose] public section

/-! # Every proper division has two or three rows -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Panel

theorem rows {X : (theta 1).Obj} (s : Strip Box X)
    {n : Nat} (h : 0 < n) (k : n ≤ Shape.len X) (e : spans (portion s h k)) :
    n ≤ focus.count (portion s h k) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|u
    · exact touches _ e
    have t := portion_last s u k
    obtain ⟨a,b⟩ := together t e
    rw [focus.add t]
    exact Nat.add_le_add (ih u _ a) (touches _ b)

abbrev Vertex := Division word

theorem size (d : Vertex) : 2 ≤ d.shape.outer.len ∧ d.shape.outer.len ≤ 3 := by
  have t := rows d.labels d.shape.positive (Nat.le_refl _)
  change (spans (result d.shape d.labels) → d.shape.outer.len ≤ focus.count (result d.shape d.labels)) at t
  rw [d.value,three] at t
  exact ⟨d.size,t covers⟩

theorem flat {x y z : Vertex} (h : Division.le x y) (k : Division.le y z) :
    x = y ∨ y = z := by
  by_cases t : y.shape.outer.len ≤ x.shape.outer.len
  · exact Or.inl (Division.by_size h t)
  exact Or.inr (Division.by_size k (by have := (size x).1; have := (size z).2; omega))

end
end WeakUnits.Cells.Plane.SquareExample
