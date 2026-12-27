module
public import WeakUnits.SquarePadding
public import WeakUnits.HomologySummand

@[expose] public section

/-! # A split infinite cyclic subgroup in the kernel of padding -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

open Panel Short Pasting Pasting.Integral

open Theta.Positive PureSite Native.FreeSource Native.Diagram Wiring.Address
open PureSite.Term (presentations change)

theorem summand :
    ∃ s : endsOf, ∃ i : Int → H₁ actual, ∃ r : H₁ actual → Int,
      Function.Injective i ∧ (∀ m n, i (m+n) = i m + i n) ∧
      (∀ x y, r (x+y) = r x + r y) ∧
      (∀ n, r (i n) = n) ∧
      (∀ n, push (splitting.to.thenMap (enlarge s)) (i n) = 0) := by
  obtain ⟨s⟩ := Ribbon.Construction.choose p seamless (Nat.le_of_eq two_branches.symm)
  exact ⟨s,detected.copies,detected.cocycle.pair,detected.injective,detected.additive,
    detected.cocycle.plus,detected.retract,fun n => (push_seq _ _ _).trans (killed s _)⟩

end
end WeakUnits.Cells.Plane.SquareExample
