module
public import WeakUnits.ArmsGrading
public import WeakUnits.SquareSummand

@[expose] public section

/-! # The obstruction of Example 10.2 and the same padding as in relative comparison -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

open Panel Short Pasting Pasting.Integral

open Theta.Positive PureSite Native.FreeSource Native.Diagram Wiring.Address
open PureSite.Term (presentations change)

open Paths.Arms

abbrev optimalMap (s : Selection p) := splitting.to.thenMap (Bar.induced (change s.subst.nerve tagged))

/-- In the concrete square the optimal substitution at height 11 kills
the whole first homology, including the copy of the integers, while
every proper factor of its image is available at a strictly earlier stage. -/
theorem optimal_square :
    cls detected.cycle ≠ 0 ∧
    ∃ s : Selection p, s.pivot.M = 11 ∧
      exterior width (readDisk s.expanded) = exterior width (readDisk p) ∧
      (∀ u : H₁ actual, push (optimalMap s) u = 0) ∧
      ∀ ⦃q⦄, Term.Factor (pureNerve (two (Ribbon.Adjoin (Tagged Box)))) q s.expanded →
        Paths.order (grade width (readDisk q)) (grade width (readDisk p)) := by
  obtain ⟨s,⟨j,h⟩,_,_,_,_,e,t⟩ := lemma_10_3 (p := p) seamless (Nat.le_of_eq two_branches.symm)
  refine ⟨nontrivial,s,s.amount.trans length,e,?_,t⟩
  intro u
  exact (push_seq _ _ _).trans (contract_zero h _)

end
end WeakUnits.Cells.Plane.SquareExample
