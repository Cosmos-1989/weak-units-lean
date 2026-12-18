module
public import WeakUnits.RepresentativePresentation

@[expose] public section

/-! # The comparison of the completed positive realization with its original target -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Theta.Disks (globes)
open Outer (CompleteSegal)
open Family.Mark (ValueTest step_display represents)
variable (c : Outer.Rezk X)

open Realization
open Pasting (HEquiv)
include c

theorem realization_equivalence : Pointwise (U.compare c) :=
  (U.comparison_iff c).mpr (U.presents c)

theorem zigzag_equivalence : Pointwise (send U.firstLeg) ∧ Pointwise (U.rightLeg c) ∧
    Pointwise (Lambda.unit X) :=
  ⟨U.first_pointwise,(U.right_test c).mpr (U.presents c),Lambda.pointwise (U.targetComplete c)⟩

theorem rectangular_test (T : Pre (theta 4)) (k : Outer.CompleteSegal T) :
    HEquiv ((test U.marks U.labelling (U.marked c) T).thenMap
      (Theta.Disks.comparison U.marks T)) :=
  (U.test_on_rectangles c).mp (U.local_adjoint c) T k

theorem pure_test (T : Pre (theta 4)) (k : Outer.CompleteSegal T) :
    HEquiv ((test U.marks U.labelling (U.marked c) T).thenMap
      ((PureSite.includeStrict U.marks T).thenMap (PureSite.down U.marks T))) :=
  (U.test_on_pure c).mp (U.local_adjoint c) T k
end
end Representative
end WeakUnits.Rewriting.Construction
