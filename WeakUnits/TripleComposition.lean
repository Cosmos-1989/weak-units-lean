module
public import WeakUnits.InternalTriples

@[expose] public section

/-! # Evaluating the horizontal composite and its middle factor under the strict nerve -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

variable {A : Enriched V} {a b c d : A.Obj}

namespace Reading
variable (R : Reading D x F) (p : Pairing F) (t : Triple F A)

theorem arranged_middle :
    R.suspended.unpack A ((D.tests.columns A).nerve.res (central x) (R.arranged t)) = t.middle :=
  (congrArg R.slot (middle_at (R.arranged t))).trans (R.slot_label t.middle)

theorem total_label :
    arrowAt (D.tests.columns A) ((R.arranged t).res (entire x)) = R.label (t.total p) := by
  refine (total_at (R.arranged t)).trans ?_
  let a := R.name t.first
  let b := R.name t.second
  let c := R.name t.third
  refine (congrArg (D.tests.combine A (D.tests.col A a)) (D.tests.combine_col A b c)).trans ?_
  refine (D.tests.combine_col A a (A.mul b c)).trans ?_
  exact congrArg (D.tests.col A)
    ((name_mul R p t.first (horizontal p t.second t.third)).trans
      (congrArg (A.mul a) (name_mul R p t.second t.third))).symm

theorem arranged_total :
    R.suspended.unpack A ((D.tests.columns A).nerve.res (entire x) (R.arranged t)) = t.total p :=
  (congrArg R.slot (R.total_label p t)).trans (R.slot_label _)

variable (f : (next V).Hom ((D.tests.step D.dense).shape (rep x 3)) A)

def factors : Triple F A := R.triple ((D.tests.step D.dense).read f)

def composeName : (next V).Hom ((D.tests.step D.dense).shape (rep x 3)) A :=
  (D.tests.step D.dense).factor (R.arranged t)

theorem factors_compose : R.factors (R.composeName t) = t :=
  (congrArg R.triple ((D.tests.step D.dense).read_factor _)).trans (R.triple_arranged t)

theorem compose_factors : R.composeName (R.factors f) = f :=
  (congrArg (D.tests.step D.dense).factor (R.arranged_triple _)).trans
    ((D.tests.step D.dense).factor_read _)

theorem factors_middle :
    R.suspended.read ((next V).mul ((D.tests.step D.dense).on (central x)) f) =
      (R.factors f).middle := by
  refine (congrArg (R.suspended.unpack A) ((D.tests.step D.dense).read_pre _ f)).trans ?_
  refine Eq.trans ?_ (R.arranged_middle (R.factors f))
  exact congrArg (fun u => R.suspended.unpack A ((D.tests.columns A).nerve.res (central x) u))
    (R.arranged_triple _).symm

theorem factors_total :
    R.suspended.read ((next V).mul ((D.tests.step D.dense).on (entire x)) f) =
      (R.factors f).total p := by
  refine (congrArg (R.suspended.unpack A) ((D.tests.step D.dense).read_pre _ f)).trans ?_
  refine Eq.trans ?_ (R.arranged_total p (R.factors f))
  exact congrArg (fun u => R.suspended.unpack A ((D.tests.columns A).nerve.res (entire x) u))
    (R.arranged_triple _).symm

end Reading
end
end WeakUnits.StrictTower.Globes
