module
public import WeakUnits.CanonicalCoverage
public import WeakUnits.InducedUniqueness

@[expose] public section

/-! # Recursive towers are exactly the towers admitting covered coherent labellings -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Labels.Joint (individual Dense)
open Rect.Multi (Top)
variable {U : Tower w S n} {Y : B → Pre (theta n)}

namespace Rectangular
open Rect (rho)
open PositiveFamily (LabelsAt Test)

variable {v : Label U Y} (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (z : Covered v)

def own (U : Tower w S n) : Label U U.real := restrictLabel U.label

def via (U : Tower w S n) (j : ∀ a, Transform (U.real a) (Y a)) : Label U Y :=
  restrictLabel (U := U) (fun a => (U.label a).seq (arrow (site n) (j a)))

theorem self (r : U.Recursive) : Covered (own U) :=
  (strict U.complete U.label).mpr (canonical r)

theorem recursive_iff (U : Tower w S n) :
    U.Recursive ↔ ∃ Y : B → Pre (theta n), (∀ a, CompleteSegal (Y a)) ∧
      (∀ a, Top (Y a)) ∧ ∃ v : Label U Y, Covered v :=
  ⟨fun r => ⟨U.real,U.complete,truncated r,own U,self r⟩,by
    rintro ⟨Y,k,t,u,s⟩
    exact (recognition k t s).1⟩

variable {j : ∀ a, Transform (U.real a) (Y a)}

include k

theorem Induces.covered (e : Induces v j) (r : U.Recursive) (h : ∀ a, Realization.Pointwise (j a)) :
    Covered v :=
  (representative_iff k e).mpr ((covers_equiv U.label _ j (fun _ => rfl)
    U.complete k h).mp (canonical r))

include t

theorem Induces.iff (e : Induces v j) : Covered v ↔ U.Recursive ∧
    ∀ a, Realization.Pointwise (j a) :=
  ⟨fun z => ⟨(recognition k t z).1,Induces.pointwise k t z e⟩,fun h =>
    Induces.covered k e h.1 h.2⟩

theorem via_iff (j : ∀ a, Transform (U.real a) (Y a)) :
    Covered (via U j) ↔ U.Recursive ∧ ∀ a, Realization.Pointwise (j a) :=
  Induces.iff k t (j := j) (fun _ => rfl)

theorem covered_iff : Covered v ↔ U.Recursive ∧ ∃ j : ∀ a, Transform (U.real a) (Y a),
    (∀ a, Realization.Pointwise (j a)) ∧ Induces v j :=
  ⟨recognition k t,by
    rintro ⟨r,j,h,e⟩
    exact Induces.covered k e r h⟩

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
