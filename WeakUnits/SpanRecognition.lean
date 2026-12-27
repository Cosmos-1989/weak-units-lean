module
public import WeakUnits.RectangularSpans

@[expose] public section

/-! # Recognition and uniqueness for labellings presented by spans -/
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

namespace Span
variable {D : Span U Y} {u v : Label U Y} (k : ∀ a, CompleteSegal (Y a))

def Factors (D : Span U Y) (j : ∀ a, Transform (U.real a) (Y a)) :=
  D.Represents (restrictLabel (U := U) (Y := Y)
    (fun a => (U.label a).seq (arrow (site n) (j a))))

variable {j b : ∀ a, Transform (U.real a) (Y a)}
include k

theorem factors : D.Factors j ↔ Induces (D.label k) j :=
  ⟨fun h => Represents.unique k h (D.labels k),fun h =>
    (D.labels k).transfer (fun a => (h a).symm)⟩

theorem Factors.unique (e : D.Factors j) (h : D.Factors b) (a) :
    ((U.real a).maps (Y a)).cls (j a).plain = ((U.real a).maps (Y a)).cls (b a).plain :=
  Induces.unique k ((factors k).mp e) ((factors k).mp h) a

variable (t : ∀ a, Top (Y a)) (c : Covered (D.label k))
include t c

theorem recognize : U.Recursive ∧ ∃ j : ∀ a, Transform (U.real a) (Y a),
    (∀ a, Realization.Pointwise (j a)) ∧ D.Factors j := by
  obtain ⟨r,j,h,p⟩ := recognition k t c
  exact ⟨r,j,h,(factors k).mpr p⟩

theorem Factors.pointwise (e : D.Factors j) (a) : Realization.Pointwise (j a) :=
  Induces.pointwise k t c ((factors k).mp e) a

end Span
end Rectangular
end
end WeakUnits.Cells.Native.Recognition
