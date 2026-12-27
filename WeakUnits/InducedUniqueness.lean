module
public import WeakUnits.CoherentRecognition
public import WeakUnits.ClosedComponents

@[expose] public section

/-! # The component of a comparison is determined by its coherent labelling -/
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

theorem faithful {P : Space (site n)} (A : Marking (globes n) P)
    {X : Pre (theta n)} (c : CompleteSegal X) {j l : Transform (Realization.realize A) X}
    (e : (P.maps (restrict (site n) X)).cls
      ((Realization.insert A).seq (arrow (site n) j)).plain =
     (P.maps (restrict (site n) X)).cls
      ((Realization.insert A).seq (arrow (site n) l)).plain) :
    ((Realization.realize A).maps X).cls j.plain = ((Realization.realize A).maps X).cls l.plain := by
  apply (Pasting.HEquiv.of_trivial (Realization.lifting A c)).one
  apply Pasting.ComponentsOf.Closed.one (S := A.valid X) (fun e => A.components e)
  exact e

variable {j l : ∀ a, Transform (U.real a) (Y a)}

include k

theorem Induces.unique (r : Induces v j) (s : Induces v l) (a) :
    ((U.real a).maps (Y a)).cls (j a).plain = ((U.real a).maps (Y a)).cls (l a).plain := by
  apply faithful (U.marks a) (k a)
  exact (restrict_iff (U := U) (q := fun a => (U.label a).seq (arrow (site n) (j a)))
    (p := fun a => (U.label a).seq (arrow (site n) (l a))) k).mp
      (fun a => (r a).trans (s a).symm) a

include t z in
theorem Induces.pointwise (s : Induces v j) (a) : Realization.Pointwise (j a) := by
  obtain ⟨_,l,p,r⟩ := recognition k t z
  exact fun x => Pasting.HEquiv.transport (Realization.at_shape (Induces.unique k r s a) x) (p a x)

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
