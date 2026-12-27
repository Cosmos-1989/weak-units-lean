module
public import WeakUnits.RectangularSpans
public import WeakUnits.CoherentNaturality

@[expose] public section

/-! # Invariance of the component tests under refinements of the input span -/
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

structure Refines (D E : Span U Y) where
  map : ∀ a, Mor (D.apex a) (E.apex a)
  left : ∀ a, (map a).seq (E.left a) = D.left a
  right : ∀ a, (map a).seq (E.right a) = D.right a

variable {E : Span U Y} (s : Refines D E)
include s

theorem Refines.pull (r : E.Represents v) : D.Represents v := by
  intro a
  let t := (Ran.contramap (s.map a) (row (Y a))).induce
  unfold pullback incoming
  rw [← s.left,← s.right]
  exact congrArg t.components (r a)

include k

theorem Refines.same : Same (D.label k) (E.label k) :=
  Represents.unique k (D.labels k) (s.pull (E.labels k))

theorem Refines.test : Covered (D.label k) ↔ Covered (E.label k) :=
  invariant k (Refines.same k s)

theorem Refines.represents : D.Represents v ↔ E.Represents v :=
  ⟨fun r => (E.labels k).transfer (Represents.unique k (s.pull (E.labels k)) r),s.pull⟩

end Span
end Rectangular
end
end WeakUnits.Cells.Native.Recognition
