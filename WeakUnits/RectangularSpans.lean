module
public import WeakUnits.GlobularRecognition
public import WeakUnits.EndCoefficients

@[expose] public section

/-! # Rectangular spans with a backwards pointwise equivalence define coherent labellings -/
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

structure Span (U : Tower w S n) (Y : B → Pre (theta n)) where
  apex : B → Space (Rect.axes n)
  left : ∀ a, Mor (apex a) ((U.nerve a).pull (rho n))
  right : ∀ a, Mor (apex a) (row (Y a))
  weak : ∀ a, (left a).Weak

namespace Span
variable (D : Span U Y) {u v : Label U Y} (k : ∀ a, CompleteSegal (Y a))

abbrev endAt (a : B) := Ran.derived (D.apex a) (row (Y a))

abbrev pullback (a : B) : Pasting.Map (maps (U.nerve a) (Y a)) (D.endAt a) :=
  (Ran.contramap (D.left a) (row (Y a))).induce

abbrev incoming (a : B) : (D.endAt a).obj 0 :=
  (Ran.asDerived _ _).app (D.right a).plain

def Represents (u : Label U Y) := ∀ a,
  (D.endAt a).cls ((D.pullback a).app (u a)) = (D.endAt a).cls (D.incoming a)

include k in
theorem equivalence (a) : Pasting.HEquiv (D.pullback a) :=
  Ran.pre_equiv (D.weak a) (fun _ => object_kan (k a).fibrant.injective _)

include k in
theorem represents : ∃ u, D.Represents u :=
  let z := fun a => (D.equivalence k a).onto (D.incoming a)
  ⟨fun a => (z a).choose,fun a => (z a).choose_spec⟩

def label : Label U Y := (D.represents k).choose

theorem labels : D.Represents (D.label k) := (D.represents k).choose_spec

variable {D}

include k in
theorem Represents.unique (r : D.Represents u) (s : D.Represents v) : Same u v :=
  fun a => (D.equivalence k a).one ((r a).trans (s a).symm)

theorem Represents.transfer (r : D.Represents u) (e : Same u v) : D.Represents v :=
  fun a => (congrArg (D.pullback a).components (e a).symm).trans (r a)

include k in
theorem Represents.test (r : D.Represents u) :
    Covered (D.label k) ↔ Covered u :=
  invariant k (Represents.unique k (D.labels k) r)

end Span
end Rectangular
end
end WeakUnits.Cells.Native.Recognition
