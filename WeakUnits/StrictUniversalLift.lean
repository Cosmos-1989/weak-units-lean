module
public import WeakUnits.PrescribedLiftEquivalences
public import WeakUnits.StrictConePoint
public import WeakUnits.ComparisonRestriction

@[expose] public section

/-! # A strict comparison that preserves the positive labelling -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Outer (CompleteSegal)
open Realization (Pointwise Presents insert)
open Realization.Lambda (link)
namespace UniversalRealization
variable (R : UniversalRealization)
open Pasting (Simp Map)

structure Strict where
  change : Change forward R.functor
  name : ∀ A, (insert (FourNerve.marks A.val)).seq (arrow (site 4) (change.val A)) = R.name A

variable {R} (w : R.Strict) {A B C D : source.Obj}

def pointOf {f : source.Hom A B} {p : Transform (FourNerve.real A.val) (R.obj B)}
    (h : R.over f p) : (R.lifts f).obj 0 :=
  ⟨p.plain,(Subtype.ext (congrArg Mor.plain h) :
    (Realization.project (FourNerve.marks A.val) (R.obj B)).app p.plain =
      R.base f).trans (((FourNerve.marks A.val).valid (R.obj B)).toSimp.constant_zero _).symm⟩

namespace Strict
def choice (f : source.Hom A B) : (R.lifts f).obj 0 := pointOf (R.post_over f (w.name A))

theorem natural (f : source.Hom A B) :
    (FourNerve.action f.property).thenMap (w.change.val B) =
      (w.change.val A).thenMap (R.map f) := w.change.natural f

theorem square (l : source.Hom A B) (f : source.Hom B C) (r : source.Hom C D) :
    (FourNerve.action l.property).thenMap
      (((w.change.val B).thenMap (R.map f)).thenMap (R.map r)) =
      (w.change.val A).thenMap (R.map (source.mul (source.mul l f) r)) := by
  rw [R.mul,R.mul]
  exact congrArg (fun p : Transform (FourNerve.real A.val) (R.obj B) =>
    (p.thenMap (R.map f)).thenMap (R.map r)) (w.natural l)

theorem compatible (l : source.Hom A B) (f : source.Hom B C) (r : source.Hom C D)
    {g : source.Hom A D} (e : g = source.mul (source.mul l f) r) :
    (R.cut l f r e).app (w.choice f) = w.choice g := by
  subst g
  exact Subtype.ext (congrArg Transform.plain (w.square l f r))

end Strict

end UniversalRealization
end
end WeakUnits.Theta.Direct
