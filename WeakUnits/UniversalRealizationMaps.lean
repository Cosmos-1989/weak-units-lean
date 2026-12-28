module
public import WeakUnits.UniversalRealization

@[expose] public section

/-! # Detecting cellwise equivalences for every universal realization -/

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

/-- Compare all objects by the functorial marked completion so that
the squares commute strictly before localization. -/
def leg (A : source.Obj) :
    Transform (FourNerve.real A.val) (Realization.Lambda.obj (R.obj A)) :=
  link (FourNerve.marks A.val) (R.complete A) (R.name A) (R.marked A)

theorem pointwise (A : source.Obj) : Pointwise (R.leg A) :=
  (Realization.Lambda.push_test _ (R.complete A) _ _).mpr (R.universal A)

variable {A B : source.Obj} (f : source.Hom A B)

theorem square :
    (R.leg A).thenMap (Realization.Lambda.map (R.map f)) =
      (FourNerve.action f.property).thenMap (R.leg B) :=
  Realization.Lambda.link_square _ _ _ _ _ _ _ _ (FourNerve.marked f.property) _ (R.natural f)

theorem iff_link : Pointwise (R.map f) ↔ Pointwise (FourNerve.action f.property) := by
  have e : Pointwise (R.map f) ↔ Pointwise (Realization.Lambda.map (R.map f)) :=
    (Iff.intro Pointwise.local (fun h => h.pointwise (R.complete A) (R.complete B))).trans
      (Realization.Lambda.detects _)
  rw [e]
  constructor
  · intro h t
    apply HEquiv.cancel_right (R.pointwise B t)
    rw [← show _ = ((FourNerve.action f.property).val t).thenMap ((R.leg B).val t)
      from congrArg (fun p => p.val t) (R.square f)]
    exact (R.pointwise A t).comp (h t)
  intro h t
  apply HEquiv.cancel_left (R.pointwise A t)
  rw [show ((R.leg A).val t).thenMap ((Realization.Lambda.map (R.map f)).val t) = _
    from congrArg (fun p => p.val t) (R.square f)]
  exact (h t).comp (R.pointwise B t)

theorem detects_map :
    (spaces 4).weak (a := R.object A) (b := R.object B) (R.map f) ↔ source.weak f :=
  (weak_iff (X := R.object A) (Y := R.object B) _).trans ((R.iff_link f).trans
    ((weak_iff (X := forward.obj A) (Y := forward.obj B) (forward.map f)).symm.trans
      (detects.1 f)))

def functor : RelFun source (spaces 4) where
  obj := R.object
  map := R.map
  one := R.one
  mul := R.mul
  weak f := (R.detects_map f).mpr

end UniversalRealization
end
end WeakUnits.Theta.Direct
