module
public import WeakUnits.RealizationLiftSpace

@[expose] public section

/-! # Equivalence detection on the entire lift space of each arrow -/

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
open Pasting.Fillers (Acyclic)
variable {A B : source.Obj} (f : source.Hom A B)

theorem over_iff {p : Transform (FourNerve.real A.val) (R.obj B)} (e : R.over f p) :
    Pointwise p ↔ source.weak f := by
  obtain ⟨u,h,w⟩ := R.comparison A
  have q : Pointwise p ↔ Pointwise (u.thenMap (R.map f)) :=
    (Realization.pointwise_iff _ (R.complete B) (R.valid f) e).trans
      (Realization.pointwise_iff _ (R.complete B) (R.valid f) (R.post_over f h)).symm
  have k : Pointwise (R.map f) ↔ source.weak f :=
    (weak_iff (X := R.object A) (Y := R.object B) (R.map f)).symm.trans (R.detects_map f)
  exact q.trans ((Iff.intro (fun a t => HEquiv.cancel_left (w t) (a t))
    (fun b t => (w t).comp (b t))).trans k)

theorem vertex_iff (t : (R.lifts f).obj 0) :
    Pointwise (Transform.forget t.val) ↔ source.weak f :=
  R.over_iff f (R.vertex f t)

theorem over_identity (t : (R.lifts (source.one A)).obj 0) :
    (insert (FourNerve.marks A.val)).seq (arrow (site 4) (Transform.forget t.val)) =
      R.name A := by
  refine (R.vertex _ t).trans ?_
  change (FourNerve.onNerve (StrictMap.ident A.val)).seq (R.name A) = _
  rw [FourNerve.onNerve_id]
  rfl

end UniversalRealization
end
end WeakUnits.Theta.Direct
