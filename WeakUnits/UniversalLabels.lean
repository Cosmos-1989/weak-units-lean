module
public import WeakUnits.InducedGlobeLabels

@[expose] public section

/-! # The unique system of cell labels read by any universal realization -/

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

/-- All lifts of the marked label give the same nested system,
including their endpoint data. -/
theorem unique_labels (A : source.Obj) :
    ∃ l : GlobeLabels A.val (R.obj A), Induced (R.name A) l ∧
      ∀ m, Induced (R.name A) m → m = l := by
  obtain ⟨p,e,w⟩ := R.comparison A
  let l := (GlobeLabels.canonical A.property).along
    (X := forward.obj A) (Y := R.object A) p
    ((weak_iff (X := forward.obj A) (Y := R.object A) p).mpr w)
  have h : Induced (R.name A) l := by
    rw [← e]
    exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  exact ⟨l,h,fun _ k => k.unique h⟩

def labels (A : source.Obj) : GlobeLabels A.val (R.obj A) :=
  Classical.choose (R.unique_labels A)

theorem induced (A : source.Obj) : Induced (R.name A) (R.labels A) :=
  (Classical.choose_spec (R.unique_labels A)).1

theorem on_name {A B : source.Obj} (f : source.Hom A B) (t : (theta 4).Obj)
    (x : ((FourNerve.nerve A.val).obj t).obj 0)
    {y : ((FourNerve.nerve B.val).obj t).obj 0}
    (d : ((FourNerve.onNerve f.val).val t).app x = y) :
    ((R.map f).val t).app (((R.name A).val t).app x) = ((R.name B).val t).app y := by
  subst y
  exact congrArg (fun r : Mor (FourNerve.nerve A.val) (restrict (site 4) (R.obj B)) =>
    (r.val t).app (m := 0) x) (R.natural f)

end UniversalRealization
end
end WeakUnits.Theta.Direct
