module
public import WeakUnits.LabelledChange
public import WeakUnits.LambdaNaturality
public import WeakUnits.RealizationAdjunction

@[expose] public section

/-! # The marking universal property determines the realization on strict four-categories -/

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

/-- Only completeness, functoriality and the universal mapping-space
test are required. The target is allowed to have arbitrary homotopy
above the last dimension until the truncation is proved. -/
structure UniversalRealization where
  obj : source.Obj → Pre (theta 4)
  map : ∀ {A B}, source.Hom A B → Transform (obj A) (obj B)
  one : ∀ A, map (source.one A) = Transform.id (obj A)
  mul : ∀ {A B C} (f : source.Hom A B) (g : source.Hom B C),
    map (source.mul f g) = (map f).thenMap (map g)
  complete : ∀ A, CompleteSegal (obj A)
  name : ∀ A, Mor (FourNerve.nerve A.val) (restrict (site 4) (obj A))
  natural : ∀ {A B} (f : source.Hom A B),
    (name A).seq (arrow (site 4) (map f)) = (FourNerve.onNerve f.val).seq (name B)
  marked : ∀ A, ((FourNerve.marks A.val).valid (obj A)).has (name A).plain
  universal : ∀ A, Presents (FourNerve.marks A.val) (name A) (marked A)

namespace UniversalRealization
variable (R : UniversalRealization)

theorem comparison (A : source.Obj) :
    ∃ p : Transform (FourNerve.real A.val) (R.obj A),
      (insert (FourNerve.marks A.val)).seq (arrow (site 4) p) = R.name A ∧
      Pointwise p := by
  obtain ⟨p,h⟩ := (Realization.adjoints _ (R.complete A) _).mpr (R.marked A)
  exact ⟨p,h,(Realization.pointwise_iff _ (R.complete A) (R.marked A) h).mpr (R.universal A)⟩

theorem models (A : source.Obj) : Models (R.obj A) := by
  obtain ⟨p,_,h⟩ := R.comparison A
  exact (models_iff _).mpr ((Multi.truncated 4).stable
    ((models_iff _).mp (forward.obj A).property) (R.complete A) p h)

def object (A : source.Obj) : (spaces 4).Obj := ⟨R.obj A,R.models A⟩

theorem truncated (A : source.Obj) : Multi.Top (R.obj A) :=
  ((models_iff _).mp (R.models A)).2

end UniversalRealization

end
end WeakUnits.Theta.Direct
