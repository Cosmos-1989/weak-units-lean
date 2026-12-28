module
public import Geometry.DirectCylinderChange
public import Geometry.CylinderLabel
public import WeakUnits.UniversalPresentation

@[expose] public section

/-! # The cylinder unit satisfies all the hypotheses of a universal realization -/

namespace WeakUnits.Geometry.Localization.Wreath.Cylinders
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Change)
open Theta Theta.Site Theta.Positive
open Theta.Direct (spaces space_laws space_ids backward)
open WeakUnits.Cells WeakUnits.Cells.Algebraic WeakUnits.Cells.Native
open Sites.MarkedCompletion
open scoped WeakUnits.Geometry.Strings

/-- On the strict algebraic source the universal labelling is exactly
the left Kan unit followed by inclusion into the completed cylinder. -/
def model : Direct.UniversalRealization where
  obj A := (functor.obj A).val
  map := functor.map
  one := functor.one
  mul := functor.mul
  complete A := ((Direct.models_iff _).mp (functor.obj A).property).1
  name A := label (FourNerve.marks A.val)
  natural f := natural_label (FourNerve.marked f.property)
  marked A := labelled (FourNerve.marks A.val)
  universal A := presents (FourNerve.marks A.val)

theorem same : model.functor = functor := rfl

theorem on_unit (A : source.Obj) :
    ((Forms.thetaForms 4).eta (FourNerve.nerve A.val)).seq
      (Positive.arrow (site 4) (Sites.readMap (unit (FourNerve.marks A.val)))) =
      model.name A :=
  unit_label (FourNerve.marks A.val)

theorem on_cells (A : source.Obj) :
    Direct.Induced (label (FourNerve.marks A.val)) (model.labels A) :=
  model.induced A

theorem labels_eq (A : source.Obj) :
    model.labels A = (Direct.GlobeLabels.canonical A.property).along
      (X := Direct.forward.obj A) (Y := functor.obj A)
      (toCylinders.val A) (toCylinders.weak A) :=
  Direct.Induced.unique (on_cells A)
    ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem presentation : Direct.Presentation functor backward :=
  model.presentation

end
end WeakUnits.Geometry.Localization.Wreath.Cylinders
