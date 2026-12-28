module
public import Geometry.DirectThetaPresentation
public import Geometry.CylinderDetection

@[expose] public section

/-! # The literal mapping-cylinder functor on the independent Θ₄-tests -/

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

/-- Evaluate the completed double mapping cylinder on the FourNerve.marked positive
nerve of the strict source. -/
def value (A : source.Obj) : (spaces 4).Obj :=
  ⟨Sites.read (completed (FourNerve.marks A.val)),(Direct.models_iff _).mpr
    ⟨(Sites.complete_iff _).mp (Sites.MarkedCompletion.complete (FourNerve.marks A.val)),
      (Sites.truncated_iff _).mp ((truncated (FourNerve.marks A.val)).mpr
        ((Direct.models_iff _).mp (Direct.forward.obj A).property).2)⟩⟩

def arrow {A B : source.Obj} (f : source.Hom A B) :
    (spaces 4).Hom (value A) (value B) :=
  Sites.readMap (send (FourNerve.marked f.property))

theorem weak_iff {A B : source.Obj} (f : source.Hom A B) :
    (spaces 4).weak (arrow f) ↔ (spaces 4).weak (Direct.forward.map f) :=
  (Direct.weak_iff (X := value A) (Y := value B) (arrow f)).trans
    (((Sites.pointwise_fibrant _ (fixed (FourNerve.marks A.val)) (fixed (FourNerve.marks B.val))).symm.trans
      (detects (FourNerve.marked f.property))).trans
        (Direct.weak_iff (X := Direct.forward.obj A) (Y := Direct.forward.obj B) (Direct.forward.map f)).symm)

def functor : RelFun source (spaces 4) where
  obj := value
  map := arrow
  one A := by
    change Sites.readMap (send (FourNerve.marked (StrictMap.unital_id A.val))) = _
    rw [show FourNerve.marked (StrictMap.unital_id A.val) = Marking.Hom.unit (FourNerve.marks A.val) from
      Marking.Hom.ext (FourNerve.onNerve_id A.val),send_id]
    rfl
  mul f g := by
    change Sites.readMap (send (FourNerve.marked (StrictMap.unital_seq f.property g.property))) = _
    rw [show FourNerve.marked (StrictMap.unital_seq f.property g.property) =
      (FourNerve.marked f.property).seq (FourNerve.marked g.property) from
        Marking.Hom.ext (FourNerve.onNerve_seq f.val g.val),send_comp]
    rfl
  weak f h := (weak_iff f).mpr (Direct.forward.weak f h)

end
end WeakUnits.Geometry.Localization.Wreath.Cylinders
