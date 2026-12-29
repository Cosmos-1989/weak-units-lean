module
public import WeakUnits.ComparisonCylinder

@[expose] public section

/-! # A labelled replacement of the recursively unitalized target with a strict retraction -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

namespace Display
variable (P : Display A) (Q : Display B) (R : Display D)

theorem truncated_obj : (truncated n).contains P.obj :=
  (truncated n).stable ⟨A.val.complete .unit,top A⟩ P.complete P.compare P.weak

def cylinder : Comparisons.Cylinder (truncated n).contains P.compare :=
  Comparisons.build (Theory.truncated n) ⟨A.val.complete .unit,top A⟩ P.truncated_obj P.weak

def replacement : Replacement A :=
  ⟨P.cylinder.obj,P.cylinder.model.1,P.cylinder.inc,P.cylinder.mono,P.cylinder.weak⟩

abbrev back : Transform P.replacement.obj P.obj := P.cylinder.back
abbrev cap : Transform P.obj P.replacement.obj := P.cylinder.cap

theorem split : P.cap.thenMap P.back = Transform.id P.obj := P.cylinder.section_eq
theorem square : P.replacement.inc.thenMap P.back = P.compare := P.cylinder.leg

theorem label_back : P.replacement.label.seq (arrow (site n) P.back) = P.label :=
  (congrArg (fun f => (A.val.label .unit).seq (arrow (site n) f)) P.square).trans P.agrees

theorem replacement_presents : Pointwise P.back ∧ Pointwise P.cap ∧
    (∀ T : Pre (theta n), CompleteSegal T →
      TrivialFibration (Realization.test (A.val.marks .unit) P.replacement.label
        P.replacement.valid T)) :=
  ⟨P.cylinder.projects,P.cylinder.weak_cap,fun _ k => P.replacement.restricts k⟩

end Display
end
end WeakUnits.Cells.Native.Globular
