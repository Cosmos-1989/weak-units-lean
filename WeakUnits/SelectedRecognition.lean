module
public import WeakUnits.SelectedRectangularSpan

@[expose] public section

/-! # Proof of representation through the rectangular span of the selected grids -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)
open Theta.Positive
noncomputable section
open Native Native.FourNerve
open Family.Mark (fibres)
open Native.Recognition (Covers)

open Native.Recognition.Rectangular (Span Covered restrictLabel)
open Rect (rho)

variable (c : Outer.Rezk X)

theorem span_covered : Covered (U.nativeSpan.label (fun _ => U.targetComplete c)) :=
  (Span.Represents.test (fun _ => U.targetComplete c) U.presents_label).mpr
    ((Recognition.Rectangular.strict (fun _ => U.targetComplete c) U.nativeLabel).mpr
      (U.covers₀ c))

include c in
theorem from_span :
    (FourNerve.tower U.model).Recursive ∧ ∃ j : ∀ a, Transform
      ((FourNerve.tower U.model).real a) X,
      (∀ a, Realization.Pointwise (j a)) ∧ U.nativeSpan.Factors j :=
  Span.recognize (fun _ => U.targetComplete c) (fun _ => U.truncated) (U.span_covered c)

include c in
theorem strict_comparison :
    (FourNerve.tower U.model).Recursive ∧ ∃ j : ∀ a, Transform
      ((FourNerve.tower U.model).real a) X,
      (∀ a, Realization.Pointwise (j a)) ∧ U.nativeSpan.Factors j ∧
      ∀ a, ((FourNerve.tower U.model).label a).seq (arrow (site 4) (j a)) = U.nativeLabel a := by
  obtain ⟨d,t⟩ := Recognition.realization (q := U.nativeLabel) (fun _ => U.targetComplete c)
    (fun _ => U.truncated) (U.covers₀ c)
  let j := fun a => (t a).choose
  have e : (fun a => ((FourNerve.tower U.model).label a).seq (arrow (site 4) (j a))) =
      U.nativeLabel := funext fun a => (t a).choose_spec.2
  refine ⟨d,j,fun a => (t a).choose_spec.1,?_,fun a => (t a).choose_spec.2⟩
  unfold Span.Factors
  rw [e]
  exact U.presents_label

end
end Representative
end WeakUnits.Rewriting.Construction
