module
public import WeakUnits.RealizedDiagramSpans
public import WeakUnits.CellLocalizations

@[expose] public section

/-! # Strict diagram spans for the recursive source and the cell tests in dimension four -/

namespace WeakUnits.Cells.Native
open Ordinary (Relative RelFun DiagramSpan Zigzag SingleRefinement)
open Rewriting.Construction.Tower.Replacement (withHoms models)
noncomputable section
variable {I : Relative.{0,0}}

theorem four_refinement : SingleRefinement withHoms :=
  Algebraic.single_refinement.retract
    (F := Algebraic.fromRecursive) (G := Algebraic.toRecursive) rfl

theorem Globular.single_refinement : SingleRefinement (Globular.source 4) :=
  four_refinement.retract FourNerve.iso.inv_forward

theorem CellModel.single_refinement : SingleRefinement (CellModel.source 4) :=
  Globular.single_refinement.retract CellModel.to_of

namespace CellModel
variable {A B : RelFun I (source 4)}

/-- A single DK span, natural on the entire diagram, suffices in
all three presentations. The diagram index may itself be marked. -/
theorem span_iff_realized :
    DiagramSpan A B ↔ Zigzag (A.follow realization) (B.follow realization) :=
  single_refinement.through theta_diagrams

theorem span_iff_folded :
    DiagramSpan A B ↔ Zigzag (A.follow folded) (B.follow folded) :=
  single_refinement.through folded_diagrams

theorem span_iff_tamsamani :
    DiagramSpan A B ↔ Zigzag (A.follow toSets) (B.follow toSets) :=
  single_refinement.through sets_diagrams

theorem section_span (A : RelFun I (source 4)) :
    DiagramSpan A ((A.follow realization).follow fromTheta) :=
  single_refinement.round_trip theta_diagrams A

theorem representative (X : RelFun I models) :
    Zigzag X ((X.follow fromTheta).follow realization) ∧
    ∀ A : RelFun I (source 4), Zigzag X (A.follow realization) ↔ DiagramSpan A (X.follow fromTheta) :=
  single_refinement.represent theta_diagrams X

end CellModel

end
end WeakUnits.Cells.Native
