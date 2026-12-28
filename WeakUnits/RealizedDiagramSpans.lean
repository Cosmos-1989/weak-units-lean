module
public import WeakUnits.CommonDiagramTarget
public import WeakUnits.SingleRefinement

@[expose] public section

/-! # From an arbitrary zigzag of realizations to a single strict span -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun DiagramSpan Zigzag Change)
open Rewriting.Construction.Tower.Replacement
open Theta Theta.Indexed
noncomputable section
variable {I : Relative.{0,0}} {X Y Z : RelFun I models} {A B : RelFun I source}

theorem span_of_realized (h : Zigzag (A.follow realize) (B.follow realize)) :
    DiagramSpan A B := by
  let U : Fin 2 → RelFun I source :=
    Fin.cases A (Fin.cases B (fun i => Fin.elim0 i))
  have k : ∀ j, Zigzag (A.follow realize) ((U j).follow realize) :=
    Fin.cases (.refl _) (Fin.cases h (fun i => Fin.elim0 i))
  obtain ⟨M,g⟩ := recognized_diagrams U (A.follow realize) k
  exact ⟨M,g 0,g 1⟩

theorem span_iff_realized :
    DiagramSpan A B ↔ Zigzag (A.follow realize) (B.follow realize) :=
  ⟨fun h => h.zigzag.post realize,span_of_realized⟩

theorem span_iff_zigzag : DiagramSpan A B ↔ Zigzag A B :=
  ⟨DiagramSpan.zigzag,fun h => span_of_realized (h.post realize)⟩

theorem single_refinement : Ordinary.SingleRefinement source :=
  fun t => span_iff_zigzag.mpr t

/-- The whole diagram admits a strict representative, unique up to
one common refinement. -/
theorem representative_diagram (X : RelFun I models) :
    Zigzag X ((X.follow choose).follow realize) ∧
    ∀ A : RelFun I source, Zigzag X (A.follow realize) ↔ DiagramSpan A (X.follow choose) :=
  single_refinement.represent theta_diagrams X

end
end WeakUnits.Cells.Algebraic
