module
public import WeakUnits.SelectedRecognition

@[expose] public section

/-! # Theorem 1.1 from the rectangular recognition criterion and the selected generators -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
noncomputable section
open Rewriting.Construction (Representative)
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (Top)
variable {X : Pre (theta 4)}

/-- The four layers are the selected cells closed under all matching products.
Their admissibility is deduced from the span, with no marking assumption. -/
def selected (k : CompleteSegal X) (t : Top X) : Model 4 :=
  let V := Representative.build k.fibrant t
  ⟨FourNerve.tower V.model,(V.from_span k.complete).1⟩

theorem selected_comparison (k : CompleteSegal X) (t : Top X) :
    ∃ j : Transform ((selected k t).val.real .unit) X, Pointwise j :=
  let e := ((Representative.build k.fibrant t).from_span k.complete).2
  ⟨e.choose .unit,e.choose_spec.1 .unit⟩

theorem theorem_1_1 (k : CompleteSegal X) (t : Top X) :
    ∃ S : Model 4, ∃ j : Transform (S.val.real .unit) X, Pointwise j ∧
      ∃ b : Transform X (S.val.real .unit),
        ((S.val.real .unit).maps (S.val.real .unit)).cls (j.thenMap b).plain =
          ((S.val.real .unit).maps (S.val.real .unit)).cls (Transform.id _).plain ∧
        (X.maps X).cls (b.thenMap j).plain = (X.maps X).cls (Transform.id _).plain := by
  obtain ⟨j,w⟩ := selected_comparison k t
  exact ⟨selected k t,j,w,w.local.inverse ((selected k t).val.complete _) k⟩

end
end WeakUnits.Cells.Native.Globular
