module
public import Geometry.RectangularCellComponents
public import Geometry.CylinderBoundaryMaps
public import Geometry.CylinderPresentationTheorems

@[expose] public section

/-! # Parallel labels and stationary top cells in the given complete target -/

namespace WeakUnits.Geometry.Localization.ByCylinders
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Sites.MarkedCompletion RecognitionTest
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
noncomputable section

variable (A : D.Obj)

abbrev tower := (representative A).val

def onInput : Recognition.Family (tower A) (fun _ => Sites.read A.obj) :=
  fun a => (CellLabels.names (tower A) a).seq (Positive.arrow (site 4) (Sites.readMap (counit A)))

theorem input_complete : Outer.CompleteSegal (Sites.read A.obj) :=
  (Sites.complete_iff _).mp A.property.1

theorem input_top : Rect.Multi.Top (Sites.read A.obj) :=
  (Sites.truncated_iff _).mp A.property.2

theorem input_coverage : Recognition.Covers (tower A) (onInput A) := by
  let j : ∀ a, Transform (CellLabels.target (tower A) a) (Sites.read A.obj) :=
    fun _ => Sites.readMap (counit A)
  have w : ∀ a, Realization.Pointwise (j a) :=
    fun _ => (Sites.pointwise_fibrant _ (Sites.MarkedCompletion.fixed _) A.property.1.1).mp
      (represent A).1
  exact (Recognition.covers_equiv (CellLabels.names (tower A)) (onInput A)
    j (fun _ => rfl) (CellLabels.segal _) (fun _ => input_complete A) w).mp
    (CellLabels.covered _ (CellModel.recursive _))

/-- In the original target, the actual chosen representative labels every
component with the intrinsic relation as its kernel. The statement takes
all iterated hom objects over these same labels. -/
theorem input_exact : ExactCells (tower A) (onInput A) :=
  RecognitionTest.exact_cells _ (fun _ => input_complete A)
    (fun _ => input_top A) (input_coverage A)

theorem maps_iff {X Y : C.Obj} (f : C.Hom X Y) :
    (∃ g, Sites.Inverse ((realize 4).map f).hom g) ↔
      LabelMap.AllMaps LabelMap.weakHomotopy (CellLabels.square f.marked) :=
  (cell_criterion f).symm.trans
    (CellLabels.globular (CellModel.toArrow f)).2.2.2.2.1

end
end WeakUnits.Geometry.Localization.ByCylinders
