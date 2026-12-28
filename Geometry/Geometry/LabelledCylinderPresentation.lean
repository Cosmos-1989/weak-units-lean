module
public import Geometry.InputLabelNaturality

@[expose] public section

/-! # Simultaneous representation, exact globular labels and localization -/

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

/-- All data use the mapping-cylinder functor and its chosen strict
inverse. Exactness refers to the hom fibres of the original input. -/
theorem labelled_presentation :
    (∀ A : D.Obj,
      Sites.pointwise _ (counit A) ∧ Sites.pointwise _ (sectionMap A) ∧
      Sites.Inverse (counit A) (sectionMap A) ∧ ExactCells (tower A) (onInput A)) ∧
    (∀ {A B : D.Obj} (g : D.Hom A B), ∃ u : (labelsTo A B).obj 1,
      Pasting.Arc.atEnd u 0 = pullInput g ∧ Pasting.Arc.atEnd u 1 = pushInput g) ∧
    (∀ {X Y : C.Obj} (f : C.Hom X Y),
      (f.read.cellDK ↔ ∃ g, Sites.Inverse ((realize 4).map f).hom g) ∧
      (f.read.cellDK ↔ LabelMap.AllMaps LabelMap.onComponents (CellLabels.square f.marked)) ∧
      (f.read.cellDK ↔ LabelMap.AllMaps LabelMap.weakHomotopy (CellLabels.square f.marked)) ∧
      (f.read.cellDK ↔ LabelMap.AllMaps LabelMap.equivalence (CellLabels.square f.marked))) ∧
    FullPresentation theta (thetaCondition 4) ∧
    Independent (realize 4) choose ∧ Categories.Pair (realize 4) choose ∧
    Independent toTamsamani ofTamsamani ∧ Categories.Pair toTamsamani ofTamsamani :=
  ⟨fun A => ⟨(represent A).1,(represent A).2.1,(represent A).2.2,input_exact A⟩,
    fun g => input_path g,
    fun f => ⟨cell_criterion f,(CellLabels.globular (CellModel.toArrow f)).2.2.2⟩,
    theorem_1_2.1,theorem_1_2.2.1,theorem_1_2.2.2,corollary_15_2⟩

end
end WeakUnits.Geometry.Localization.ByCylinders
