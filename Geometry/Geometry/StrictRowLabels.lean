module
public import Geometry.PrecomposeLabels
public import Geometry.OuterStrictRowsTheorem

@[expose] public section

/-! # Universal strict labels on the actual diagram of coproducts of hom products -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Sites.MarkedCompletion.Rows (OuterIndex)
open Rect.Prolong.Tables (Names MarkedTable entry)
open ModelFor.Rows (row piece face)
noncomputable section
open MarkedCompletion.Rows.TowerRows (fibres nerveTable)
open ModelFor.Rows (lower)
variable {n d v : ℕ} {B : Type} {S : Cells.Signature B d v} {A : Cells.Layer S}
    {h : d < v} {V : Tower v A.next n} (r : (Tower.step h A V).Recursive)
    (b : d+1+n ≤ v) (a : B)

abbrev levelNerves := strictRows r b a ⋙ GlobularCylinder.nerve n
abbrev normalized := MarkedCompletion.Rows.Total.diagram (nerveTable r a).table

def strictLabels : FullCylinder.Labels (levelNerves r b a) (normalized r a) :=
  (MarkedCompletion.Rows.labels (fibres V) (nerveTable r a) r.tail.products).pull
    (markedRows r b a).hom

theorem labels_universal : (strictLabels r b a).Universal :=
  FullCylinder.Labels.pull_iso _
    (MarkedCompletion.Rows.universal (fibres V) (nerveTable r a) r.tail.products)
    (markedRows r b a)

include b in
theorem models (m : OuterIndexᵒᵖ) : spaces n ((normalized r a).obj m) :=
  ⟨(strictLabels r b a).fibrant m, ((strictLabels r b a).top
    (labels_universal r b a) m).mp
    (GlobularCylinder.target ((strictRows r b a).obj m).val).2⟩

theorem face_test {i j : OuterIndexᵒᵖ} (f : i ⟶ j) :
    (Globular.source n).weak ((strictRows r b a).map f) ↔
      pointwise _ ((normalized r a).map f) :=
  (GlobularCylinder.criterion ((strictRows r b a).map f)).symm.trans
    ((strictLabels r b a).detects (labels_universal r b a) f)

theorem common_labels (m : OuterIndexᵒᵖ) :
    let p := strictLabels r b a
    let X := normalized r a
    pointwise _ ((FullCylinder.Labels.right X).app m) ∧ pointwise _ (p.induced.app m) ∧
      (label ((levelNerves r b a).obj m).marking).seq
        (Positive.arrow (site n) (readMap (p.induced.app m))) =
      (p.val m).seq (Positive.arrow (site n)
        (readMap ((FullCylinder.Labels.right X).app m))) :=
  (strictLabels r b a).diagram (labels_universal r b a) m

end
end WeakUnits.Geometry.GlobularRows
