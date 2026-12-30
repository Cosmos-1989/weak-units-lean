module
public import Geometry.LabelSquares
public import Geometry.CylinderRowsTheorem

@[expose] public section

/-! # The labels on normalized rows commute strictly with every outer face -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Rows
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Rect.Prolong.Tables
noncomputable section
variable {n m l : ℕ} {I J : Type} (F : J → PositiveDiagram n) {q : I → I → J}
  (D : MarkedTable (Family.tags F) q)

abbrev cutMap (u : Face l m) :
    Marking.Hom (Family.union (terms F q m)).marking (Family.union (terms F q l)).marking :=
  restrict F D u

theorem row_natural (u : Face l m) :
    (rowLabel F q m).seq (Positive.arrow (site n) (readMap (Total.action D.table u))) =
      (cutMap F D u).map.seq (rowLabel F q l) := by
  apply Mor.ext
  intro x b v
  let i := Positive.arrow (site n) (readMap (Explicit.inject (D.table.val l) (sub v.1 u)))
  have e := congrArg (fun p => Mor.seq p i) (D.transport u v.1)
  exact congrArg (fun p => ((Mor.val p x).app (m := b) v.2)) e

variable (h : ProductCompatible (Family.tags F))

def labels (h : ProductCompatible (Family.tags F)) :
    FullCylinder.Labels (source F D) (Total.diagram D.table) where
  fibrant m := normalized_complete F D m.unop.val
  val m := rowLabel F q m.unop.val
  valid m := (row_presents F D h m.unop.val).choose
  commute u := row_natural F D u.unop

theorem universal : (labels F D h).Universal :=
  fun m => (row_presents F D h m.unop.val).choose_spec

include h in
theorem truncation (m : OuterIndexᵒᵖ) :
    Truncated ((source F D ⋙ realization n).obj m) ↔
      Truncated ((Total.diagram D.table).obj m) :=
  (labels F D h).top (universal F D h) m

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Rows
