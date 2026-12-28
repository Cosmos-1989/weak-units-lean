module
public import Geometry.CylinderFamilyLabels

@[expose] public section

/-! # Both arrows preserve the marked row labels and their mapping property -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Rows
open Rect.Prolong.Tables
open Family (completedAt)
variable {m l k : ℕ} (F : J → PositiveDiagram n) {q : I → I → J}
  (D : MarkedTable (Family.tags F) q)

theorem on_flags (z : Names I m) :
    (label (flags (Family.tags F) q z)).seq (Positive.arrow (site n) (readMap (leg F q z))) =
      MarkedTable.place (Family.tags F) q m z := by
  cases m with
  | zero => exact Mor.ext fun _ _ _ => rfl
  | succ m => exact identify_label _

abbrev rowLabel (q : I → I → J) (m : ℕ) :=
  sumMap (MarkedTable.place (Family.tags F) q m)

theorem on_string (z : Names I m) :
    (Assembly.inj (fun i => (terms F q m i).space) z).seq
        ((Family.coproductLabel (terms F q m)).seq
          (Positive.arrow (site n) (readMap (normalizeRow F D m)))) =
      (Assembly.inj (fun i => (terms F q m i).space) z).seq (rowLabel F q m) := by
  let A := terms F q m
  let e := Positive.arrow (site n) (readMap (normalizeRow F D m))
  let j := Positive.arrow (site n) (readMap (Explicit.inject (D.table.val m) z))
  exact (congrArg (fun p => Mor.seq p e) (Family.coproductLabel_injection A z)).trans
    ((congrArg (fun p : completedAt A z ⟶ Explicit.tagged (D.table.val m) =>
      (label (A z).marking).seq (Positive.arrow (site n) (readMap p)))
        (normalize_inj F D z)).trans
      (congrArg (fun p => Mor.seq p j) (on_flags F (q := q) z)))

theorem on_row (m : ℕ) :
    (Family.coproductLabel (terms F q m)).seq
      (Positive.arrow (site n) (readMap (normalizeRow F D m))) = rowLabel F q m :=
  Mor.ext fun x k u => congrArg (fun p => ((Mor.val p x).app (m := k) u.2))
    (on_string F D u.1)

include D in
theorem row_presents (h : ProductCompatible (Family.tags F)) (m : ℕ) :
    succeeds (Family.union (terms F q m)).marking (rowLabel F q m) := by
  have w : Realization.Pointwise (readMap (normalizeRow F D m)) :=
    (pointwise_fibrant _ (middle_complete F (indices q m)).1
      (normalized_complete F D m).1).mp (normalized_weak F D h m)
  have s := (Family.coproductLabel_presents (terms F q m)).post w.local
  exact (on_row F D m) ▸ s

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
