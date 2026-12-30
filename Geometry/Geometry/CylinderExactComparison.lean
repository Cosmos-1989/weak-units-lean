module
public import Geometry.CylinderCellLabels
public import Geometry.CompleteSmallFamilies
public import WeakUnits.RecognitionConverse

@[expose] public section

/-! # A test on all individual hom fibres for maps out of the completed cylinders -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.CellLabels
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open RecognitionTest (ExactCells exact_cells)
open Recognition (Covers)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
variable (U : Tower w S n) {Y : B → Full (theta n)}
    (f : ∀ a, completed (U.marks a) ⟶ Y a)

def transported : Recognition.Family U (fun a => read (Y a)) :=
  fun a => (names U a).seq (Positive.arrow (site n) (readMap (f a)))

def viaOriginal (a : B) : Transform (U.real a) (read (Y a)) :=
  readMap ((iso (U.marks a)).inv ≫ f a)

theorem via_iff (k : ∀ a, Complete (Y a)) (a : B) :
    Realization.Pointwise (viaOriginal U f a) ↔ pointwise _ (f a) := by
  let i := iso (U.marks a)
  have h : Fibrant (simplicial (U.real a)) :=
    (fibrant_iff _).mpr (U.complete a).fibrant.injective
  refine (pointwise_fibrant (i.inv ≫ f a) h (k a).1).symm.trans ⟨fun e => ?_,
    fun e => Families.pointwise_comp (Families.pointwise_iso i.symm) e⟩
  have v := Families.pointwise_comp (Families.pointwise_iso i) e
  rw [Iso.hom_inv_id_assoc] at v
  exact v

theorem transported_iff (k : ∀ a, Complete (Y a)) (t : ∀ a, Truncated (Y a)) :
    ExactCells U (transported U f) ↔ U.Recursive ∧ ∀ a, pointwise _ (f a) := by
  have K : ∀ a, Outer.CompleteSegal (read (Y a)) := fun a => (complete_iff _).mp (k a)
  have T : ∀ a, Rect.Multi.Top (read (Y a)) := fun a => (truncated_iff _).mp (t a)
  have e : ExactCells U (transported U f) ↔ Covers U (transported U f) :=
    ⟨RecognitionTest.covered _,exact_cells _ K T⟩
  refine e.trans ((Recognition.Rectangular.strict K (transported U f)).symm.trans ?_)
  change Recognition.Rectangular.Covered (Recognition.Rectangular.via U (viaOriginal U f)) ↔ _
  rw [Recognition.Rectangular.via_iff K T]
  exact and_congr_right fun _ => forall_congr' (via_iff U f k)

end
end WeakUnits.Geometry.Sites.MarkedCompletion.CellLabels
