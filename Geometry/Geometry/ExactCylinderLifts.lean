module
public import Geometry.CylinderExactComparison
public import Geometry.CylinderExtension

@[expose] public section

/-! # Recognition by an exact lift of the given label on the entire positive nerve -/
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
    (q : Recognition.Family U (fun a => read (Y a)))
    (k : ∀ a, Complete (Y a)) (t : ∀ a, Truncated (Y a))
include k t

theorem lift_of_coverage (h : Covers U q) :
    U.Recursive ∧ ∃ f : ∀ a, completed (U.marks a) ⟶ Y a,
      transported U f = q ∧ ∀ a, pointwise _ (f a) := by
  obtain ⟨r,l⟩ := Recognition.realization
    (fun a => (complete_iff _).mp (k a)) (fun a => (truncated_iff _).mp (t a)) h
  choose g w e using l
  let f : ∀ a, completed (U.marks a) ⟶ Y a :=
    fun a => (iso (U.marks a)).hom ≫ maps _ _ (g a)
  have eq (a : B) : viaOriginal U f a = g a := by
    unfold viaOriginal f
    rw [Iso.inv_hom_id_assoc]
    rfl
  refine ⟨r,f,?_,fun a => (via_iff U f k a).mp (by rw [eq]; exact w a)⟩
  funext a
  change (U.label a).seq (Positive.arrow (site n) (viaOriginal U f a)) = q a
  rw [eq,e]

theorem coverage_iff :
    Covers U q ↔ U.Recursive ∧ ∃ f : ∀ a, completed (U.marks a) ⟶ Y a,
      transported U f = q ∧ ∀ a, ∃ g, Inverse (f a) g := by
  constructor
  · intro h
    obtain ⟨r,f,e,w⟩ := lift_of_coverage U q k t h
    exact ⟨r,f,e,fun a => (pointwise_iff_inverse (fixed _) (k a).1 _).mp (w a)⟩
  rintro ⟨r,f,rfl,w⟩
  exact RecognitionTest.covered _ ((transported_iff U f k t).mpr
    ⟨r,fun a => (pointwise_iff_inverse (fixed _) (k a).1 _).mpr (w a)⟩)

theorem every_lift (h : Covers U q) {f : ∀ a, completed (U.marks a) ⟶ Y a}
    (e : transported U f = q) : ∀ a, pointwise _ (f a) := by
  subst q
  exact ((transported_iff U f k t).mp (exact_cells _
    (fun a => (complete_iff _).mp (k a)) (fun a => (truncated_iff _).mp (t a)) h)).2

end
end WeakUnits.Geometry.Sites.MarkedCompletion.CellLabels
