module
public import WeakUnits.SuccessiveTranslations
public import WeakUnits.EnrichedSelectorCriterion

@[expose] public section

/-! # The weak-unit test and simultaneous natural identity homotopies on successive realizations -/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Products (binary first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same Inverse together)
open Pasting (HEquiv)
noncomputable section
variable {n : Nat} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {X Y Z : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
open Theta.Direct (Interval)
open Tower.Tensor.Coherent (identity_square)
open Selection (Hits Pass)
open J (walking)

abbrev Class (P : Chosen n) (X : Model n) := (obj P X).components
def rep (P : Chosen n) (p : Vertex X) : Class P X := (obj P X).cls (name P p)

theorem equal (P : Chosen n) (p q : Vertex X) :
    rep P p = rep P q ↔ Labels.ClassOf X.val.marks .unit p q :=
  ⟨fun e => ((P X).weak (theta n).pt).one e,
    fun e => congrArg ((P X).compare.val (theta n).pt).components e⟩

variable (p : Vertex (H x x))

def Test := rep P (times D p p) = rep P p ∧
  (∀ y, Pointwise (precompose h D p y)) ∧ ∀ y, Pointwise (postcompose h D p y)

theorem weak_iff : Test h D p ↔ Weak D p :=
  ⟨fun e => ⟨(equal P _ _).mp e.1,fun y => (left_iff h D p y).mpr (e.2.1 y),
    fun y => (right_iff h D p y).mpr (e.2.2 y)⟩,
    fun e => ⟨(equal P _ _).mpr e.idem,fun y => (left_iff h D p y).mp (e.left y),
      fun y => (right_iff h D p y).mp (e.right y)⟩⟩

theorem quasi_unit : Test h D p ↔
    (∀ y, Interval (precompose h D p y) (Transform.id _)) ∧
    ∀ y, Interval (postcompose h D p y) (Transform.id _) := by
  rw [weak_iff,Actions.identity_iff]
  exact and_congr (forall_congr' fun y =>
    (identity_square (reverse P (H x y)) (left_square h D p y)).trans
      (Theta.Direct.Interval.iff_related (P (H x y)).complete.fibrant.injective).symm)
    (forall_congr' fun y =>
    (identity_square (reverse P (H y x)) (right_square h D p y)).trans
      (Theta.Direct.Interval.iff_related (P (H y x)).complete.fibrant.injective).symm)

theorem proposition_14_2 (b : n ≤ 3) :
    (Test h D p ↔ ∃ f : Arrow (walking n) (H x x), Hits f p ∧ Pass D p f) ∧
    (Test h D p ↔ ∀ f : Arrow (walking n) (H x x), Hits f p → Pass D p f) := by
  rw [weak_iff]
  exact Selection.proposition_14_2 D b p

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
