module
public import WeakUnits.EnrichedTranslationDK

@[expose] public section

/-! # Proposition 14.2 directly on independently specified hom models -/
namespace WeakUnits.Cells.Native.Enrichment.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open J (walking)
open Pasting (HEquiv)
open Pasting.Translation (Test IsPoint product_test test_iff)
open Globular.Products (onArrows projections)
variable {X Y : Model n} {t : (theta n).Obj}
variable {O : Type} {F : O → O → Model n} (D : Operation F) {x : O}
    {p : Vertex (F x x)} {f : Arrow (walking n) (F x x)} (h : Hits f p)
include h in
theorem left_dk (y : O) : (∀ t, HEquiv (left D p y t)) ↔
    ((bindLeft f (F x y)).seq (D.mul x x y)).read.DK :=
  (forall_congr' (left_test D h y)).trans (Globular.Arrow.criterion _)

include h in
theorem right_dk (y : O) : (∀ t, HEquiv (right D p y t)) ↔
    ((bindRight f (F y x)).seq (D.mul y x x)).read.DK :=
  (forall_congr' (right_test D h y)).trans (Globular.Arrow.criterion _)

/-- Only equivalence of cells and DK of explicit strict composites enter this condition. -/
def Pass (p : Vertex (F x x)) (f : Arrow (walking n) (F x x)) :=
  Tower.Coord.equivalent (F x x).val PUnit.unit
    (Tower.Coord.read (F x x).val (times D p p)) (Tower.Coord.read (F x x).val p) ∧
  (∀ y, ((bindLeft f (F x y)).seq (D.mul x x y)).read.DK) ∧
  (∀ y, ((bindRight f (F y x)).seq (D.mul y x x)).read.DK)

include h in
theorem fixed : Weak D p ↔ Pass D p f := by
  have d := Tower.Coord.classes (F x x).property PUnit.unit
    (Tower.Coord.read (F x x).val (times D p p)) (Tower.Coord.read (F x x).val p)
  rw [Tower.Coord.name_read,Tower.Coord.name_read] at d
  exact ⟨fun e => ⟨d.mp e.idem,fun y => (left_dk D h y).mp (e.left y),
    fun y => (right_dk D h y).mp (e.right y)⟩,
    fun e => ⟨d.mpr e.1,fun y => (left_dk D h y).mpr (e.2.1 y),
      fun y => (right_dk D h y).mpr (e.2.2 y)⟩⟩

theorem proposition_14_2 (b : n ≤ 3) (p : Vertex (F x x)) :
    (Weak D p ↔ ∃ f : Arrow (walking n) (F x x), Hits f p ∧ Pass D p f) ∧
    (Weak D p ↔ ∀ f : Arrow (walking n) (F x x), Hits f p → Pass D p f) := by
  obtain ⟨f,h⟩ := exists_selector b p
  exact ⟨⟨fun w => ⟨f,h,(fixed D h).mp w⟩,fun ⟨_,k,q⟩ => (fixed D k).mpr q⟩,
    ⟨fun w _ k => (fixed D k).mp w,fun e => (fixed D h).mpr (e f h)⟩⟩

end
end WeakUnits.Cells.Native.Enrichment.Selection
