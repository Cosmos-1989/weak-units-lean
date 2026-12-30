module
public import Geometry.EnrichedSelectorTest

@[expose] public section

/-! # Testing weak units in any quasicategorical localization of the inner models -/
namespace WeakUnits.Geometry.GlobularHoms.Selection
open CategoryTheory Opposite Categories StrictProducts Cells.Native
open scoped Simplicial WeakUnits.Geometry.Terminal
open Enrichment.Selection (Pass Hits fixed hits_iff)
open Tower.Coord (name)
open WeakUnits.Geometry.Localization (original marked ExactMarks strict_marks)
noncomputable section
variable {n : ℕ} (C : Nonunital n) {x : C.O}
    (u : J.Obj (family C x x)) (f : Terminal.point n ⟶ C.hom x x)
variable {Z : SSet.{1}} {i : original (Globular.source n) ⟶ Z}
    (e : Joyal.Marked.IsLocalization (marked (Globular.source n)) i)

def inverts (i : original (Globular.source n) ⟶ Z) {A B : Source n} (p : A ⟶ B) :=
  Joyal.IsoEdge (X := Z) (i.app (op ⦋1⦌) (ComposableArrows.mk₁ p))

include e in
theorem localized (k : Terminal.value f = u) :
    isUnit C u ↔ idempotent C u ∧
      (∀ y, inverts i (left C f y)) ∧ (∀ y, inverts i (right C f y)) := by
  refine (selector C u f k).trans ?_
  exact and_congr Iff.rfl (and_congr
    (forall_congr' fun y => (strict_marks n).edge e (left C f y))
    (forall_congr' fun y => (strict_marks n).edge e (right C f y)))

include e in
theorem existence (b : n ≤ 3) :
    isUnit C u ↔ idempotent C u ∧
      ∃ f : Terminal.point n ⟶ C.hom x x, Terminal.value f = u ∧
        (∀ y, inverts i (left C f y)) ∧ (∀ y, inverts i (right C f y)) := by
  constructor
  · intro w
    obtain ⟨f,k⟩ := Terminal.value_onto b (C.hom x x) u
    obtain ⟨d,l,r⟩ := (localized C u f e k).mp w
    exact ⟨d,f,k,l,r⟩
  rintro ⟨d,f,k,l,r⟩
  exact (localized C u f e k).mpr ⟨d,l,r⟩

end
end WeakUnits.Geometry.GlobularHoms.Selection
