module
public import Geometry.AdmissibleEnrichment
public import Geometry.IntrinsicWeakArrows
public import Geometry.TerminalWalkingPoint
public import WeakUnits.EnrichedCellTest

@[expose] public section

/-! # Both quantifiers for the strict diagrams of Proposition 14.2 in the relative source -/
namespace WeakUnits.Geometry.GlobularHoms.Selection
open CategoryTheory Opposite Categories StrictProducts Cells.Native
open scoped Simplicial WeakUnits.Geometry.Terminal
open Enrichment.Selection (Pass Hits fixed hits_iff)
open Tower.Coord (name)
open WeakUnits.Geometry.Localization (original marked ExactMarks strict_marks)
noncomputable section
variable {n : ℕ} (C : Nonunital n) {x : C.O}
    (u : J.Obj (family C x x)) (f : Terminal.point n ⟶ C.hom x x)
abbrev isUnit :=
  Enrichment.Weak (operation C) (x := x) (name (family C x x).val u)

abbrev left (y : C.O) : obj (Terminal.point n) (C.hom x y) ⟶ C.hom x y :=
  Globular.Products.onArrows f (𝟙 (C.hom x y)) ≫ C.mul x x y

abbrev right (y : C.O) : obj (C.hom y x) (Terminal.point n) ⟶ C.hom y x :=
  Globular.Products.onArrows (𝟙 (C.hom y x)) f ≫ C.mul y x x

def idempotent :=
  let v := name (family C x x).val u
  Tower.Coord.equivalent (family C x x).val PUnit.unit
    (Tower.Coord.read (family C x x).val
      (Enrichment.times (operation C) (x := x) (y := x) (z := x) v v)) u

def succeeds :=
  idempotent C u ∧ (∀ y, weak (Globular.source n) (left C f y)) ∧
    (∀ y, weak (Globular.source n) (right C f y))

theorem selector (k : Terminal.value f = u) : isUnit C u ↔ succeeds C u f := by
  have h := (hits_iff (X := family C x x) f u).mpr k
  refine (fixed (operation C) (x := x) h).trans ?_
  unfold Pass
  rw [Tower.Coord.read_name]
  exact Iff.rfl

theorem proposition_14_2 (b : n ≤ 3) :
    (isUnit C u ↔ ∃ f : Terminal.point n ⟶ C.hom x x, Terminal.value f = u ∧ succeeds C u f) ∧
    (isUnit C u ↔ ∀ f : Terminal.point n ⟶ C.hom x x, Terminal.value f = u → succeeds C u f) := by
  obtain ⟨f,k⟩ := Terminal.value_onto b (C.hom x x) u
  exact ⟨⟨fun w => ⟨f,k,(selector C u f k).mp w⟩,fun ⟨g,e,d⟩ => (selector C u g e).mpr d⟩,
    ⟨fun w g e => (selector C u g e).mp w,fun d => (selector C u f k).mpr (d f k)⟩⟩

end
end WeakUnits.Geometry.GlobularHoms.Selection
