module
public import Geometry.BoundaryGroupMaps
public import Geometry.CylinderCellLabels

@[expose] public section

/-! # Joint geometric Dwyer–Kan detection on the cylinder functor -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open RecognitionTest (ExactCells exact_cells)
open Recognition (Covers)
open Cylinders
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
namespace CellLabels
variable (U : Tower w S n)

open Recognition (LabelSquare)
open RecognitionTest.LabelMap (AllMaps onComponents weakHomotopy)
variable {U} {D : Type} {T : Signature D d w} {f : FaceMap S T} {V : Tower w T n}
    {p : Tower.Strict f U V}

def square (e : p.Marked) : LabelSquare p (names U) (names V) where
  app a := readMap (send (Labels.arrowAt e a))
  commutes a := natural_label (Labels.arrowAt e a)

def prescribed (e : p.Marked) : LabelSquare p U.label V.label where
  app a := Tower.Strict.Marked.action e a
  commutes a := Realization.natural (Labels.arrowAt e a)

theorem criterion (x : U.Recursive) (y : V.Recursive) (e : p.Marked) :
    p.preservesCells ∧
    (p.cellDK ↔ (∀ i, Realization.Pointwise ((square e).app i))) ∧
    (p.cellDK ↔ AllMaps onComponents (square e)) ∧
    (p.cellDK ↔ AllMaps weakHomotopy (square e)) ∧
    (p.cellDK ↔ AllMaps RecognitionTest.LabelMap.equivalence (square e)) :=
  RecognitionTest.LabelMap.joint _ (segal U) (segal V) (top U x) (top V y)
    (covered U x) (covered V y)

theorem compare (x : U.Recursive) (y : V.Recursive) (e : p.Marked) :
    AllMaps RecognitionTest.LabelMap.equivalence (square e) ↔ AllMaps RecognitionTest.LabelMap.equivalence (prescribed e) :=
  (criterion x y e).2.2.2.2.symm.trans
    (RecognitionTest.LabelMap.iff_equivalences _ U.complete V.complete
      (Recognition.truncated x) (Recognition.truncated y)
      (Recognition.canonical x) (Recognition.canonical y))

open GlobularCylinder (marked weakUnits)

/-- The actual completed map attached to a strict arrow induces
homotopy equivalences on every named boundary fibre precisely for DK
equivalences. Its top components keep the original names as centres. -/
theorem globular {X Y : Globular.Model n} (p : Globular.Arrow X Y) :
    ExactCells X.val (names X.val) ∧ ExactCells Y.val (names Y.val) ∧
    (pointwise (theta n) (send (marked p)) ↔ p.read.cellDK) ∧
    (p.read.cellDK ↔ AllMaps onComponents (square p.marked)) ∧
    (p.read.cellDK ↔ AllMaps weakHomotopy (square p.marked)) ∧
    (p.read.cellDK ↔ AllMaps RecognitionTest.LabelMap.equivalence (square p.marked)) :=
  ⟨exact X.val X.property,exact Y.val Y.property,
    (GlobularCylinder.criterion p).trans (Tower.Strict.dk_cells Y.property _),
    (criterion X.property Y.property p.marked).2.2⟩

end CellLabels
end
end WeakUnits.Geometry.Sites.MarkedCompletion
