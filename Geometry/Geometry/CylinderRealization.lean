module
public import Geometry.CylinderDetection

@[expose] public section

/-! # Proposition 7.4 with its presheaf colimits and all marked weak units -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site


open Theta.Positive
namespace MarkedCompletion
open Cylinders
open Disks (globes)
variable {n : ℕ} {P Q R : Positive.Space (site n)}
    (A : Marking (globes n) P) {D : Marking (globes n) Q} {E : Marking (globes n) R}

open Cells.Native
namespace GlobularCylinder

abbrev weakUnits (X : Globular.Model n) := X.val.marks PUnit.unit

def marked {X Y : Globular.Model n} (p : Globular.Arrow X Y) :
    Marking.Hom (weakUnits X) (weakUnits Y) :=
  Labels.arrowAt p.marked .unit

def diagram (X : Globular.Model n) : PositiveDiagram n := ⟨_, weakUnits X⟩

theorem target (X : Globular.Model n) : spaces n ((realization n).obj (diagram X)) :=
  ⟨complete (weakUnits X), (truncated (weakUnits X)).mpr (Globular.top X)⟩

theorem criterion {X Y : Globular.Model n} (p : Globular.Arrow X Y) :
    pointwise (theta n) (send (marked p)) ↔ p.read.DK :=
  (detects (marked p)).trans p.criterion

theorem criterion_cells {X Y : Globular.Model n} (p : Globular.Arrow X Y) :
    pointwise (theta n) (send (marked p)) ↔ CellsTest.detects p.send :=
  (criterion p).trans (CellsTest.criterion p)

theorem proposition_7_4 (X : Globular.Model n) :
    spaces n (completed (weakUnits X)) ∧
    Rect.Prolong.Tables.ProductCompatible X.val.marks ∧
    Result (weakUnits X) ∧
    (∀ T : Pre (theta n), Outer.CompleteSegal T → MarkedSpace.Comparison (weakUnits X) T) ∧
    ∀ {Y : Globular.Model n} (p : Globular.Arrow X Y),
      (label (weakUnits X)).seq (Positive.arrow (site n) (readMap (send (marked p)))) =
        (p.read.onNerve.mor .unit).seq (label (weakUnits Y)) ∧
      (pointwise (theta n) (send (marked p)) ↔ p.read.DK) ∧
      (pointwise (theta n) (send (marked p)) ↔ CellsTest.detects p.send) :=
  ⟨target X,(Globular.realizes X).2.1,result _,fun _ k => MarkedSpace.comparison _ _ k,
    fun p => ⟨natural_label (marked p),criterion p,criterion_cells p⟩⟩

end GlobularCylinder

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
