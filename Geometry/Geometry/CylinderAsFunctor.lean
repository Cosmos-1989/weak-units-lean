module
public import Geometry.CylinderRealization
public import Geometry.PresheafResults

@[expose] public section

/-! # The cylinder formula as a relative functor on strict maps -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Cells.Native
open Ordinary (RelFun DiagramInverses Zigzag)
open ObjectProperty (homMk)
namespace MarkedCompletion.GlobularCylinder
variable {n : ℕ}


open Cells.Native.Tower (Strict)
open Cells.Native.Tower.Strict

theorem marked_one (X : Globular.Model n) :
    marked (Globular.Arrow.id X) = Marking.Hom.unit (weakUnits X) := by
  apply Marking.Hom.ext
  change ((Globular.Arrow.id X).read.onNerve.mor .unit) = _
  rw [Globular.Arrow.read_id]
  exact Mor.ext fun _ _ t => app_id X.val _ .unit t

theorem marked_mul {X Y Z : Globular.Model n} (f : Globular.Arrow X Y) (g : Globular.Arrow Y Z) :
    marked (f.seq g) = (marked f).seq (marked g) := by
  apply Marking.Hom.ext
  change ((f.seq g).read.onNerve.mor .unit) = _
  rw [Globular.Arrow.read_seq]
  exact Mor.ext fun _ _ t => app_seq f.read g.read _ .unit t

def nerve (n : ℕ) : Categories.Base (Globular.source n) ⥤ PositiveDiagram n where
  obj X := diagram X.val
  map p := marked p
  map_id X := marked_one X.val
  map_comp f g := marked_mul f g

def forward (n : ℕ) : RelFun (Globular.source n) (thetaModels n) where
  obj X := ⟨completed (weakUnits X), target X⟩
  map p := homMk (send (marked p))
  one X := congrArg homMk ((nerve n ⋙ realization n).map_id ⟨X⟩)
  mul f g := congrArg homMk ((nerve n ⋙ realization n).map_comp f g)
  weak p h := (criterion p).mpr h

theorem detects (n : ℕ) : Tamsamani.DetectsWeak (forward n) :=
  fun p => criterion p

def toPrescribed (n : ℕ) : Ordinary.Change (forward n) (Sites.realize n) where
  val X := homMk (iso (weakUnits X)).hom
  weak X := iso_pointwise (weakUnits X)
  natural p := congrArg homMk (MarkedCompletion.natural (marked p))

theorem diagrams : DiagramInverses (forward 4) Sites.choose := by
  have c : Zigzag (Sites.realize 4) (forward 4) := .rev (.step (toPrescribed 4))
  exact ⟨fun I u => .join (Sites.diagram_inverses.1 I u) ((c.pre u).post Sites.choose),
    .join Sites.diagram_inverses.2 (c.pre Sites.choose)⟩

end MarkedCompletion.GlobularCylinder
end
end WeakUnits.Geometry.Sites
