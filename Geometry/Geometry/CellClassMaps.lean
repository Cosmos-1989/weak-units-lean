module
public import Geometry.AllCellComponents
public import WeakUnits.TowerLabelSquare

@[expose] public section

/-! # Naturality of the quotient of parallel cells under labelled substitution -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
open Tower.Coord (head)
namespace LabelMap
variable {D : Type} {T : Signature D d w} {f : FaceMap S T}

variable {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : D → Pre (theta n)} {q : Recognition.Family U Y}
    {r : Recognition.Family V Z} (g : LabelSquare p q r)

def atPoint (a : B) :=
  (realize ((g.app a).val (theta n).pt)).hom

theorem natural (a : B) (x : U.layer.X a) :
    Based.components (atPoint g a) (cell q a x) = cell r (f.map a) ((head p).val a x) := by
  refine congrArg ZerothHomotopy.mk ?_
  exact (atSimplex_map (n := 0) ((g.app a).val (theta n).pt) _ _).trans
    (congrArg (vertex _) (g.cells a x))

include g in
theorem respects (a : B) (c : Classifies (equivalent U a) (cell q a))
    (e : Classifies (equivalent V (f.map a)) (cell r (f.map a))) {x y : U.layer.X a}
    (h : equivalent U a x y) : equivalent V (f.map a) ((head p).val a x) ((head p).val a y) := by
  apply (e.detects _ _).mpr
  rw [← natural g a x,← natural g a y,(c.detects _ _).mp h]

def push (a : B) (c : Classifies (equivalent U a) (cell q a))
    (e : Classifies (equivalent V (f.map a)) (cell r (f.map a))) :
    Quot (equivalent U a) → Quot (equivalent V (f.map a)) :=
  Quot.lift (fun x => Quot.mk _ ((head p).val a x))
    fun _ _ h => Quot.sound (respects g a c e h)

theorem commutes (a : B) (c : Classifies (equivalent U a) (cell q a))
    (e : Classifies (equivalent V (f.map a)) (cell r (f.map a))) (x : Quot (equivalent U a)) :
    Based.components (atPoint g a) (c.quotient x) = e.quotient (push g a c e x) :=
  Quot.inductionOn x fun j => natural g a j

end LabelMap
end
end WeakUnits.Geometry.RecognitionTest
