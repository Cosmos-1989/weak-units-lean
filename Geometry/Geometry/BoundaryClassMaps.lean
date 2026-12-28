module
public import Geometry.CellClassMaps

@[expose] public section

/-! # The quotient map on each set of parallel cells is the geometric map on the fibre -/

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

variable {A : Layer S} {A' : Layer T} {h : d < w}
    {U : Tower w A.next n} {V : Tower w A'.next n}
    {l : Step f A A'} {p : Tower.Strict l.next U V}
    {Y : B → Pre (theta (n+1))} {Z : D → Pre (theta (n+1))}
    {q : Recognition.Family (.step h A U) Y} {r : Recognition.Family (.step h A' V) Z}
    (g : LabelSquare (.step l p) q r) (b : A.Ends)

def onFibre : C(fibre q b,fibre r (l.next.map b)) :=
  (fibreChart r (l.next.map b)).toContinuousMap.comp
    ((atPoint g.next b).comp (fibreChart q b).symm.toContinuousMap)

theorem onFibre_chart (z) :
    onFibre g b (fibreChart q b z) =
      fibreChart r (l.next.map b) (atPoint g.next b z) :=
  congrArg (fun t => fibreChart r (l.next.map b) (atPoint g.next b t))
    ((fibreChart q b).symm_apply_apply z)

/-- The map is literally the restriction of the realized transformation
at the suspended point, including away from the labelled vertices. -/
theorem onFibre_val (x : fibre q b) :
    (onFibre g b x).val =
      realize ((g.app b.wall).val (Theta.Collapse.Wreath.susp (theta n).pt)) x.val := by
  obtain ⟨z,rfl⟩ := (fibreChart q b).surjective x
  rw [onFibre_chart]
  obtain ⟨m,u,t,rfl⟩ := simplex_surjective z
  unfold atPoint fibreChart
  erw [fix_val,fix_val]
  erw [atSimplex_map,atSimplex_map,atSimplex_map,atSimplex_map]
  rfl

theorem at_cell (x : U.layer.X b) :
    onFibre g b (boundaryPoint q b x) =
      boundaryPoint r (l.next.map b) ((head p).val b x) := by
  unfold boundaryPoint
  rw [onFibre_chart]
  exact congrArg (fibreChart r _)
    ((atSimplex_map (n := 0) ((g.next.app b).val (theta n).pt) _ _).trans
      (congrArg (vertex _) (g.next.cells b x)))

theorem components (x : U.layer.X b) :
    Based.components (onFibre g b) (onBoundary q b x) =
      onBoundary r (l.next.map b) ((head p).val b x) :=
  congrArg ZerothHomotopy.mk (at_cell g b x)

theorem quotient_commutes (a : Classifies (equivalent U b) (onBoundary q b))
    (c : Classifies (equivalent V (l.next.map b)) (onBoundary r (l.next.map b)))
    (a' : Classifies (equivalent U b) (cell (U := U) (individual q) b))
    (c' : Classifies (equivalent V (l.next.map b)) (cell (U := V) (individual r) (l.next.map b)))
    (x : Quot (equivalent U b)) :
    Based.components (onFibre g b) (a.quotient x) =
      c.quotient (push g.next b a' c' x) :=
  Quot.inductionOn x fun j => components g b j

end LabelMap
end
end WeakUnits.Geometry.RecognitionTest
