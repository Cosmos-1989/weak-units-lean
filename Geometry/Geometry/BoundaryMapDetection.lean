module
public import Geometry.AllBoundaryMaps

@[expose] public section

/-! # Recovering the recursive Dwyer–Kan condition from the component maps -/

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

theorem at_head (a : ExactCells U q) (i : B) :
    Classifies (equivalent U i) (cell q i) := by
  cases U <;> exact a.1 i

theorem ontoMod (a : ExactCells U q) (b : ExactCells V r) (e : AllMaps onComponents g) :
    (head p).OntoMod (equivalent V) := by
  intro i y
  obtain ⟨x,k⟩ := (root g e i).2 (cell r _ y)
  obtain ⟨z,h⟩ := (at_head a i).onto x
  refine ⟨z,((at_head b _).detects _ _).mpr ?_⟩
  rw [← natural g i z,h]
  exact k

/-- Reflection on a single set of parallel cells needs only the
injectivity of the map on components for that boundary. -/
theorem reflects (a : ExactCells U q) (b : ExactCells V r) (e : AllMaps onComponents g)
    (i : B) (x y : U.layer.X i) :
    equivalent V (f.map i) ((head p).val i x) ((head p).val i y) → equivalent U i x y := by
  intro h
  apply ((at_head a i).detects x y).mpr
  apply (root g e i).1
  exact (natural g i x).trans ((((at_head b _).detects _ _).mp h).trans (natural g i y).symm)

theorem detect (a : ExactCells U q) (b : ExactCells V r) (e : AllMaps onComponents g) :
    p.cellDK := by
  induction p with
  | last l => exact fun i => ⟨fun {x y} => reflects g a b e i x y,ontoMod g a b e i⟩
  | step l p ih => exact ⟨ontoMod g a b e,ih g.next a.2.2.2 b.2.2.2 e.2.2⟩

end LabelMap
end
end WeakUnits.Geometry.RecognitionTest
