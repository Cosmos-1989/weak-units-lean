module
public import Geometry.VerticalLocalizedEdges
public import WeakUnits.TransportedArrowGrid

@[expose] public section

/-! # Naturality on the diagonal for an arbitrary transport of localization vertices -/
namespace WeakUnits.Geometry.Localization.VertexTracks
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Ordinary (Relative RelFun)
open Bisimplicial.Ho (horizontal asEdge rawObject)
open Rectangular (hor diag embed vertical)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk homMk_comp_homMk)
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1}
open MG (Ids Object)
open MG.Vertices (Transport)
open Rezk (WeakLaws)
open Bisimplicial.Ho (actual reps)

variable {F : RelFun C D} {h : Ids C} {k : Ids D} {l : WeakLaws D}
  {s : C.Obj → D.Obj} {w : ∀ a, D.Hom (F.obj a) (s a)} {e : ∀ a, D.weak (w a)}
  (T : Transport F h k l s w e) {a b : C.Obj} (f : C.Hom a b)

abbrev sentEdge : (diag (CSS.presentation D)).Edge (atObj k (s a)) (atObj k (s b)) :=
  arrow (x := MG.objectOf k (s a)) (y := MG.objectOf k (s b)) (T.image f)

theorem natural :
    homMk (edgeOf k (F.map f)) ≫ homMk (edgeOf k (w b)) =
      homMk (edgeOf k (w a)) ≫ homMk (sentEdge T f) := by
  let X := CSS.presentation D
  rw [← change_class k l (w a) (e a),← change_class k l (w b) (e b)]
  apply move_square (square (X := X) (T.diagram f))
  · exact (row_edge (X := X) (T.diagram f) 0).trans (congrArg (acrossRow X) (T.first f))
  · exact (col_edge (X := X) (T.diagram f) 1).trans
      (congrArg (vertical (A := X)) (T.target f))
  · exact (col_edge (X := X) (T.diagram f) 0).trans
      (congrArg (vertical (A := X)) (T.source f))
  · exact (row_edge (X := X) (T.diagram f) 1).trans (congrArg (acrossRow X) (T.last f))

end
end WeakUnits.Geometry.Localization.VertexTracks
