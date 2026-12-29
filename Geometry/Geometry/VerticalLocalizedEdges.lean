module
public import Geometry.DiagonalArrowClasses
public import WeakUnits.VerticalArrowGrid

@[expose] public section

/-! # A marked arrow and its vertical track have the same diagonal class -/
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

variable (h : Ids C) (l : WeakLaws C) {a b : C.Obj} (w : C.Hom a b) (e : C.weak w)

abbrev track := (CSS.insert C).app (p := MG.obj) (k := 1) (MG.Vertices.vertical h l w e)

def change : (diag (CSS.presentation C)).Edge (atObj h a) (atObj h b) :=
  Edge.mk (vertical (A := CSS.presentation C) (track h l w e))
    (by
      change (diag (CSS.presentation C)).map (SimplexCategory.δ 1).op _ = _
      rw [SimplexCategory.δ_one_eq_const]
      rfl)
    (by
      change (diag (CSS.presentation C)).map (SimplexCategory.δ 0).op _ = _
      rw [SimplexCategory.δ_zero_eq_const]
      rfl)

theorem change_class : homMk (change h l w e) = homMk (edgeOf h w) := by
  let X := CSS.presentation C
  let z : X.pt MG.edge 1 := (CSS.insert C).app (p := MG.edge) (k := 1)
    (MG.Vertices.square h l w e)
  let b₁ : (diag X).Edge (atObj h b) (atObj h b) := Edge.id (atObj h b)
  have j : homMk (edgeOf h w) ≫ homMk b₁ = homMk (change h l w e) ≫ homMk b₁ := by
    apply move_square (square (X := X) z)
    · exact row_edge (X := X) z 0
    · refine (col_edge (X := X) z 1).trans ?_
      exact congrArg (fun x => vertical (A := X)
        ((CSS.insert C).app (p := MG.obj) (k := 1) x)) (MG.Vertices.col_one h l w e)
    · exact col_edge (X := X) z 0
    · exact row_edge (X := X) z 1
  unfold b₁ at j
  rw [SSet.HomotopyCategory.homMk_id,Category.comp_id,Category.comp_id] at j
  exact j.symm

end
end WeakUnits.Geometry.Localization.VertexTracks
