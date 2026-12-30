module
public import WeakUnits.StrictPlaneTriangles

@[expose] public section

/-! # The old paths in the realized plane and the endpoints of every grid -/
namespace WeakUnits.StrictTower.Globes.Planes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Rewriting.Computad
noncomputable section
variable {A B : Two.Obj} {I : Type} {R : Rewriting.Rules}
    {Z : Rewriting.Three R} {D : Rewriting.Computad Z}

variable (D : Rewriting.Computad Z)

theorem plane_face (p : D.Globe₂) (e : Bool) :
    D.nerve₂.res (face 2 1 e) p = D.second.inc.app (x := disk₁) (D.edge₂ p e) :=
  (congrArg (fun f => D.nerve₂.res f p) (edge_face e).symm).trans (D.diagram_side p e)

theorem grid_side (p : D.Globe₂) (e : Bool) :
    side 2 1 e (tiles D).obj (grid D p) =
      (cells 2 1).map (tileMap D) (path D (D.edge₂ p e)) := by
  refine ((tiles D).side_cell 1 e p).trans ?_
  rw [plane_face]
  exact (congrArg (globular 2 1).read ((wires D).natural (tiles D)
    D.second.inc (u := disk₁) (D.edge₂ p e)).symm).trans ((globular 2 1).post _ _)

theorem paths_embed :
    Function.Injective (fun p : D.graph.Globe₁ => (cells 2 1).map (tileMap D) (path D p)) := by
  have step (p : D.graph.Globe₁) :
      (cells 2 1).map (tileMap D) (path D p) =
        (tiles D).cell 1 (D.second.inc.app (x := disk₁) p) :=
    ((globular 2 1).post _ _).symm.trans
      (congrArg (globular 2 1).read ((wires D).natural (tiles D) D.second.inc (u := disk₁) p))
  intro p q h
  have t := congrArg ((tiles D).label 1) (((step p).symm.trans h).trans (step q))
  erw [(tiles D).label_cell,(tiles D).label_cell] at t
  exact (D.second.start.right (x := disk₁) p).symm.trans
    ((congrArg (fun b => D.second.start.to.app (x := disk₁) b) (Subtype.ext t)).trans
      (D.second.start.right (x := disk₁) q))

theorem grid_side_eq (p q : D.Globe₂) (e f : Bool) :
    side 2 1 e (tiles D).obj (grid D p) = side 2 1 f (tiles D).obj (grid D q) ↔
      D.edge₂ p e = D.edge₂ q f := by
  rw [grid_side,grid_side]
  exact (paths_embed D).eq_iff

theorem grid_row (p q r : D.Globe₂) :
    axis₀ 1 (tiles D).obj (grid D p) (grid D q) (grid D r) ↔
      Triangle (C := theta 1) D.nerve₂ inner₁ p q r :=
  (tiles D).row_iff D.strict₂

theorem grid_column (p q r : D.Globe₂) :
    axis₁ 0 (tiles D).obj (grid D p) (grid D q) (grid D r) ↔
      Triangle (C := base) (homs (C := theta 1) D.nerve₂) () p q r :=
  (tiles D).stack_iff D.strict₂

end
end WeakUnits.StrictTower.Globes.Planes
