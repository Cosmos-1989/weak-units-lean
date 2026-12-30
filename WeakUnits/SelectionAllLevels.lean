module
public import WeakUnits.SelectionClosed

@[expose] public section

/-! # Binary diagrams for each of the selected layers -/
namespace WeakUnits.Rewriting.Computad.Ambient
open Theta Theta.Site Theta.Strings Theta.Collapse Theta.Collapse.Wreath
open Cells Construction.Tower
open StrictTower.Globes (Joins face)
open StrictTower.Globes.Selection
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} (D : Ambient C)

def read₀ : StrictTower.Globes.Selection.Reading D.nerve (objects D.selected.O) where
  label a := D.points.val a
  inj a := D.points.one a
  product p := False.elim p

def read₁ : StrictTower.Globes.Selection.Reading D.nerve D.selected.one where
  label a t := (D.forgetEndpoints a).app (x := (theta 3).pt) (D.paths.val a t)
  inj a := ((D.closed₁ a).one _).comp (D.paths.one a)
  product := by
    intro i a b c p x y
    change Joins 4 1 i.val D.nerve _ _
      ((D.forgetEndpoints c).app (x := (theta 3).pt) (D.paths.val c (D.paths.mul p x y)))
    erw [D.paths.value p x y]
    exact D.traces₁ 0 p _ _

def read₂ : StrictTower.Globes.Selection.Reading D.nerve D.selected.two where
  label a t := (D.forgetPaths a).app (x := (theta 2).pt) (D.diagrams.val a t)
  inj a := ((D.closed₂ a).one _).comp (D.diagrams.one a)
  product := by
    intro i a b c p x y
    change Joins 4 2 i.val D.nerve _ _
      ((D.forgetPaths c).app (x := (theta 2).pt) (D.diagrams.val c (D.diagrams.mul p x y)))
    erw [D.diagrams.value p x y]
    exact D.traces₂ 0 p _ _

def read₃ : StrictTower.Globes.Selection.Reading D.nerve D.selected.three where
  label a t := (D.forgetGrids a).app (x := (theta 1).pt) (D.changes.val a t)
  inj a := ((D.closed₃ a).one _).comp (D.changes.one a)
  product := by
    intro i a b c p x y
    change Joins 4 3 i.val D.nerve _ _
      ((D.forgetGrids c).app (x := (theta 1).pt) (D.changes.val c (D.changes.mul p x y)))
    erw [D.changes.value p x y]
    exact D.traces₃ 0 p _ _

def read₄ : StrictTower.Globes.Selection.Reading D.nerve D.selected.four where
  label _ := D.tile
  inj _ := D.tile_injective _
  product p x y := D.selected_product p x y

theorem edge_boundary : StrictTower.Globes.Selection.Adjacent D.read₀ D.read₁ := by
  intro a x e
  cases e
  · exact (D.path x).property.1
  exact (D.path x).property.2

theorem plane_boundary : StrictTower.Globes.Selection.Adjacent D.read₁ D.read₂ := by
  intro a x e
  cases e
  · exact D.front x
  exact D.back x

theorem volume_boundary : StrictTower.Globes.Selection.Adjacent D.read₂ D.read₃ := by
  intro a x e
  have t := D.change_face x e
  cases e
  · rw [face₃_false] at t
    exact t
  rw [face₃_true] at t
  exact t

theorem top_boundary : StrictTower.Globes.Selection.Adjacent D.read₃ D.read₄ := by
  intro a x e
  have t := D.tile_face x e
  cases e
  · rw [face₄_false] at t
    exact t
  rw [face₄_true] at t
  exact t

end
end WeakUnits.Rewriting.Computad.Ambient
