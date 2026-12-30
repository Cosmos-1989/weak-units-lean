module
public import WeakUnits.SelectionAllLevels

@[expose] public section

/-! # The selected four-category in any realization of the unital nerve -/
namespace WeakUnits.Rewriting.Computad.Ambient
open Theta Theta.Site Theta.Strings Theta.Collapse Theta.Collapse.Wreath
open Cells Construction.Tower
open StrictTower.Globes (Joins face)
open StrictTower.Globes.Selection
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} (D : Ambient C)

open StrictTower.Globes.Boundary (Realized)
open StrictTower.Globes (side productAt TopCells)

variable (X : Realized D.nerve)

theorem levels :
    Embeds D.read₀ X ∧ Embeds D.read₁ X ∧ Embeds D.read₂ X ∧ Embeds D.read₃ X ∧ Embeds D.read₄ X := by
  have h₀ := StrictTower.Globes.Selection.initial X D.read₀
  have h₁ := h₀.step D.edge_boundary
  have h₂ := h₁.step D.plane_boundary
  have h₃ := h₂.step D.volume_boundary
  exact ⟨h₀,h₁,h₂,h₃,h₃.step D.top_boundary⟩

abbrev topValue {a : D.Frame} (x : D.selected.four.X a) : TopCells 4 X.obj :=
  value D.read₄ X a x

theorem exactly {a : D.Frame} (v : TopCells 4 X.obj) :
    (∀ e, side 4 3 e X.obj v = value D.read₃ X a.wall (D.flank a e)) ↔
      ∃ x : D.selected.four.X a, D.topValue X x = v ∧
        ∀ y : D.selected.four.X a, D.topValue X y = v → y = x := by
  constructor
  · intro h
    obtain ⟨x,u⟩ := D.tile_onto a (X.extract 4 v) (by
      intro e
      apply X.eval_inj 3
      erw [StrictTower.Globes.Boundary.rim₄,← X.eval_side 3 e (X.extract 4 v),X.eval_extract]
      exact h e)
    have t : D.topValue X x = v :=
      (congrArg (X.eval 4) u).trans (X.eval_extract 4 _)
    exact ⟨x,t,fun y w => value_inj D.read₄ X a (w.trans t.symm)⟩
  rintro ⟨x,rfl,_⟩ e
  exact boundary _ _ X D.top_boundary x e

variable {i : Fin 4} {a b : D.Frame}

theorem all_matching (i : Fin 4) (x : D.selected.four.X a) (y : D.selected.four.X b) :
    (∃ c, D.selected.three.Join i a b c) ↔
      ∃ z, productAt 4 4 i.val X.obj (D.topValue X x) (D.topValue X y) z :=
  (D.levels X).2.2.2.2.matching (Nat.le_refl 4) i.isLt x y

theorem closed_products (i : Fin 4) (x : D.selected.four.X a) (y : D.selected.four.X b)
    (z : TopCells 4 X.obj) :
    productAt 4 4 i.val X.obj (D.topValue X x) (D.topValue X y) z ↔
      ∃ c, ∃ p : D.selected.three.Join i a b c, D.topValue X (D.selected.four.op p x y) = z :=
  (D.levels X).2.2.2.2.closed (Nat.le_refl 4) i.isLt x y z

end
end WeakUnits.Rewriting.Computad.Ambient
