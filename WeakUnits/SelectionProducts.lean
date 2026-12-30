module
public import WeakUnits.FamilyProductWitnesses

@[expose] public section

/-! # All four products of selected cells have binary witnesses in the ambient nerve -/
namespace WeakUnits.Rewriting.Computad.Ambient
open Theta Theta.Site Theta.Strings Theta.Collapse Theta.Collapse.Wreath
open Cells Construction.Tower
open StrictTower.Globes (Joins)
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} (D : Ambient C)

theorem traces₁ (k : Nat) : Family.Traces (k := k+1) (K := D.nerve)
    D.lines (disk 3 k) (fun a t => (D.forgetEndpoints a).app t) := by
  have e : Family.Traces (k := k+1) (K := D.nerve) D.bottom
      (susp (C := theta 3) (disk 3 k)) (fun _ t => t) :=
    Family.traces_start D.nerve D.strict (k+1)
  exact (Family.Traces.next (n := 3) (y := disk 3 k) e (fun _ _ _ _ h => h)).pull D.pairs

theorem traces₂ (k : Nat) : Family.Traces (k := k+2) (K := D.nerve)
    D.planes (disk 2 k) (fun a t => (D.forgetPaths a).app t) := by
  have e := D.traces₁ (k+1)
  exact (Family.Traces.next (n := 2) (y := disk 2 k) e
    (fun a _ _ _ h => h.map (D.forgetEndpoints a))).pull D.paths.face

theorem traces₃ (k : Nat) : Family.Traces (k := k+3) (K := D.nerve)
    D.volumes (disk 1 k) (fun a t => (D.forgetGrids a).app t) := by
  have e := D.traces₂ (k+1)
  exact (Family.Traces.next (n := 1) (y := disk 1 k) e
    (fun a _ _ _ h => h.map (D.forgetPaths a))).pull D.diagrams.face

theorem traces₄ : Family.Traces (k := 4) (K := D.nerve)
    D.top (disk 0 0) (fun a t => (D.forgetChanges a).app t) := by
  have e := D.traces₃ 1
  exact (Family.Traces.next (n := 0) (y := disk 0 0) e
    (fun a _ _ _ h => h.map (D.forgetGrids a))).pull D.changes.face

theorem selected_product {i : Fin 4} {a b c : D.Frame} (p : D.selected.three.Join i a b c)
    (x : D.selected.four.X a) (y : D.selected.four.X b) :
    Joins 4 4 i.val D.nerve (D.tile x) (D.tile y) (D.tile (D.selected.four.op p x y)) :=
  D.traces₄ p x y

theorem selected_iff {i : Fin 4} {a b c : D.Frame} (p : D.selected.three.Join i a b c)
    (x : D.selected.four.X a) (y : D.selected.four.X b) (z : D.selected.four.X c) :
    D.selected.four.op p x y = z ↔ Joins 4 4 i.val D.nerve (D.tile x) (D.tile y) (D.tile z) := by
  constructor
  · rintro rfl
    exact D.selected_product p x y
  exact fun h => D.tile_injective c ((D.selected_product p x y).unique h D.strict)

end
end WeakUnits.Rewriting.Computad.Ambient
