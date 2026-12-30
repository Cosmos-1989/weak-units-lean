module
public import WeakUnits.TowerTables

@[expose] public section

/-! # Connected ports and small branching in any free two-stage tower -/
namespace WeakUnits.Theta.Indexed.Computads.Adjoin
open Site Positive Positive.PureSite
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource
open CellLevel Bundle Assignment Canonical
open Cells.Native.Diagram
open Positive.PureSite.Term (Cell Presentation presentations change inverseChange)
open Plane.Band Plane.Panel Plane.Tiling
noncomputable section
variable {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)

open Plane.Ports Plane.Wiring.Address
variable (p : Cell (at₂.hi.nerve Y.out))

theorem tower_contraction (h : Centred (Tiling.Refines (x := tile X Y p))) :
    Nonempty (Bar.Contracts (presentations p)) := by
  obtain ⟨k⟩ := table_contraction (PathCode.widths X.E) h
  refine ⟨k.retract (tableRead X Y p) (tableWrite X Y p) ?_⟩
  rw [restore]
  exact ⟨fun i => (presentations p).one i,fun f =>
    ((presentations p).right f).trans ((presentations p).left f).symm⟩

theorem tower_small (a : ¬ Y.generator p) (b : number (PathCode.widths X.E) (tile X Y p) ≤ 1) :
    Nonempty (Bar.Contracts (presentations p)) :=
  tower_contraction X Y p (small_joins _ _ (mt (tile_generator X Y p).mpr a) b)

theorem tower_columns {m R} (d : Draw (PathCode.widths X.E) (tile X Y p)
    (roots (PathCode.widths X.E) (tile X Y p)) m R) :
    (Reachable R ↔ Function.Surjective (asTable (x := tile X Y p))) ∧
    (¬ Reachable R → Nonempty (Bar.Contracts (presentations p))) ∧
    (Reachable R → Panel.diagram (PathCode.widths X.E) (planeWord X Y p)) := by
  refine ⟨(no_seam d).trans (Tiling.horizontal (PathCode.widths X.E) _).2.2.1,?_,?_⟩
  · intro h
    apply Classical.byContradiction
    exact fun k => h ((no_seam d).mpr fun _ _ q =>
      k (tower_contraction X Y p (joined_at_seam (PathCode.widths X.E) q)))
  intro h
  exact (connected_iff _ _).mpr fun {a b} => (no_seam d).mp h a b

end
end WeakUnits.Theta.Indexed.Computads.Adjoin
