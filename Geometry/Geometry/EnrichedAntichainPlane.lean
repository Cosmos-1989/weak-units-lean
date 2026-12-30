module
public import Geometry.StrictDiscretePlane
public import WeakUnits.StrictPlaneSides

@[expose] public section

/-! # Realizing the discrete subcollection by a free enriched two-category -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)

open Globes Globes.Planes

abbrev Plane := P.C.barPlane

abbrev Tile := TopCells 2 (tiles (Plane P)).obj

def asTiles : (Plane P).Globe₂ ≃ Tile P where
  toFun := grid (Plane P)
  invFun := (tiles (Plane P)).label 2
  left_inv := (tiles (Plane P)).label_cell 2
  right_inv := (tiles (Plane P)).cell_label 2

def internalPlane : Tile P ≃ Antichains P := (asTiles P).symm.trans (letters P)

theorem tile_image (p : (Plane P).Globe₂) : internalPlane P (asTiles P p) = letters P p :=
  congrArg (letters P) ((asTiles P).symm_apply_apply _)

theorem tile_row (u v w : Tile P) :
    axis₀ 1 (tiles (Plane P)).obj u v w ↔
    axis₀ 2 P.T (internalPlane P u).val (internalPlane P v).val (internalPlane P w).val := by
  obtain ⟨p,rfl⟩ := (asTiles P).surjective u
  obtain ⟨q,rfl⟩ := (asTiles P).surjective v
  obtain ⟨r,rfl⟩ := (asTiles P).surjective w
  rw [tile_image,tile_image,tile_image]
  exact (grid_row _ p q r).trans (across P p q r).symm

theorem tile_column (u v w : Tile P) :
    axis₁ 0 (tiles (Plane P)).obj u v w ↔
    axis₁ 1 P.T (internalPlane P u).val (internalPlane P v).val (internalPlane P w).val := by
  obtain ⟨p,rfl⟩ := (asTiles P).surjective u
  obtain ⟨q,rfl⟩ := (asTiles P).surjective v
  obtain ⟨r,rfl⟩ := (asTiles P).surjective w
  rw [tile_image,tile_image,tile_image]
  exact (grid_column _ p q r).trans (along P p q r).symm

theorem tile_old (i : P.I) :
    (internalPlane P (asTiles P ((Plane P).letter₂ (.inr i)))).val =
      topIdentity 2 P.T ((cells 3 2).map P.k (P.s i)) := by
  rw [tile_image]
  exact old_generator P i

theorem tile_new (z : P.J) :
    (internalPlane P (asTiles P ((Plane P).letter₂ (.inl z)))).val = P.u z := by
  rw [tile_image]
  exact new_generator P z

/-- All tests of freeness quantify over arbitrary strict two-categories
and strict two-functors. No chart is required of the target. -/
theorem free_plane :
    (∀ (A : Two.Obj) (b : P.C.graph.Obj → (cells 2 0).obj A),
      ∃! p : Two.Hom (points (Plane P)).obj A, ∀ i,
        (cells 2 0).map p (node (Plane P) i) = b i) ∧
    Generated (n := 2) 0 (edgeMap (Plane P))
      (fun i => path (Plane P) (P.C.graph.letter₁ i))
      (fun i e => node (Plane P) (if e then P.C.graph.dst i else P.C.graph.src i)) ∧
    (∀ i e, ¬ ∃ b, (cells 2 1).map (edgeMap (Plane P)) b =
      path (Plane P) ((Plane P).box_end i e)) ∧
    Generated (n := 2) 1 (tileMap (Plane P))
      (fun i => asTiles P ((Plane P).letter₂ i))
      (fun i e => path (Plane P) ((Plane P).box_end i e)) :=
  ⟨fun _ b => free_vertices _ b,free_paths _,positive _,free_tiles _⟩

end
end WeakUnits.Geometry.Subdivision.StrictHistories
