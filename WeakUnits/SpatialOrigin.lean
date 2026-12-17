module
public import WeakUnits.FlatBases

@[expose] public section

/-! # The exceptional base and the single three-generator -/
namespace WeakUnits.Interval.Stack
open Theta Collapse Join
variable {C : Type} {A B : Category C} {a : C} {T : Stack A B}

theorem place_listed (X : Board) : Listed (Place X) := by
  refine ⟨(List.finRange X.len).flatMap (fun i =>
    (List.finRange (Shape.len (X.slot i))).map (Sigma.mk i)),?_⟩
  rintro ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

namespace Over

noncomputable def point (T : Stack A B) (u : ¬ A.Idle a) (v : ¬ B.Idle a) : Over T a where
  shape := (topGlobe 2).obj
  label := T.globe a
  total := T.globe_total _
  basePos := by
    have h : (T.globe a).base = Chain.single B a :=
      Chain.single_ext ((T.globe_total a).trans (Chain.single_total B a).symm)
    rw [h]
    exact Column.single_pos v
  live _ := Column.single_pos u

theorem first_point (T : Stack A B) (u : ¬ A.Idle a) (v : ¬ B.Idle a) :
    (all T a).First (point T u v) := by
  intro p
  change Over T a at p
  have k := (topGlobe 2).active p.shape
  exact ⟨_,k,Label.globe_ext (((p.label.principal k).trans p.total).trans
    (T.globe_total a).symm)⟩

theorem single_tile (p : Over T a) (g : (Support.thetaSystem 2).globe p.shape)
    (i : Place p.shape) : p.label.tile i = a := by
  have x : 0 < p.shape.len := Nat.zero_lt_of_lt i.1.isLt
  have y : 0 < Shape.len (p.shape.slot i.1) := Nat.zero_lt_of_lt i.2.isLt
  exact ((p.columns i.1).only (Nat.le_antisymm (g.2 i.1).1 y) i.2).trans
    (p.base.only (Nat.le_antisymm g.1 x) i.1)

end Over
end WeakUnits.Interval.Stack

namespace WeakUnits.Rewriting
open Theta Collapse Interval Stack Strict3 Cube Join
variable {P : Rules} {Z : Three P} {a : Cell3 Z}

theorem Cell3.row_nonempty (h : a.count ≠ 0) : ¬ (strict Z).high.row.Idle a :=
  fun e => h (by rw [show a = Cell3.id (Cell.id []) from e]; rfl)

theorem Cell3.col_nonempty (h : a.count ≠ 0) : ¬ (strict Z).high.vertical.Idle a :=
  fun e => h (by rw [show a = Cell3.id (Cell.id a.src.src) from e]; rfl)

noncomputable def spaceOrigin (h : a.count ≠ 0) : (spaceAssembly a).slots.Origin := by
  let b := Over.point (strict Z).high.stack (Cell3.col_nonempty h) (Cell3.row_nonempty h)
  let i : Place b.shape := ⟨(0 : Fin 1),(0 : Fin 1)⟩
  refine (spaceAssembly a).origin b (Over.first_point _ _ _) i ?_
  rintro ⟨j,k⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem spatial_finite (a : Cell3 Z) :
    FiniteOrder (Presentation.all (strict Z) a) :=
  (spaceGrothendieck a).finite ((spaceAssembly a).finite (space_base_finite a)
    (fun p => place_listed (Over.shape p)))

theorem spatial_atomic {z : Z.shape.Box} (p : Spatial (Cell3.single (atom Z z))) :
    (Support.thetaSystem 3).globe p.shape := by
  have g := SpaceBase.raised_globe p.base
  refine ⟨g.1,fun i => ⟨(g.2 i).1,fun j => ⟨?_,fun _ => trivial⟩⟩⟩
  have b := (p.columns ⟨i,j⟩).size (topLength Z)
  change Shape.len _ ≤ (topLength Z).rank (p.base.label.tile ⟨i,j⟩) at b
  rw [p.base.single_tile g] at b
  exact b

end WeakUnits.Rewriting
