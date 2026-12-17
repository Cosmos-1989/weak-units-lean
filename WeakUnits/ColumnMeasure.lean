module
public import WeakUnits.PositiveSides

@[expose] public section

/-! # Detecting the exterior width of a three-dimensional column -/
namespace WeakUnits.Rewriting
open Interval Theta Stack
variable {P : Rules} {Z : Three P}

noncomputable def columnMeasure (Z : Three P) : Measure (strict Z).direct (strict Z).high.vertical where
  height := topLength Z
  width := spaceLength Z
  upstream h := congrArg Cell.count h.src.symm
  across := by
    rintro a b _ ⟨t,rfl⟩
    exact Axis.count_lower (a := a) (b := b) (d := .vertical) t

theorem column_width {X Y : Stack.Board} {p : (strict Z).Inside Y} (f : Hom X Y) :
    (spaceWidth Z).rank (p.pull f).base.total =
      (p.obj _ (f.outer.bound 0 (Nat.zero_le _)) : Word P).length :=
  congrArg List.length ((p.pull f).base.total_src.trans ((p.pull f).base_vertex _ _))

theorem input_width {X : Stack.Board} (p : (strict Z).Inside X) (i hi) :
    (spaceWidth Z).rank (p.base.part i i (Nat.le_refl _) hi) =
      (p.obj i hi : Word P).length :=
  congrArg List.length (p.base_vertex i hi)

theorem inside_width {X Y : Stack.Board} {p : (strict Z).Inside Y} (f : Hom X Y)
    (h : ¬ (strict Z).high.row.Idle p.base.total) :
    ¬ (strict Z).high.row.Idle (p.pull f).base.total := by
  apply (spaceWidth Z).pos
  rw [column_width,← input_width]
  exact (spaceWidth Z).ne ((spaceGrid Z).toMeasure.live (spacePersists Z)
    (p := p.base) h _ _ _ _)

theorem upper_preserves {X : Stack.Board} {p : (strict Z).Inside X}
    (h : Collapse.Nondegenerate (Support.thetaSystem 2) (strict Z).inside.nerve (x := X) p) :
    Preserves (X := (strict Z).inside.nerve) (Support.thetaSystem 2) (z := X) p :=
  Label.preserves (columnMeasure Z) (columnPersists Z) h

theorem plane_preserves {X : Stack.Board} {p : Label (free P).stack X}
    (h : Collapse.Nondegenerate (Support.thetaSystem 2) (planeNerve P) (x := X) p) :
    Preserves (X := planeNerve P) (Support.thetaSystem 2) (z := X) p :=
  Label.preserves (planeGrid P).toMeasure (planePersists P) h

end WeakUnits.Rewriting
