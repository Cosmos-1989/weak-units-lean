module
public import WeakUnits.StrictLowerComparison
public import WeakUnits.PanelTriangles

@[expose] public section

/-! # The graphs of both compositions in a freely generated positive plane -/
namespace WeakUnits.Rewriting
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Interval Interval.Enriched Interval.Stack Strict3
noncomputable section
variable {P : Rules} {Z : Three P} {D : Computad Z}

open StrictTower.Globes (face)
open Interval.Enriched.Boundary (Based)

namespace Computad
variable {p q r : D.Globe₂}

theorem across_iff :
    Triangle (C := theta 1) D.nerve₂ inner₁ p q r ↔
      p.dst = q.src ∧ D.across p q = r := by
  constructor
  · intro h
    have e : p.dst = q.src := by
      obtain ⟨a,rfl,rfl,rfl⟩ := h
      rfl
    exact ⟨e,(row_triangle e).unique h (spine (S := Support.thetaSystem 1) D.strict₂)⟩
  rintro ⟨e,rfl⟩
  exact row_triangle e

theorem plane_meeting (h : Triangle (C := base) (homs (C := theta 1) D.nerve₂) () p q r) :
    p.principal.val.dst = q.principal.val.src := by
  have v : Triangle (C := base) (homs (C := theta 1) (free P).plane.nerve)
      () p.panel q.panel r.panel :=
    h.map ((Columns.forget D.low.plane).pull (suspension (theta 1)))
  have k := Columns.ordinal (A := (free P).vertical) (v.map (arrowIso (free P).plane).to)
  rw [← D.horizontal_total p,← D.horizontal_total q]
  exact k.1

theorem along_iff :
    Triangle (C := base) (homs (C := theta 1) D.nerve₂) () p q r ↔
      p.src = q.src ∧ ∃ e : p.principal.val.dst = q.principal.val.src, D.along p q e = r := by
  constructor
  · intro h
    have e : p.src = q.src := by
      obtain ⟨a,rfl,rfl,rfl⟩ := h
      rfl
    exact ⟨e,plane_meeting h,(stack_triangle (plane_meeting h) e).unique h
      (spine (S := Support.thetaSystem 0) (hom_strict (theta_constant 1) D.strict₂))⟩
  rintro ⟨e,t,rfl⟩
  exact stack_triangle t e

end Computad

end
end WeakUnits.Rewriting
