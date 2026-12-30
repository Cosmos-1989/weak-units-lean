module
public import WeakUnits.FreeTowerActiveLifting
public import WeakUnits.UniformAttachments

@[expose] public section

/-! # Recovering a middle path from its image under substitution -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse NerveStep GlobularTest HorizontalScreen
noncomputable section
variable {P P' : Rules} {Z : Three P} {Z' : Three P'}
    {C : Computad Z} {D : Computad Z'} {x : (theta 4).Obj}
theorem Map₁.base_iff (m : Map₁ C D) (s : C.one.obj x) :
    (∃ v, D.first.inc.app v = m.one.app s) ↔ ∃ v, C.first.inc.app v = s := by
  rw [← old_range,← old_range]
  exact C.pathGeometry.detects_old D.pathGeometry m.subst (pulls_discrete _) s

theorem Map₂.paths_iff (m : Map₂ C D) (s : C.two.obj x) :
    (∃ v, D.second.inc.app v = m.two.app s) ↔ ∃ v, C.second.inc.app v = s := by
  rw [← old_range,← old_range]
  exact C.planeGeometry.detects_old D.planeGeometry m.boxes (Pulls.up m.toMap₁.pulls) s

namespace Map₂
variable (m : Map₂ C D)

/-- If the middle column of the image is a path, the original
middle column is a path with that exact image. -/
theorem middle (u : C.two.obj (columnRow (disk 3 1) 3))
    (t : D.one.obj disk₂) (e : D.second.inc.app t = D.two.res row.middle (m.two.app u)) :
    ∃ r, C.second.inc.app r = C.two.res row.middle u ∧ m.one.app r = t := by
  have a := e.trans (m.two.natural row.middle u).symm
  obtain ⟨r,h⟩ := (m.paths_iff _).mp ⟨t,a⟩
  refine ⟨r,h,D.second.inc_inj ?_⟩
  exact (m.second.lower_map _).symm.trans ((congrArg m.two.app h).trans a.symm)

theorem row_lift (p : C.Globe₂) (u : D.two.obj (columnRow (disk 3 1) 3))
    (e : D.two.res row.total u = m.grid p) :
    ∃ z, C.two.res row.total z = p ∧ m.two.app z = u := by
  have t : (Support.thetaSystem 4).active row.total :=
    ⟨⟨rfl,rfl⟩,fun _ _ _ => (Support.thetaSystem 3).active_id _⟩
  have h : Pulls m.two := Pulls.up (Pulls.up m.pulls)
  obtain ⟨z,g,_⟩ := h (x := disk₂) p row.total t u e
  exact ⟨z,g⟩
end Map₂

end
end WeakUnits.Rewriting.Computad
