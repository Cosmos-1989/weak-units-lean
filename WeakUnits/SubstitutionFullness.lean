module
public import WeakUnits.MiddleColumnLift

@[expose] public section

/-! # A substitution preserves and reflects the full-side condition -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse NerveStep GlobularTest HorizontalScreen
noncomputable section
variable {P P' : Rules} {Z : Three P} {Z' : Three P'}
    {C : Computad Z} {D : Computad Z'}
theorem Map₂.full_iff (m : Map₂ C D) (p : C.Globe₂) :
    row.Full D.first.inc D.second.inc (m.grid p) ↔ row.Full C.first.inc C.second.inc p := by
  constructor
  · intro h
    refine ⟨fun u => h.1 ((m.paths_iff (x := disk₂) p).mpr u),?_⟩
    intro z e r k
    apply (m.toMap₁.base_iff r).mp
    exact h.2 (m.two.app z) ((m.two.natural _ _).symm.trans (congrArg m.two.app e))
      (m.one.app r) ((m.second.lower_map r).symm.trans
        ((congrArg m.two.app k).trans (m.two.natural _ _)))
  intro h
  refine ⟨fun u => h.1 ((m.paths_iff (x := disk₂) p).mp u),?_⟩
  intro u e t k
  obtain ⟨z,f,rfl⟩ := m.row_lift p u e
  obtain ⟨r,j,rfl⟩ := m.middle z t k
  exact (m.toMap₁.base_iff r).mpr (h.2 z f r j)

/-- In particular the fullness test is independent of the chosen
history, even if different boxes are identified by substitution. -/
theorem Map₂.history_iff (m : Map₂ C D) (p : C.Globe₂) {v : Path P} {w : Path P'}
    (a : p.principal.val = Cell.ofPath v)
    (b : (m.grid p).principal.val = Cell.ofPath w) :
    Full w.src w.steps ↔ Full v.src v.steps :=
  (HorizontalScreen.history_iff _ b).symm.trans
    ((m.full_iff p).trans (HorizontalScreen.history_iff _ a))

end
end WeakUnits.Rewriting.Computad
