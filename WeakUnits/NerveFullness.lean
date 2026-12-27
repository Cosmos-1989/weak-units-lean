module
public import WeakUnits.ReadHorizontalFactors

@[expose] public section

/-! # Equivalence of internal fullness and full support in histories -/

namespace WeakUnits.Rewriting.Computad
open Theta Collapse Interval Stack Theta.GlobularTest
noncomputable section
namespace HorizontalScreen
variable {P : Rules} {Z : Three P} {C : Computad Z}
theorem full_iff (p : C.Globe₂) :
    row.Full C.first.inc C.second.inc p ↔ Bypass.Supported p.principal.val := by
  constructor
  · intro h
    refine ⟨fun w => h.1 ((plane_old p).mpr w),?_⟩
    intro a c z e
    obtain ⟨u,r,w⟩ := triple p a (Cell.id z) c e
    let q : C.Globe₂ := C.two.res row.middle u
    have m : q.principal.val = Cell.id z := w
    obtain ⟨v,k⟩ := (plane_old q).mpr (by rw [m]; rfl)
    exact (congrArg Cell.src m).symm.trans ((middle_old k).mp (h.2 u r v k))
  intro h
  refine ⟨fun e => h.1 ((plane_old p).mp e),?_⟩
  intro u e t k
  let q : C.Face₂ board := u
  let y : C.Globe₂ := C.two.res row.middle q
  have g : y.principal.val.count = 0 := (plane_old y).mp ⟨t,k⟩
  have v : y.principal.val = Cell.id y.principal.val.src := (Cell.zero_iff _).mp g
  apply (middle_old (p := y) k).mpr
  apply h.2 (q.panel.base.edge (0 : Fin 3)) (q.panel.base.edge (2 : Fin 3))
  have f : p.principal.val = q.panel.base.total :=
    (congrArg (fun p : C.Globe₂ => p.principal.val) e.symm).trans (total_entry q)
  exact f.trans ((entries q.panel).trans (congrArg (fun b : Cell P =>
    Cell.tensor (q.panel.base.edge (0 : Fin 3)) (b.tensor (q.panel.base.edge (2 : Fin 3))))
      ((middle_entry q).symm.trans v)))

/-- The internal test in the nerve agrees with the requirement on
each history representing the two-cell. -/
theorem history_iff (p : C.Globe₂) {v : Path P} (e : p.principal.val = Cell.ofPath v) :
    row.Full C.first.inc C.second.inc p ↔ Full v.src v.steps :=
  (full_iff p).trans ((iff_of_eq (congrArg Bypass.Supported e)).trans (Bypass.supported_iff v))

end HorizontalScreen
end
end WeakUnits.Rewriting.Computad
