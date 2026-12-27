module
public import WeakUnits.HorizontalScreen
public import WeakUnits.FreeGlobularTest
public import WeakUnits.FullBypass

@[expose] public section

/-! # Recovering horizontal factors and the images of lower inclusions -/

namespace WeakUnits.Rewriting.Computad
open Theta Collapse Interval Stack Theta.GlobularTest
noncomputable section
namespace HorizontalScreen
variable {P : Rules} {Z : Three P} {C : Computad Z}
theorem path_old (u : C.graph.Globe₁) :
    (∃ b, C.first.inc.app (x := disk₁) b = u) ↔ u.total.word = [] := by
  exact (GlobularTest.old C.first (x := disk₁) u).symm.trans List.length_eq_zero_iff

theorem plane_old (p : C.Globe₂) :
    (∃ v, C.second.inc.app (x := disk₂) v = p) ↔ p.principal.val.count = 0 := by
  exact (GlobularTest.old C.second (x := disk₂) p).symm

/-- Reading the lower inclusion extracts the source word of the
principal two-cell, also when the path is empty. -/
theorem plane_word {p : C.Globe₂} {v : C.graph.Globe₁}
    (h : C.second.inc.app (x := disk₂) v = p) : v.total.word = p.principal.val.src := by
  subst p
  have b : (show C.Globe₂ from C.second.inc.app (x := disk₂) v).chain = v :=
    C.second.start.right (x := disk₂) v
  exact congrArg (fun t : C.graph.Globe₁ => t.total.word) b.symm

theorem middle_old {p : C.Globe₂} {v : C.graph.Globe₁}
    (h : C.second.inc.app (x := disk₂) v = p) :
    (∃ b, C.first.inc.app (x := disk₂) b = v) ↔ p.principal.val.src = [] := by
  rw [← plane_word h]
  exact path_old (C := C) v

theorem triple (p : C.Globe₂) (a b c : Cell P)
    (e : p.principal.val = a.tensor (b.tensor c)) :
    ∃ q : C.Face₂ board, C.two.res row.total q = p ∧
      (show C.Globe₂ from C.two.res row.middle q).principal.val = b := by
  obtain ⟨q,w,l,_⟩ := lift₂ p.principal (panel a b c) ((panel_total a b c).trans e.symm)
  refine ⟨q,?_,?_⟩
  · have h : (show C.Globe₂ from C.two.res row.total q).principal.val = p.principal.val :=
      (total_entry q).trans ((congrArg (fun u => (Label.base u).total) w).trans
        ((panel_total a b c).trans e.symm))
    exact Enriched.Boundary.Based.same (Label.globe_ext h) 0 (Nat.zero_le _)
      ((total_src q).trans l)
  exact (middle_entry q).trans
    ((congrArg (fun u => (Label.base u).edge (1 : Fin 3)) w).trans (entry a b c 1))

end HorizontalScreen
end
end WeakUnits.Rewriting.Computad
