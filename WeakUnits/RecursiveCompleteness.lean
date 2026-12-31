module
public import WeakUnits.DirectBoundaryHoms

@[expose] public section

/-! # The recursive hom criterion for Rezk completeness in every finite dimension -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
variable {T : Pre (theta (n+1))}

theorem homs_segal (k : SegalFibrant (thetaSystem (n+1)) T)
    (a b : Direct.Objects (C := theta n) T) :
    SegalFibrant (thetaSystem n) (Direct.hom T a b) :=
  Action.hom_segal (over_closed k.injective (site (n+1))) (good k _) rfl

theorem by_homs (k : SegalFibrant (thetaSystem (n+1)) T) :
    CompleteSegal T ↔
      Direct.Axis (C := theta n) T ∧
        ∀ a b : Direct.Objects (C := theta n) T, CompleteSegal (n := n) (Direct.hom T a b) := by
  have d := good k (site (n+1))
  have l : LiftsOver (closed (site (n+1)) T) := over_closed k.injective (site (n+1))
  constructor
  · intro h
    exact ⟨((Direct.complete_iff T).mpr h).2.1,fun a b => h.hom a b⟩
  rintro ⟨e,h⟩
  refine ⟨k,?_,?_⟩
  · exact ((Direct.axis_eq _).trans (Rect.Direct.complete_iff.trans
      (Rect.Prolong.Full.axis_iff d))).mp e
  exact (by_boundary d.next (l.next d) (d.tests.ends_kan (Pasting.discrete_kan _))).mpr
    (fun p => inner_fibre d l p (h p.left p.right))

theorem walking_homs (k : SegalFibrant (thetaSystem (n+1)) T) :
    CompleteSegal T ↔
      Walking (C := theta n) T ∧
        ∀ a b : Direct.Objects (C := theta n) T, CompleteSegal (n := n) (Direct.hom T a b) :=
  (by_homs k).trans (and_congr (walking_axis k).symm Iff.rfl)

end
end WeakUnits.Theta.Positive.Outer.Axes
