module
public import WeakUnits.HorizontalSegalLine

@[expose] public section

/-! # Completeness of the outer axis is the restriction test at the walking isomorphism -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
open WeakUnits.Rezk.Kan WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer

/-- On the ordinary horizontal simplicial space, restrict a diagram of the
walking isomorphism to the vertex zero. -/
def Walking (X : Pre (wreath C)) : Prop :=
  Trivial (WeakUnits.Rezk.Kan.restrict (incl CSS.origin) (Line.read (line X)))

theorem walking_axis {T : Pre (theta (n+1))} (k : SegalFibrant (thetaSystem (n+1)) T) :
    Walking (C := theta n) T ↔ Direct.Axis (C := theta n) T := by
  let U := line (C := theta n) T
  have s := segal_line k
  have e := Line.segal_of s
  have t : Walking (C := theta n) T ↔ Basis.Complete (Line.read U) :=
    ⟨fun h => ⟨e.1,e.2,h⟩,fun h => h.2.2⟩
  rw [t,Line.complete_iff,← Direct.complete_iff,Direct.segal_iff]
  exact ⟨fun h => (axis_line T).mp h.2.1,
    fun h => ⟨s,(axis_line T).mpr h,trivial⟩⟩

end
end WeakUnits.Theta.Positive.Outer.Axes
