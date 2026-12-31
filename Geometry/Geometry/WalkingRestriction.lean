module
public import WeakUnits.WalkingIsomorphismAxes
public import Geometry.KanQuillenTests
public import Geometry.ThetaDiagrams

@[expose] public section

/-! # Restriction to the initial object of the walking isomorphism in the Kan–Quillen model -/
namespace WeakUnits.Geometry.Sites.RezkTests
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.Outer Theta.Positive.Outer.Axes
open WeakUnits.Rezk.Kan WeakUnits.Rezk.Kan.Basis
open Theta.Positive.Boundary Support
noncomputable section
local instance : ModelCategory SSet.{0} := KanQuillen.model
variable {C : Theta.Cat} {n m : ℕ} {Z : Pasting.Simp}
def initialVertex := Line.indexed (incl CSS.origin)

def axisMap (X : Pre (wreath C)) := Geometry.arrow (initialVertex.into (line X))

theorem fibration {T : Pre (theta (n+1))} (h : SegalFibrant (thetaSystem (n+1)) T) :
    Fibration (axisMap (C := theta n) T) := by
  apply Small.fibration
  exact Entire.kan (Line.indexed_mono (fun _ _ _ _ e => Subtype.ext e))
    (segal_line h).injective

theorem lifting (X : Pre (wreath C)) : Small.Trivial (axisMap X) ↔ Walking X := by
  rw [Small.trivial_iff,Walking,Line.restriction]
  rfl

theorem walking_iff_weak {T : Pre (theta (n+1))} (h : SegalFibrant (thetaSystem (n+1)) T) :
    Walking (C := theta n) T ↔ WeakEquivalence (axisMap (C := theta n) T) := by
  exact ((lifting (C := theta n) T).symm.trans (KanQuillen.acyclic_fibration_iff _).symm).trans
    ⟨And.right,fun w => ⟨fibration h,w⟩⟩

end
end WeakUnits.Geometry.Sites.RezkTests
