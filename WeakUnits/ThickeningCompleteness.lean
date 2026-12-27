module
public import WeakUnits.SlotwiseCompleteness

@[expose] public section

/-! # Completeness on the top globe propagates to every thickened theta shape -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat}


namespace Thicken
open Collapse.Wreath

open Outer.UnitPaths.Globe (cutLast)
variable {X : Pre (theta (n+1))} {Y : Pre (siteCat (n+1))} {m : Nat}

open Pasting.Degeneracy (inject)
open Boundary (under)
variable {Z : Simp} {A : Boundary (restrict (site (n+1)) X) Z}

def AtGlobe (X : Pre (theta (n+1))) :=
  HEquiv (inject (X.act ((shrink n).val (topGlobe n).obj)))

theorem descend {X : Pre (theta (n+2))} (h : AtGlobe X) :
    AtGlobe (n := n) (under X) := by
  unfold AtGlobe at h
  change HEquiv (inject (X.act ((shrink n).lifted (susp (topGlobe n).obj)))) at h
  rw [suspended] at h
  exact h

variable (k : A.Good (Support.thetaSystem (n+1))) (z : KanObject Z) (h : AtGlobe X)
include k z h

theorem propagate (x : (theta n).Obj) : HEquiv (inject (X.act ((shrink n).val x))) := by
  induction n generalizing Z with
  | zero => exact h
  | succ n ih =>
    exact row_equiv (shrink n) X x A k z
      (fun i => ih k.next (k.tests.ends_kan z) (descend h) (Shape.slot x i))

omit k z h in
theorem complete (s : SegalFibrant (Support.thetaSystem (n+1)) X) (t : AtGlobe X) :
    Complete X :=
  fun x _ => propagate (Boundary.good s (site (n+1))) (Pasting.discrete_kan Unit) t x

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
