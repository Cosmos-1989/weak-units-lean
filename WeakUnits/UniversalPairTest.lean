module
public import WeakUnits.UniversalPairLabelling
public import WeakUnits.DiscreteFibreTest

@[expose] public section

/-! # Testing all top fibres against one free lower category -/

namespace WeakUnits.Theta.UniversalPair
open Site Collapse
noncomputable section
variable {n m : Nat} {N M : SetPre (theta n)} {X Y : Pre (theta (n+1))}

/-- No fibrancy or locality assumption is needed for the top shape alone. -/
theorem at_globe :
    (topRim n).ZeroFibres X ↔ ∀ u : Label X, Pasting.Truncated (TopPair.total u) := by
  constructor
  · intro k u
    exact TopPair.total_zero u (fun p => k (TopPair.labelled p u))
  intro t p
  have w : Pasting.Truncated ((topRim n).fibre X (value (choose p))) :=
    TopPair.stratum_zero (choose p) (generator n) (t (choose p))
  rw [value_choose] at w
  exact @w

theorem all_shapes (k : SegalFibrant (Support.thetaSystem (n+1)) X) :
    (topRim n).ZeroFibres X ↔ ∀ u : Label X, (assigned u).Truncated := by
  constructor
  · intro h u
    exact fun z => (assigned_boundary u (presentation n).strict k h).weak z
  intro t
  exact at_globe.mpr fun u => t u (topGlobe (n+1)).obj

theorem all_strict_inputs (k : SegalFibrant (Support.thetaSystem (n+1)) X) :
    (topRim n).ZeroFibres X ↔
      ∀ {M : SetPre (theta n)}, PresentationByCategory M →
      ∀ a : Transform M.const (X.pull (Reduction.top n).i), (assigned a).Truncated :=
  ⟨fun h {_} M a z => (assigned_boundary a M.strict k h).weak z,
    fun h => (all_shapes k).mpr (h (presentation n))⟩

end
end WeakUnits.Theta.UniversalPair
