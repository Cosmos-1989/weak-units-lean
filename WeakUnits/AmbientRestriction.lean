module
public import WeakUnits.AmbientDegree

@[expose] public section

/-! # Recovery of every top section of a truncated presheaf -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
namespace Ambient
variable {n : Nat} (T : SetPre (theta (n+1)))

variable {N : SetPre (theta n)} (e : SetIso T (N.pull (Reduction.top n).r))

def restrictIso (e : SetIso T (N.pull (Reduction.top n).r)) : SetIso (lower T) N :=
  (e.pull (inc n)).trans (Reduction.restricted (Reduction.inclusion n) N).symm

include e in
theorem covered (z : T.obj (topGlobe (n+1)).obj) : ∃ r, raise T r = z := by
  apply (raised_iff T z).mpr
  intro h
  obtain ⟨y,k⟩ := lower_shape (X := N) (e.to.app z) (Fibre.nd_image e z h)
  exact (tall_iff _ _).mp (top_tall _) ((Reduction.low_iff _ _).mpr ⟨y,k⟩)

theorem natural {U : SetPre (theta (n+1))} (m : NatMap T U)
    (r : (lower T).obj (topGlobe n).obj) :
    raise U (m.app (x := (inc n).obj (topGlobe n).obj) r) = m.app (raise T r) :=
  (m.natural _ _).symm

theorem genuine_degree {A : SetPre (theta n)} {x : A.obj (topGlobe n).obj}
    (h : Nondegenerate (Support.thetaSystem n) A x) : degree A x = n :=
  ((exact_iff _).mpr h).trans (top_size n)

theorem height {r : T.obj (topGlobe (n+1)).obj} (k : Effective T) (p : Fibre T r) :
    heightOf (n+1) p.shape = degree T r :=
  (Dimension.principal k p.label p.nd).symm.trans (congrArg (degree T) p.over)

end Ambient
end
end WeakUnits.Theta
