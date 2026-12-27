module
public import WeakUnits.AmbientRestriction

@[expose] public section

/-! # Zero-dimensional reduced presentations are globes -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
namespace Ambient
variable {n : Nat} (T : SetPre (theta (n+1)))

theorem zero_globe {m : Nat} {N : SetPre (theta m)} (h : Effective N)
    {x} (a : N.obj x) (u : Nondegenerate (Support.thetaSystem m) N a)
    (z : degree N (total (X := N) a) = 0) : (Support.thetaSystem m).globe x := by
  induction m with
  | zero => trivial
  | succ m ih =>
    have g := low_of_total h a u (fun b => Nat.succ_ne_zero m ((genuine_degree b).symm.trans z))
    obtain ⟨y,rfl⟩ := (Reduction.low_iff _ _).mp g
    apply (Reduction.included_globe m y).mpr
    apply ih (h.restrict (Reduction.inclusion m)) (x := y) a
      ((pull_nd (Reduction.inclusion m) (X := N) (a := y) _).mpr u)
    exact (raise_degree N _).symm.trans
      ((congrArg (degree N) (total_raise N (x := y) a)).symm.trans z)

theorem of_vertex {m : Nat} {N : SetPre (theta m)} (h : Effective N)
    {r : N.obj (topGlobe m).obj} (z : degree N r = 0) (p : Fibre N r) : ¬ p.Proper :=
  fun v => v (zero_globe h p.label p.nd ((congrArg (degree N) p.over).trans z))

end Ambient
end
end WeakUnits.Theta
