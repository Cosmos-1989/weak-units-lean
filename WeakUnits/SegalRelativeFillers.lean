module
public import WeakUnits.RelativeCellularFillers
public import WeakUnits.PrescribedCellValues

@[expose] public section

/-! # Uniform choices for Segal targets in all degrees and relative parameters -/
namespace WeakUnits.Theta.Cellular
open Site
noncomputable section
variable {n : Nat} {I : Type} {P : Shapes (theta n) I} {T : Pre (theta n)}
    {Y : Pasting.Simp} {U V : Pasting.Sub Y}
    (h : ∀ i, SegalTest (P.rim i) (full _)) (g : SegalFibrant (Support.thetaSystem n) T)
include h g in
theorem Shapes.exact_rim (i : I) : Exact T (P.rim i) (full _) :=
  (exact_mapping (top _)).mpr (SegalTest.trivial (h i) _ g)

def Shapes.relative (h : ∀ i, SegalTest (P.rim i) (full _))
    (g : SegalFibrant (Support.thetaSystem n) T) (j : Pasting.Below U V) :
    Relative P (test T j) where
  use := {
    extend := fun i a => ((Shapes.exact_rim h g i.1).prescribed j a i.2).choose
    agrees := fun i a => ((Shapes.exact_rim h g i.1).prescribed j a i.2).choose_spec.1 }
  fixed i a := ((Shapes.exact_rim h g i.1).prescribed j a i.2).choose_spec.2

/-- This version needs no choice of an origin in the parameter space. -/
def Shapes.level (h : ∀ i, SegalTest (P.rim i) (full _))
    (g : SegalFibrant (Support.thetaSystem n) T) (m : Nat) : Fillers P (T.level m) where
  extend i a := (extend_level (SegalTest.trivial (h i) (top _) g) a.map).choose
  agrees i a x s k := congrArg (fun p : NatMap (P.rim i).asPre (T.level m) => p.app (x := x) ⟨s,k⟩)
    (extend_level (SegalTest.trivial (h i) (top _) g) a.map).choose_spec

end
end WeakUnits.Theta.Cellular
