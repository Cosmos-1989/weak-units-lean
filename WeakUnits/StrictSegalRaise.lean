module
public import WeakUnits.ReindexEnriched
public import WeakUnits.StrictNerve
public import WeakUnits.StrictRestriction

@[expose] public section

/-! # Stability of strict nerves under dimension raising -/
namespace WeakUnits.Theta
open Site Interval Strings
noncomputable section
variable {n : Nat} {K : SetPre (theta n)}
def collapsePoint (M : SetPre (theta 0)) :
    SetIso (discrete (theta 1) (M.obj ())) (M.pull (Reduction.top 0).r) where
  to := ⟨id,fun _ b => (M.ident b).symm⟩
  inv := ⟨id,fun _ b => M.ident b⟩
  left _ := rfl
  right _ := rfl

theorem PresentationByCategory.raise_strict (p : PresentationByCategory K) :
    StrictSegal (Support.thetaSystem (n+1)) (K.pull (Reduction.top n).r) := by
  induction p with
  | zero M =>
    exact fun x => (theta_constant 1 x (M.obj ())).transfer (collapsePoint M)
  | @succ n M A e _ ih =>
    let c := (Collapse.thetaClosed (n+1)).connected
    let F := (Reduction.top n).r
    let B := A.reindex F c
    let a := (A.nerveReindex F c).trans (e.symm.pull F.slots)
    exact fun x => (nerve_strict B (theta_constant (n+1)) ih x).transfer a

/-- The strict Segal condition survives insertion of identity cells
in a new top dimension, including on shapes using that dimension. -/
theorem Reduction.raise_strict (k : StrictSegal (Support.thetaSystem n) K) :
    StrictSegal (Support.thetaSystem (n+1)) (K.pull (top n).r) :=
  (PresentationByCategory.recognize K k).raise_strict

theorem Reduction.raise_strict_iff :
    StrictSegal (Support.thetaSystem (n+1)) (K.pull (top n).r) ↔
      StrictSegal (Support.thetaSystem n) K := by
  refine ⟨fun h => ?_,raise_strict⟩
  have v := (strictBelow (N := K.pull (top n).r)).mp (fun x _ => h x)
  exact fun x => (v x).transfer (restricted (inclusion n) K).symm

end
end WeakUnits.Theta
