module
public import WeakUnits.RecursiveFunctors
public import WeakUnits.RelativeUnitClasses

@[expose] public section

/-! # Equivalence of two cells in the realization of their fixed hom -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Positive
noncomputable section
namespace Recursive
variable {U V W : Four.{0}} (r : Recursive U) (s : Recursive V) (u : StrictMap U V)
def same₀ (U : Four.{0}) : Parallel (objects U.O) :=
  Labels.Related (n := 3) (N := first U) (h := by decide) (D₀ U)

def same₁ (U : Four.{0}) : Parallel U.one :=
  Labels.Related (n := 2) (N := second U) (h := by decide) (D₁ U)

def same₂ (U : Four.{0}) : Parallel U.two :=
  Labels.Related (n := 1) (N := third U) (h := by decide) (D₂ U)

def same₃ (U : Four.{0}) : Parallel U.three :=
  Labels.Related (n := 0) (N := last U) (h := by decide) (D₃ U)

def same₄ (U : Four.{0}) : Parallel U.four :=
  Labels.ClassOf (n := 0) (N := last U) (D₄ U)

include r

theorem same₀_eq : same₀ U = (fun _ => StrictMap.rel0 U) :=
  r.comparisons.rel₀

theorem same₁_eq : same₁ U = U.rel1 :=
  r.comparisons.rel₁

theorem same₂_eq : same₂ U = U.rel2 :=
  r.comparisons.rel₂

theorem same₃_eq : same₃ U = U.rel3 :=
  r.comparisons.rel₃

omit r in
theorem same₄_eq : same₄ U = U.equal4 :=
  Labels.ground_eq (M := last U) (D₄ U)

end Recursive
end
end WeakUnits.Cells.Native.FourNerve
