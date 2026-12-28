module
public import Geometry.Winding

@[expose] public section

/-! # Lifting simplex charts to the real covering of the unit circle -/

namespace WeakUnits.Geometry.IntegralPath
open CategoryTheory Opposite Limits
open SSet Convexity
open scoped Simplicial BigOperators
open Pasting Pasting.Integral
noncomputable section
variable {X Y : Pasting.Simp} {m n : ℕ}

open scoped unitInterval
open Convexity.ConvexSpace

def segment (a : Point n) : C(I × Point n,Point n) where
  toFun p := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) a p.2
  continuous_toFun := by
    apply continuous_weights
    intro i
    simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      add_apply,smul_apply,smul_eq_mul]
    fun_prop

theorem segment_start (a x : Point n) : segment a (0,x) = a := by
  simp [segment]

theorem segment_finish (a x : Point n) : segment a (1,x) = x := by
  simp [segment]

def represent (t : Circle) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective t)

theorem rep (t : Circle) : (represent t : Circle) = t :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective t)

theorem lift_simplex (s : C(Point n,Circle)) :
    ∃ u : C(Point n,ℝ), ∀ x, (u x : Circle) = s x := by
  let a : Point n := StdSimplex.single 0
  let H := s.comp (segment a)
  let g := ContinuousMap.const (Point n) (represent (s a))
  have e (x : Point n) : (g x : Circle) = H (0,x) := by
    change (represent (s a) : Circle) = s (segment a (0,x))
    rw [rep,segment_start]
  let L := cover.liftHomotopy H g (fun a => (e a).symm)
  refine ⟨⟨fun x => L (1,x),by fun_prop⟩,fun x => ?_⟩
  exact (congrFun (cover.liftHomotopy_lifts H g (fun a => (e a).symm)) (1,x)).trans
    (congrArg s (segment_finish a x))

end
end WeakUnits.Geometry.IntegralPath
