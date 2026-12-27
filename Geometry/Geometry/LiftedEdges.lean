module
public import Geometry.Winding

@[expose] public section

/-! # An edge lifts with increment equal to its integer cost -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace IntegralPath
variable {J : Ordinary.Category.{0,0}} {a b c : J.Obj}


def arc (e : J.Hom a b) : Path.Homotopic.Quotient (point a) (point b) := .mk (path e)

namespace Cost
variable (d : Cost J)

theorem vertex_zero (a : J.Obj) : d.detector (point a) = 0 := by
  refine (d.formula (Bar.String.const a 0) (StdSimplex.single 0)).trans ?_
  have e : d.integral (Bar.String.const a 0) (StdSimplex.single 0) = 0 := by
    simp [integral,heights,Bar.String.const]
  rw [e,AddCircle.coe_zero]

theorem path_value (e : J.Hom a b) (t : I) :
    d.detector (path e t) = (((t : ℝ) * d.w a b : ℝ) : Circle) := by
  change d.detector (atSimplex _ (Integral.edge e) (StdSimplex.homeomorphI.symm t)) = _
  refine (d.formula (Integral.edge e) (StdSimplex.homeomorphI.symm t)).trans ?_
  have ht : (StdSimplex.homeomorphI.symm t).weights (1 : Fin 2) = (t : ℝ) := by
    rw [← StdSimplex.homeomorphI_apply_coe,Homeomorph.apply_symm_apply]
  change ((∑ j : Fin 2, (StdSimplex.homeomorphI.symm t).weights j *
    (d.heights (Integral.edge e) j : ℝ) : ℝ) : Circle) = _
  rw [Fin.sum_univ_two]
  change (((StdSimplex.homeomorphI.symm t).weights 0 * (d.w a a : ℝ) +
    (StdSimplex.homeomorphI.symm t).weights 1 * (d.w a b : ℝ) : ℝ) : Circle) = _
  rw [d.idle,Int.cast_zero,mul_zero,zero_add,ht]

theorem along (e : J.Hom a b) :
    Shift ((arc e).map d.detector) (d.w a b) := by
  intro v
  let l : C(I,ℝ) := ⟨fun t => v.val + (t : ℝ) * d.w a b,by fun_prop⟩
  have lv : ((v.val : ℝ) : Circle) = 0 := (show _ = d.detector (point a) from
    v.property).trans (d.vertex_zero _)
  have h : ((↑) : ℝ → Circle) ∘ l = ((path e).map d.detector.continuous : I → Circle) := by
    funext t
    change ((v.val + (t : ℝ) * d.w a b : ℝ) : Circle) = d.detector (path e t)
    rw [AddCircle.coe_add,lv,zero_add,d.path_value]
  exact (cover.monodromy_eq_apply_one (γ := (path e).map d.detector.continuous)
    (e := v) (Γ := l) h (by simp [l])).trans (by simp [l])

end Cost

end IntegralPath

end
end WeakUnits.Geometry
