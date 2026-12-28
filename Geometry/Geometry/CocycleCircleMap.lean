module
public import Geometry.CocycleHeights

@[expose] public section

/-! # A circle-valued realization recovering the original edge cocycle exactly -/

namespace WeakUnits.Geometry.IntegralPath
open CategoryTheory Opposite Limits
open SSet Convexity
open scoped Simplicial BigOperators
open Pasting Pasting.Integral
noncomputable section
variable {X Y : Pasting.Simp} {m n : ℕ}

namespace Period
open Theta.Strings (endpoints triangle arrow_ext)
variable (w : Cocycle X)

def affine (s : X.obj n) : C(Point n,ℝ) :=
  ⟨fun p => ∑ j, p.weights j * (height w s j : ℝ),by fun_prop⟩

theorem affine_vertex (s : X.obj n) (j : Fin (n+1)) :
    affine w s (StdSimplex.single j) = (height w s j : ℝ) := by
  simp [affine,StdSimplex.single,Finsupp.single_apply]

theorem along (s : X.obj n) (f : Pasting.Arrow m n) (p : Point m) :
    affine w s (StdSimplex.map (simplexHom f) p) =
      (height w s (simplexHom f 0) : ℝ) + affine w (X.act f s) p := by
  let k : ℝ := height w s (simplexHom f 0)
  refine (integrate_map (simplexHom f) p (fun j => (height w s j : ℝ))).trans ?_
  calc
    _ = ∑ j, p.weights j * (k + (height w (X.act f s) j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [change_origin w s f j,Int.cast_add]
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
        StdSimplex.total_of_fintype,one_mul]
      rfl

def angle (s : X.obj n) : C(Point n,Circle) :=
  ⟨fun p => (affine w s p : Circle),(AddCircle.continuous_mk' _).comp (affine w s).continuous⟩

def simplicial : Pasting.Map X charts where
  app {n} s := (circle.toSSetObjEquiv (op ⦋n⦌)).symm (angle w s)
  natural {m n} f s := by
    apply (circle.toSSetObjEquiv _).injective
    ext p
    change (affine w (X.act f s) p : Circle) =
      (affine w s (StdSimplex.map (simplexHom f) p) : Circle)
    rw [along,AddCircle.coe_add,integer_zero,zero_add]

theorem recovers (s : X.obj 1) :
    winding.value ((simplicial w).app s) = w.value s := by
  have b (p : Point 1) : (affine w s p : Circle) = chart ((simplicial w).app s) p := rfl
  have e := weight_lift _ (affine w s) b
  refine e.trans ?_
  rw [integral_increment _ _ _ (affine_vertex w s 0) (affine_vertex w s 1),
    zero_height,edge_height,sub_zero]

end Period

end
end WeakUnits.Geometry.IntegralPath
