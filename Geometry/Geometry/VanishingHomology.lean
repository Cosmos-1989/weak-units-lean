module
public import Geometry.Cylinders
public import Geometry.SquareHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

@[expose] public section

/-! # Constant maps and the annihilation of positive simplicial homology -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

variable [CategoryWithHomology C]
open HomologicalComplex

open SSet

theorem constant_map {K L : SSet.{0}} (y : L _⦋0⦌) (n : ℕ) (h : 0 < n) :
    SSet.homologyMap (SSet.const (X := K) y) R n = 0 := by
  let p : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
  have z := (Δ[0] : SSet.{0}).isZero_homology_of_hasDimensionLT R n 1 h
  rw [← SSet.comp_const p y,SSet.homologyMap_comp,
    z.eq_of_src (SSet.homologyMap (SSet.const (X := Δ[0]) y) R n) 0,comp_zero]

theorem invariant {f g : Pasting.Map X Y} (h : Pasting.Homotopic f g) (n : ℕ) :
    SSet.homologyMap (arrow f) R n = SSet.homologyMap (arrow g) R n := by
  induction h with
  | step h => exact (homotopy h).congr_homologyMap _ _
  | symm _ v => exact v.symm
  | trans _ _ v w => exact v.trans w

theorem constant_bar {J K : Ordinary.Category.{0,0}} (v : K.Obj) :
    arrow (Bar.induced (Bar.fix J v)) =
      SSet.const (Y := diagram (Bar.nerve K)) (Bar.String.const v 0) := by
  exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem contracted {J K : Ordinary.Category.{0,0}} {f : Ordinary.Fun J K}
    {v : K.Obj} (a : Pasting.Homotopic (Bar.induced f) (Bar.induced (Bar.fix J v)))
    (n : ℕ) (h : 0 < n) : SSet.homologyMap (arrow (Bar.induced f)) R n = 0 := by
  rw [invariant R a,constant_bar]
  exact constant_map R _ n h

end
end WeakUnits.Geometry.IntegralChains
