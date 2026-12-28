module
public import Geometry.VanishingHomology
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

/-! # Nullhomotopic maps kill positive singular homology -/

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

open AlgebraicTopology

abbrev singular (n : ℕ) : TopCat.{0} ⥤ C := (singularHomologyFunctor C n).obj R

theorem singular_zero {U V : TopCat.{0}} {f : U ⟶ V}
    (w : f.hom.Nullhomotopic) (n : ℕ) (h : 0 < n) :
    (singular R n).map f = 0 := by
  obtain ⟨y,⟨H⟩⟩ := w
  let P := TopCat.of Unit
  let p : U ⟶ P := TopCat.ofHom (ContinuousMap.const U ())
  let q : P ⟶ V := TopCat.ofHom (ContinuousMap.const P y)
  have t : TopCat.Homotopy f (p ≫ q) := H
  have z : IsZero ((singular R n).obj P) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R P (Nat.ne_of_gt h)
  have k : (singular R n).map f = (singular R n).map (p ≫ q) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor t R n
  rw [k, (singular R n).map_comp, z.eq_of_src ((singular R n).map q) 0,comp_zero]

namespace Example
open Cells.Plane Cells.Plane.SquareExample

theorem padded_simplicial (s : endsOf) (n : ℕ) (h : 0 < n) :
    SSet.homologyMap (arrow (enlarge s)) R n = 0 := by
  obtain ⟨_,e⟩ := Ribbon.Construction.contracts p s seamless (Nat.le_of_eq two_branches.symm)
  exact contracted R e n h

theorem padded_original (s : endsOf) (n : ℕ) (h : 0 < n) :
    SSet.homologyMap (arrow (splitting.to.thenMap (enlarge s))) R n = 0 := by
  rw [arrow_comp,SSet.homologyMap_comp,padded_simplicial R s n h,comp_zero]

theorem padded_singular (s : endsOf) (n : ℕ) (h : 0 < n) :
    (singular R n).map (realize (splitting.to.thenMap (enlarge s))) = 0 :=
  singular_zero R (SquareLoop.padded s) n h

end Example

end
end WeakUnits.Geometry.IntegralChains
