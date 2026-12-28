module
public import Geometry.PaddingHomology
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

/-! # Example 10.2 in the standard integral simplicial chain complex -/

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

namespace Example
open Cells.Plane Cells.Plane.SquareExample

abbrev integers := AddCommGrpCat.of ℤ

abbrev included : ℤ →+ ↥(hom (C := AddCommGrpCat.{0}) integers actual) := (original integers).i.hom
abbrev retract : ↥(hom (C := AddCommGrpCat.{0}) integers actual) →+ ℤ := (original integers).r.hom

theorem split (m : ℤ) : retract (included m) = m :=
  ConcreteCategory.congr_hom (original integers).retract m

theorem injective : Function.Injective included :=
  Function.LeftInverse.injective split

theorem primitive : included 1 ≠ 0 := by
  intro h
  have k := split 1
  rw [h,map_zero] at k
  exact zero_ne_one k

theorem integral_example :
    Function.Injective included ∧ (∀ m, retract (included m) = m) ∧ included 1 ≠ 0 ∧
    ∃ s : endsOf, ∀ n, 0 < n →
      SSet.homologyMap (arrow (splitting.to.thenMap (enlarge s))) integers n = 0 ∧
      (singular integers n).map (realize (splitting.to.thenMap (enlarge s))) = 0 := by
  obtain ⟨s⟩ := Ribbon.Construction.choose p seamless (Nat.le_of_eq two_branches.symm)
  exact ⟨injective,split,primitive,s,fun n h =>
    ⟨padded_original integers s n h,padded_singular integers s n h⟩⟩

end Example

end
end WeakUnits.Geometry.IntegralChains
