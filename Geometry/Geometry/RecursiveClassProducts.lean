module
public import Geometry.RecursiveOrdinaryMaps
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

/-! # Small products of classes of objects -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace OrdinaryShadow
open Spine Ends
variable {I : Type}

variable (X : I → Models n)

def projectClasses (a : (classes n).obj (family X)) : ∀ i, (classes n).obj (X i) :=
  fun i => (classes n).map (Ends.evaluation X i) a

theorem product_bijective : Function.Bijective (projectClasses X) := by
  constructor
  · intro x y e
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    obtain ⟨v,rfl⟩ := Quotient.exists_rep y
    have p := (SmallProducts.coordinatewise (A := fun i => expand (X i).obj)
      (fun i => (tuples_iff _).mp (X i).property) u v).mpr
        (fun i => cl_eq.mp (congrFun e i))
    exact cl_eq.mpr p
  intro y
  have r (i : I) : ∃ v : Obj (expand (X i).obj), cl _ v = y i :=
    Quotient.exists_rep _
  choose v e using r
  exact ⟨cl _ v,funext e⟩

def productIso : (classes n).obj (family X) ≃ (∀ i, (classes n).obj (X i)) :=
  Equiv.ofBijective (projectClasses X) (product_bijective X)

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
