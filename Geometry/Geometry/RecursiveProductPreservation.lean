module
public import Geometry.RecursiveClassProducts

@[expose] public section

/-! # The object-class functor preserves small product cones -/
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

def classFan : Fan (fun i => (classes n).obj (X i)) :=
  Fan.mk ((classes n).obj (family X)) (fun i => (classes n).map (Ends.evaluation X i))

def classFanLimit : IsLimit (classFan X) := by
  refine Fan.IsLimit.mk _ (fun s => ↾fun x => (productIso X).symm (fun i => s.proj i x)) ?_ ?_
  · intro s j
    apply ConcreteCategory.hom_ext
    intro x
    exact congrFun ((productIso X).apply_symm_apply (fun i => s.proj i x)) j
  intro s f h
  apply ConcreteCategory.hom_ext
  intro x
  apply (productIso X).injective
  refine Eq.trans ?_ ((productIso X).apply_symm_apply (fun i => s.proj i x)).symm
  exact funext fun i => ConcreteCategory.congr_hom (h i) x

theorem preserves_product : PreservesLimit (CategoryTheory.Discrete.functor X) (classes n) :=
  preservesLimit_of_preserves_limit_cone (fanLimit X)
    ((Fan.isLimitMapConeEquiv (classes n) X _).symm (classFanLimit X))

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
