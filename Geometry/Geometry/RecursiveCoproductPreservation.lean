module
public import Geometry.RecursiveClassCoproducts

@[expose] public section

/-! # Taking object classes preserves arbitrary small coproducts -/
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

def merge (s : Cofan (fun i => (classes n).obj (X i))) :
    (Σ i, (classes n).obj (X i)) → s.pt := fun a => s.inj a.1 a.2

def classCofanColimit : IsColimit (classCofan X) := by
  refine Cofan.IsColimit.mk _ (fun s => ↾fun y => merge X s ((sumIso X).symm y)) ?_ ?_
  · intro s i
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (merge X s) ((sumIso X).symm_apply_apply ⟨i,x⟩)
  intro s f h
  apply ConcreteCategory.hom_ext
  intro y
  obtain ⟨⟨i,x⟩,rfl⟩ := (sumIso X).surjective y
  exact (ConcreteCategory.congr_hom (h i) x).trans
    (congrArg (merge X s) ((sumIso X).symm_apply_apply ⟨i,x⟩)).symm

theorem preserves_coproduct : PreservesColimit (CategoryTheory.Discrete.functor X) (classes n) :=
  preservesColimit_of_preserves_colimit_cocone (cofanColimit X)
    ((Cofan.isColimitMapCoconeEquiv (classes n) X _).symm (classCofanColimit X))

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
