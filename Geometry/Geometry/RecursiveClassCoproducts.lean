module
public import Geometry.RecursiveCoproducts

@[expose] public section

/-! # Object equivalence never joins two different summands -/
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

def combine : (Σ i, (classes n).obj (X i)) → (classes n).obj (disjoint X) :=
  fun a => (classes n).map (inject X a.1) a.2

theorem sum_bijective : Function.Bijective (combine X) := by
  let S := sumSplit (fun i => expand (X i).obj)
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    obtain ⟨b,rfl⟩ := Quotient.exists_rep y
    have u : cl _ ((S.inj i).app a) = cl _ ((S.inj j).app b) := h
    obtain rfl := separated S a b (cl_eq.mp u)
    exact congrArg (Sigma.mk i) (cl_eq.mpr (Essential.reflect S a b (cl_eq.mp u)))
  intro y
  obtain ⟨z,rfl⟩ := Quotient.exists_rep y
  exact ⟨⟨z.1,cl _ z.2⟩,rfl⟩

def sumIso : (Σ i, (classes n).obj (X i)) ≃ (classes n).obj (disjoint X) :=
  Equiv.ofBijective (combine X) (sum_bijective X)

def classCofan : Cofan (fun i => (classes n).obj (X i)) :=
  Cofan.mk ((classes n).obj (disjoint X)) (fun i => (classes n).map (inject X i))

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
