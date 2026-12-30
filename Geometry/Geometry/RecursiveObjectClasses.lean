module
public import Geometry.RecursiveOrdinaryCategory

@[expose] public section

/-! # The set of object classes and invariance under recursive equivalences -/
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
variable {X Y : Models (n+1)} (f : X ⟶ Y)

def classes (n : ℕ) : Models n ⥤ Type where
  obj A := Classes (expand A.obj)
  map f := ↾(clMap (expandMap f.hom))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep x
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep x
    rfl

theorem bijective {P Q : Space.{0} n} (u : Hom P Q)
    (a : T P) (b : T Q) (w : DK u) : Function.Bijective (clMap u) := by
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact cl_eq.mpr (reflected n (f := u) a b w _ _ (cl_eq.mp e))
  intro y
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  obtain ⟨x,e⟩ := hits w y
  exact ⟨cl P x,cl_eq.mpr e⟩

theorem inverts {P Q : Models n} (u : P ⟶ Q) (w : maps n u.hom) :
    IsIso ((classes n).map u) :=
  (isIso_iff_bijective _).mpr (bijective (expandMap u.hom)
    ((tuples_iff _).mp P.property) ((tuples_iff _).mp Q.property) w)

def recoverClasses (P : Space.{0} n) (a : T P) :
    Classes (expand (atZero P)) ≃ Classes P :=
  Equiv.ofBijective (clMap (includeZero P)) (bijective _ ((tuples_iff _).mp
    (admissible_zero ((tuples_iff _).mpr a))) a (of_iso (include_iso (isSet a))))

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
