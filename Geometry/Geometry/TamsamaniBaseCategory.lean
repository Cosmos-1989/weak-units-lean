module
public import Geometry.NestedDiscreteness

@[expose] public section

/-! # Dimension zero is the category of sets with bijections -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer
variable {A B : Rows (n+1)}

abbrev pt : (Axis 0)ᵒᵖ := op (show Axis 0 from ())

theorem single (p : (Axis 0)ᵒᵖ) : p = pt := by
  apply unop_injective
  exact Subsingleton.elim (α := Unit) _ _

theorem every (A : Rows 0) : admissible 0 A :=
  by
    apply (tuples_iff (expand A)).mpr
    rw [T]
    intro p k l x s t
    rfl

def underlying : Models 0 ⥤ Type :=
  (admissible 0).ι ⋙ (evaluation _ _).obj pt

def discreteSets : Type ⥤ Models 0 :=
  (admissible 0).lift (Functor.const (Axis 0)ᵒᵖ) (fun _ => every _)

theorem discrete_underlying (A : Models 0) :
    discreteSets.obj (underlying.obj A) = A := by
  apply ObjectProperty.FullSubcategory.ext
  change (Functor.const (Axis 0)ᵒᵖ).obj (A.obj.obj pt) = A.obj
  refine CategoryTheory.Functor.ext (fun p => congrArg A.obj.obj (single p).symm) ?_
  intro p q f
  cases single p
  cases single q
  have e : f = 𝟙 pt := Quiver.Hom.unop_inj (Subsingleton.elim (α := Unit) _ _)
  subst f
  simp

instance : underlying.IsIso where
  bijective_obj := ⟨Function.LeftInverse.injective (f := underlying.obj) (g := discreteSets.obj)
    discrete_underlying,fun X => ⟨discreteSets.obj X,rfl⟩⟩
  faithful := by
    constructor
    intro A B f g h
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    rw [single p]
    exact h
  full := by
    constructor
    intro A B f
    have h (V W : Type) (u : V ⟶ W) :
        ∃ g : discreteSets.obj V ⟶ discreteSets.obj W, underlying.map g = u :=
      ⟨discreteSets.map u,rfl⟩
    revert f
    rw [← discrete_underlying A,← discrete_underlying B]
    exact h _ _

theorem bijections {V W : Models 0} (u : V ⟶ W) :
    maps 0 u.hom ↔ Function.Bijective (underlying.map u) := by
  constructor
  · intro m
    exact m () 0
  intro h p k
  obtain rfl : p = () := Subsingleton.elim (α := Unit) _ _
  exact h

end
end WeakUnits.Geometry.Multi.Iteration
