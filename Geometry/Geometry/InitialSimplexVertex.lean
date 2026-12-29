module
public import Geometry.KanRightProper
public import WeakUnits.SimplexComponents

@[expose] public section

/-! # The initial vertex of any standard simplex is a weak equivalence -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForInitialSimplexVertex : ModelCategory SSet.{0} := model
namespace Fibres
variable {A B C D E F X Y : SSet.{0}} {n m : ℕ}

open Tamsamani (Delta)
open SSet MonoidalCategory

def first (n : ℕ) : (Δ[0] : SSet.{0}) ⟶ Δ[n] :=
  stdSimplex.map (Large.simplex (Delta.point 0))

def drop (n : ℕ) : (Δ[n] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.map (Large.simplex (Delta.drop n))

theorem left (n : ℕ) : first n ≫ drop n = 𝟙 _ := by
  unfold first drop
  rw [← stdSimplex.map_comp]
  exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => stdSimplex.map f)
    (Subsingleton.elim _ (𝟙 _))).trans (stdSimplex.map_id _)

def collapse (n : ℕ) : (Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[n] where
  app _ := ↾fun x => stdSimplex.objEquiv.symm (Large.simplex
    (Rezk.Kan.Simplex.fold (Large.delta (stdSimplex.objEquiv x.2))
      (Large.delta (stdSimplex.objEquiv x.1))))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

def contract (n : ℕ) : SSet.Homotopy (drop n ≫ first n) (𝟙 Δ[n]) := by
  refine ⟨collapse n,rfl,?_,?_⟩
  · apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact stdSimplex.objEquiv.injective (Large.simplex_delta (stdSimplex.objEquiv x))
  ext _ x
  exact False.elim x.1.property

theorem weak_first (n : ℕ) : WeakEquivalence (first n) := by
  rw [weak,Small.weak_iff]
  apply Pasting.KanTest.of_equiv
  apply Small.equivalence.mp
  exact ⟨drop n,by rw [left]; exact .refl _,.symm _ _ (.rel _ _ ⟨contract n⟩)⟩

end Fibres
end
end WeakUnits.Geometry.KanQuillen
