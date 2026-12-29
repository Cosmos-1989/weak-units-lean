module
public import Geometry.MathlibPrismMaps

@[expose] public section

/-! # Simplices of the strict fibre as genuine homotopies over a prescribed edge -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T U : J ⥤ PositiveDiagram W} {K L : SSet.{0}}
open SSet MonoidalCategory Joyal.Prism
variable {X Y : Pasting.Simp} {n : ℕ}

abbrev requested (g : K _⦋1⦌) (n : ℕ) : Δ[1] ⊗ Δ[n] ⟶ K :=
  CartesianMonoidalCategory.fst Δ[1] Δ[n] ≫ SSet.yonedaEquiv.symm g

def Prisms (p : K ⟶ L) (e : Fin 2 → K _⦋0⦌) (g : L _⦋1⦌) (n : ℕ) :=
  {u : Δ[1] ⊗ Δ[n] ⟶ K //
    (∀ j, endAt Δ[n] j ≫ u = SSet.const (e j)) ∧ u ≫ p = requested g n}

def decodePrism (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) (g : Y.obj 1) (n : ℕ) :
    (Theta.Indexed.Extensions p e g).obj n ≃ Prisms (arrow p) e g n := by
  refine Equiv.subtypeEquiv (prismMaps n X) ?_
  intro u
  refine (Theta.Indexed.Parameters.test (n := n) p e g u).trans ?_
  apply and_congr
  · apply forall_congr'
    intro i
    rw [← (diskMaps n X).injective.eq_iff,end_formula (n := n) (X := X) i u,
      frozen_formula (n := n) (X := X) (e i)]
    exact Iff.rfl
  rw [← (prismMaps n Y).injective.eq_iff,edge_formula (Y := Y) (n := n) g]
  exact Iff.rfl

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
