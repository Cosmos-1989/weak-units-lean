module
public import Geometry.NaturalParameterProduct
public import Geometry.StandardSphere
public import Geometry.PrismBoundary

@[expose] public section

/-! # The endpoint and restriction equations on the Mathlib prism -/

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

def prismIso (n : ℕ) : Δ[1] ⊗ Δ[n] ≅ diagram (Theta.Indexed.Parameters.prism n) :=
  Small.disk 1 ⊗ᵢ Small.disk n

def prismMaps (n : ℕ) (X : Pasting.Simp) :
    Pasting.Map (Theta.Indexed.Parameters.prism n) X ≃ (Δ[1] ⊗ Δ[n] ⟶ diagram X) :=
  (homEquiv _ _).trans (Iso.homCongr (prismIso n).symm (Iso.refl _))

def diskMaps (n : ℕ) (X : Pasting.Simp) :
    Pasting.Map (Pasting.simplex n) X ≃ (Δ[n] ⟶ diagram X) :=
  (homEquiv _ _).trans (Iso.homCongr (Small.disk n).symm (Iso.refl _))

theorem end_formula (j : Fin 2) (u : Pasting.Map (Theta.Indexed.Parameters.prism n) X) :
    diskMaps n X ((endFace j n).thenMap u) = endAt Δ[n] j ≫ prismMaps n X u := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

theorem frozen_formula (x : X.obj 0) :
    diskMaps n X (frozen x n) = SSet.const (Y := diagram X) x := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

theorem edge_formula (g : Y.obj 1) :
    prismMaps n Y (alongEdge g n) = CartesianMonoidalCategory.fst Δ[1] Δ[n] ≫
      SSet.yonedaEquiv.symm (show (diagram Y) _⦋1⦌ from g) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
