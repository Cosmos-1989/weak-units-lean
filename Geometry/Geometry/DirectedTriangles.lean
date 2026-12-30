module
public import Geometry.RepresentedTransformation

@[expose] public section

/-! # Two-simplices of natural transformations and identity edges -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
def Triangle (l r d : Δ[1] ⊗ X ⟶ Y) : Prop :=
  ∃ s : Δ[2] ⊗ X ⟶ Y, (stdSimplex.δ 2) ▷ X ≫ s = l ∧
    (stdSimplex.δ 0) ▷ X ≫ s = r ∧ (stdSimplex.δ 1) ▷ X ≫ s = d

theorem face (s : Δ[2] ⊗ X ⟶ Y) (i : Fin 3) :
    (diagrams X Y).δ i (SSet.yonedaEquiv (transpose s)) =
      directed (stdSimplex.δ i ▷ X ≫ s) := by
  rw [directed,transpose_pre,stdSimplex.yonedaEquiv_δ_comp]

variable {l r d : Δ[1] ⊗ X ⟶ Y}

theorem Triangle.post (p : Triangle l r d) (t : Y ⟶ T) :
    Triangle (l ≫ t) (r ≫ t) (d ≫ t) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := p
  exact ⟨s ≫ t,(Category.assoc ..).symm,(Category.assoc ..).symm,(Category.assoc ..).symm⟩

theorem Triangle.comp (p : Triangle l r d)
    {a b c : (diagrams X Y).HomotopyCategory} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (i : Represents f (directed l)) (j : Represents g (directed r))
    (k : Represents h (directed d)) : f ≫ g = h := by
  obtain ⟨s,rfl,rfl,rfl⟩ := p
  exact i.triangle j k _ (face s 2) (face s 0) (face s 1)

theorem stationary (f : X ⟶ Y) :
    Represents (𝟙 (named f)) (directed (Inv.stay X ≫ f)) := by
  have e : Inv.stay X ≫ f = Δ[1] ◁ f ≫ Inv.stay Y := rfl
  rw [e,directed,transpose_stay]
  have a := SSet.σ_naturality_apply (n := 0) (curry' f) 0 PUnit.unit
  have b : SSet.yonedaEquiv (sole Δ[1] ≫ curry' f) =
      (diagrams X Y).σ 0 (objEquiv (named f)) := a
  rw [b]
  exact Represents.id _

end
end WeakUnits.Geometry.Joyal.Flow
