module
public import Geometry.UniversalCounit

@[expose] public section

/-! # Representable adjunctions have a common counit and two actual triangle simplices -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {F : X ⟶ Y} {G : Y ⟶ X} {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
theorem Adjoint.triangles [X.Quasicategory] [Y.Quasicategory] (h : Adjoint F G η) :
    ∃ ε, Triangles F G η ε := by
  obtain ⟨ε,l,r,u⟩ := h.first
  refine ⟨ε,h.start,h.finish,l,r,u,?_⟩
  obtain ⟨d,k⟩ := h.representable X inferInstance
  have m := counit_acts k l r u
  have e : (pull G X).obj (named (𝟙 X)) = named G := by
    rw [pull_named,Category.comp_id]
  have a : Represents ((pull G X).map (d.unit.app (named (𝟙 X))))
      (directed (Δ[1] ◁ G ≫ η)) := by
    have b := k.before G (𝟙 X)
    rw [Category.comp_id] at b
    exact b
  have b : Represents (d.counit.app ((pull G X).obj (named (𝟙 X)))) (directed (ε ≫ G)) := by
    rw [e]
    exact m _
  have c : Represents (𝟙 ((pull G X).obj (named (𝟙 X)))) (directed (Inv.stay Y ≫ G)) := by
    rw [e]
    exact stationary _
  exact triangle_of_comp a b c (d.left_triangle_components _)

theorem adjoint_iff [X.Quasicategory] [Y.Quasicategory] :
    Adjoint F G η ↔ ∃ ε, Triangles F G η ε := by
  refine ⟨Adjoint.triangles,?_⟩
  rintro ⟨ε,a⟩
  refine ⟨a.start,a.finish,?_⟩
  intro T _
  obtain ⟨d,u,_⟩ := a.adjunction T
  exact ⟨d,u⟩

end
end WeakUnits.Geometry.Joyal.Flow
