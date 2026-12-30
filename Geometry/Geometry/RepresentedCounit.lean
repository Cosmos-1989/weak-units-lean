module
public import Geometry.ReflectDirectedTriangles
public import Geometry.DirectedDerivedAdjunction

@[expose] public section

/-! # A counit prism with the first triangle fixed -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {F : X ⟶ Y} {G : Y ⟶ X} {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
/-- Realize the counit of the represented adjunction at the identity of the target. -/
theorem Adjoint.first [Y.Quasicategory] (h : Adjoint F G η) :
    ∃ ε : Δ[1] ⊗ Y ⟶ Y, endAt _ 0 ≫ ε = G ≫ F ∧ endAt _ 1 ≫ ε = 𝟙 _ ∧
      Triangle (η ≫ F) (Δ[1] ◁ F ≫ ε) (Inv.stay X ≫ F) := by
  obtain ⟨d,k⟩ := h.representable Y inferInstance
  obtain ⟨ε,p⟩ := directed_exists (d.counit.app (named (𝟙 Y)))
  have z : (pull F Y).obj (named (𝟙 Y)) = named F := by
    rw [pull_named,Category.comp_id]
  have s : endAt _ 0 ≫ ε = G ≫ F ∧ endAt _ 1 ≫ ε = 𝟙 _ := by
    generalize eq : d.counit.app (named (𝟙 Y)) = f at p
    clear eq
    revert f
    change ∀ f : (pull G Y).obj ((pull F Y).obj (named (𝟙 Y))) ⟶ named (𝟙 Y),
      Represents f (directed ε) → _
    rw [z,pull_named]
    exact fun _ t => endpoints t
  refine ⟨ε,s.1,s.2,?_⟩
  have i : Represents (d.unit.app ((pull F Y).obj (named (𝟙 Y)))) (directed (η ≫ F)) := by
    rw [z]
    exact k _
  have r : Represents (𝟙 ((pull F Y).obj (named (𝟙 Y)))) (directed (Inv.stay X ≫ F)) := by
    rw [z]
    exact stationary _
  exact triangle_of_comp i (p.pre F) r (d.right_triangle_components _)

end
end WeakUnits.Geometry.Joyal.Flow
