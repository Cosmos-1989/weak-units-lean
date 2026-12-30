module
public import Geometry.ActionOnTriangles
public import Geometry.MappingSpaceParameterTest
public import Geometry.LocalizedDensity
public import Geometry.IsomorphicParameters

@[expose] public section

/-! # An invertible unit controls all mapping spaces into the target -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {F : X ⟶ Y} {G : Y ⟶ X} {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
open Rectangular (onPair)
open Bisimplicial.SegalFibre (Detected)

/-- A single invertible unit component makes the left adjoint fully
faithful on all arrows into that object, including their higher homotopies. -/
theorem Triangles.mapping [X.Quasicategory] [Y.Quasicategory]
    (h : Triangles F G η ε) (a b : X _⦋0⦌) (e : IsoEdge (X := X) (atPoint η b)) :
    Detected (onPair F a b) := by
  refine Rectangular.Parameters.detected F a b ?_
  intro K
  obtain ⟨d,m,_⟩ := h.on_diagrams K
  let t := SSet.const (X := K) (Y := X) b
  have g : Good (Δ[1] ◁ t ≫ η) := by
    intro k
    have f : t.app (op ⦋0⦌) k = b := (SSet.unitHomEquiv X).apply_symm_apply b
    rw [Image.at_pre,f]
    exact e
  exact Sites.SiteKan.bijective_of_unit d _ _ ((m.iso t).mpr g)

theorem Triangles.mapping_family [X.Quasicategory] [Y.Quasicategory]
    (h : Triangles F G η ε) {K : SSet.{1}}
    (a : (diagrams K X) _⦋0⦌) (b : K ⟶ X) (e : Good (Δ[1] ◁ b ≫ η)) :
    Detected (onPair ((ihom K).map F) a (vertices K X b)) := by
  have := diagrams_quasi K X
  have := diagrams_quasi K Y
  apply (h.family K).mapping
  rw [target_at]
  exact (good_iff _).mp e

end
end WeakUnits.Geometry.Joyal.Flow
