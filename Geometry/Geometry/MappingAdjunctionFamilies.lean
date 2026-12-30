module
public import Geometry.MappingAdjunction
public import Geometry.ActionOnTriangles

@[expose] public section

/-! # Mapping adjunctions simultaneously on all diagram shapes -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named)
open Joyal (vertices directed)
open Joyal.Flow (Represents push push_named Triangles Triangle Moves)
variable {X Y K P : SSet.{1}} {F : X ⟶ Y} {G : Y ⟶ X}
    {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
    {a : X _⦋0⦌} {b : Y _⦋0⦌}
open Bisimplicial.SegalFibre (Detected)
open Joyal.Flow (varyTarget)

structure OnAllDiagrams (F : X ⟶ Y) (G : Y ⟶ X) (η : Δ[1] ⊗ X ⟶ X) : Prop where
  point : ∀ a b, MappingAdjunction F G η a b
  diagram : ∀ (K : SSet.{1}) a b,
    MappingAdjunction ((ihom K).map F) ((ihom K).map G) (varyTarget η K) a b

theorem on_all [X.Quasicategory] [Y.Quasicategory] (t : Triangles F G η ε) :
    OnAllDiagrams F G η := by
  refine ⟨mapping_adjunction t,?_⟩
  intro K
  have := SimplicialHo.diagrams_quasi K X
  have := SimplicialHo.diagrams_quasi K Y
  exact mapping_adjunction (t.family K)

theorem MappingAdjunction.realized (h : MappingAdjunction F G η a b) :
    ∃ p : MappingSpace Y (F.app _ a) b ⟶ MappingSpace X a (G.app _ b),
      Detected p ∧ ∀ {K : SSet.{1}} u v,
        Mates F G η a b (K := K) u v ↔ component (u ≫ p) = component v := by
  obtain ⟨p,e⟩ := h.exists_map
  exact ⟨p,h.equivalence p e,h.families p e⟩

end
end WeakUnits.Geometry.Rectangular.Parameters
