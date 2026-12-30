module
public import Geometry.UniversalMappingMate

@[expose] public section

/-! # An actual mapping-space equivalence classified by the adjunction on all diagrams -/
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
open Bisimplicial.SegalFibre (Detected of_homotopy)

/-- The comparison is induced by a triangle with prescribed unit and
universal edge. Every such choice gives the same homotopy class. -/
structure MappingAdjunction (F : X ⟶ Y) (G : Y ⟶ X) (η : Δ[1] ⊗ X ⟶ X)
    (a : X _⦋0⦌) (b : Y _⦋0⦌) : Prop where
  exists_map : ∃ p, Mates F G η a b (𝟙 _) p
  equivalence : ∀ p, Mates F G η a b (𝟙 _) p → Detected p
  unique : ∀ p q, Mates F G η a b (𝟙 _) p → Mates F G η a b (𝟙 _) q → Large.Path p q
  families : ∀ p, Mates F G η a b (𝟙 _) p → ∀ {K : SSet.{1}} u v,
    Mates F G η a b (K := K) u v ↔ component (u ≫ p) = component v

theorem mapping_adjunction [X.Quasicategory] [Y.Quasicategory] (t : Triangles F G η ε)
    (a : X _⦋0⦌) (b : Y _⦋0⦌) : MappingAdjunction F G η a b := by
  refine ⟨universal_mate t a b,?_,?_,?_⟩
  · intro p h
    exact of_homotopy (homotopy_equivalence _ (mate_bijective t h _).1 (mate_bijective t h _).2)
  · intro p q u v
    obtain ⟨e,r⟩ := family_mates t (MappingSpace Y (F.app _ a) b) a b
    exact component_path (((r _ _).mp u).symm.trans ((r _ _).mp v))
  · intro p h K u v
    obtain ⟨e,r⟩ := family_mates t K a b
    have m := h.pre u
    rw [Category.comp_id] at m
    rw [r,(r _ _).mp m]

end
end WeakUnits.Geometry.Rectangular.Parameters
