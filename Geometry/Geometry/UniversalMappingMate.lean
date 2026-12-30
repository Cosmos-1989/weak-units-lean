module
public import Geometry.MappingMateCondition

@[expose] public section

/-! # The mate of the universal arrow family controls every simplicial parameter -/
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
theorem component_surjective (K X : SSet.{1}) :
    Function.Surjective (component (K := K) (X := X)) := by
  intro c
  obtain ⟨v,rfl⟩ := π₀.mk_surjective c
  obtain ⟨t,rfl⟩ := (vertices K X).surjective v
  exact ⟨t,rfl⟩

variable [X.Quasicategory] [Y.Quasicategory]

theorem family_mates (t : Triangles F G η ε) (K : SSet.{1}) (a : X _⦋0⦌) (b : Y _⦋0⦌) :
    ∃ e : families (X := Y) K (F.app _ a) b ≃ families (X := X) K a (G.app _ b),
      ∀ u v, Mates F G η a b (K := K) u v ↔ e (component u) = component v := by
  obtain ⟨d,w,_⟩ := t.on_diagrams K
  refine ⟨((fromLeft K F a b).trans (d.homEquiv _ _)).trans (intoRight K G a b).symm,?_⟩
  intro u v
  rw [mate_condition w,Equiv.trans_apply,Equiv.symm_apply_eq]
  rfl

theorem universal_mate (t : Triangles F G η ε) (a : X _⦋0⦌) (b : Y _⦋0⦌) :
    ∃ p : MappingSpace Y (F.app _ a) b ⟶ MappingSpace X a (G.app _ b),
      Mates F G η a b (𝟙 _) p := by
  obtain ⟨e,h⟩ := family_mates t (MappingSpace Y (F.app _ a) b) a b
  obtain ⟨p,k⟩ := component_surjective _ _ (e (component (𝟙 _)))
  exact ⟨p,(h _ _).mpr k.symm⟩

theorem mate_bijective (t : Triangles F G η ε)
    {p : MappingSpace Y (F.app _ a) b ⟶ MappingSpace X a (G.app _ b)}
    (h : Mates F G η a b (𝟙 _) p) (K : SSet.{1}) :
    Function.Bijective (SSet.mapπ₀ ((ihom K).map p)) := by
  obtain ⟨e,k⟩ := family_mates t K a b
  have eq : SSet.mapπ₀ ((ihom K).map p) = e := by
    funext c
    obtain ⟨u,rfl⟩ := component_surjective _ _ c
    have m := h.pre u
    rw [Category.comp_id] at m
    rw [component_post]
    exact ((k _ _).mp m).symm
  rw [eq]
  exact e.bijective

end
end WeakUnits.Geometry.Rectangular.Parameters
