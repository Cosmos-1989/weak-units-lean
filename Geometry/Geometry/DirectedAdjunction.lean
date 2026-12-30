module
public import Geometry.WhiskeredAction
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section

/-! # Diagram adjunctions from directed triangle identities -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
/-- Directed unit and counit with simplicial witnesses for both triangles. -/
structure Triangles (f : X ⟶ Y) (g : Y ⟶ X) (η : Δ[1] ⊗ X ⟶ X)
    (ε : Δ[1] ⊗ Y ⟶ Y) : Prop where
  start : endAt _ 0 ≫ η = 𝟙 _
  finish : endAt _ 1 ≫ η = f ≫ g
  source : endAt _ 0 ≫ ε = g ≫ f
  target : endAt _ 1 ≫ ε = 𝟙 _
  forward : Triangle (η ≫ f) (Δ[1] ◁ f ≫ ε) (Inv.stay X ≫ f)
  backward : Triangle (Δ[1] ◁ g ≫ η) (ε ≫ g) (Inv.stay Y ≫ g)

variable {f : X ⟶ Y} {g : Y ⟶ X}
    {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}

/-- An adjunction on the entire categories of coherent diagrams, with
the induced unit and counit calculated as directed simplices. -/
theorem Triangles.adjunction (h : Triangles f g η ε) (T : SSet.{1}) :
    ∃ a : pull g T ⊣ pull f T, Acts η a.unit ∧ Acts ε a.counit := by
  obtain ⟨u,k⟩ := action_exists (p := η) (F := 𝟭 _) (G := pull g T ⋙ pull f T)
    (by rw [h.start,pull_id]) (by rw [h.finish,pull_comp])
  obtain ⟨v,m⟩ := action_exists (p := ε) (F := pull f T ⋙ pull g T) (G := 𝟭 _)
    (by rw [h.source,pull_comp]) (by rw [h.target,pull_id])
  refine ⟨⟨u,v,?_,?_⟩,k,m⟩
  · intro x
    obtain ⟨b,rfl⟩ := (objectOfMap X T).surjective x
    apply (h.backward.post b).comp (k.before g b) (m.after g b)
    change Represents (𝟙 ((pull g T).obj (named b))) (directed ((Inv.stay Y ≫ g) ≫ b))
    rw [pull_named,Category.assoc]
    exact stationary _
  · intro y
    obtain ⟨b,rfl⟩ := (objectOfMap Y T).surjective y
    apply (h.forward.post b).comp (k.after f b) (m.before f b)
    change Represents (𝟙 ((pull f T).obj (named b))) (directed ((Inv.stay X ≫ f) ≫ b))
    rw [pull_named,Category.assoc]
    exact stationary _

end
end WeakUnits.Geometry.Joyal.Flow
