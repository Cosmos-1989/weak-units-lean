module
public import Geometry.BothDirectedTriangles
public import Geometry.DirectedObjectLaws

@[expose] public section

/-! # Whiskering gives adjunctions on homotopy categories of diagrams of any shape -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {F : X ⟶ Y} {G : Y ⟶ X} {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
/-- The directed adjunction acts on diagrams of arbitrary shape. -/
theorem Triangles.on_diagrams (h : Triangles F G η ε) (K : SSet.{1}) :
    ∃ a : push K F ⊣ push K G, Moves η a.unit ∧ Moves ε a.counit := by
  obtain ⟨u,k⟩ := moves_exists (p := η) (F := 𝟭 _) (G := push K F ⋙ push K G)
    (by rw [h.start,push_id]) (by rw [h.finish,push_comp])
  obtain ⟨v,m⟩ := moves_exists (p := ε) (F := push K G ⋙ push K F) (G := 𝟭 _)
    (by rw [h.source,push_comp]) (by rw [h.target,push_id])
  refine ⟨⟨u,v,?_,?_⟩,k,m⟩
  · intro x
    obtain ⟨b,rfl⟩ := (objectOfMap K X).surjective x
    exact (h.forward.pre b).comp (k.after F b) (m.before F b) (stationary_pre F b)
  · intro y
    obtain ⟨b,rfl⟩ := (objectOfMap K Y).surjective y
    exact (h.backward.pre b).comp (k.before G b) (m.after G b) (stationary_pre G b)

theorem Adjoint.on_diagrams [X.Quasicategory] [Y.Quasicategory]
    (h : Adjoint F G η) (K : SSet.{1}) :
    ∃ a : push K F ⊣ push K G, Moves η a.unit := by
  obtain ⟨_,u⟩ := h.triangles
  obtain ⟨a,k,_⟩ := u.on_diagrams K
  exact ⟨a,k⟩

end
end WeakUnits.Geometry.Joyal.Flow
