module
public import Geometry.ActionOnPrisms

@[expose] public section

/-! # Preservation of the two adjunction triangles on functor quasicategories -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {F : X ⟶ Y} {G : Y ⟶ X} {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
theorem Triangle.act {l r d : Δ[1] ⊗ X ⟶ Y} (t : Triangle l r d) (K : SSet.{1}) :
    Triangle (Flow.act K l) (Flow.act K r) (Flow.act K d) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := t
  exact ⟨Flow.act K s,act_change _ _ _,act_change _ _ _,act_change _ _ _⟩

theorem Triangles.family (h : Triangles F G η ε) (K : SSet.{1}) :
    Triangles ((ihom K).map F) ((ihom K).map G) (varyTarget η K) (varyTarget ε K) where
  start := by rw [target_end,h.start,(ihom K).map_id]
  finish := by rw [target_end,h.finish,(ihom K).map_comp]
  source := by rw [target_end,h.source,(ihom K).map_comp]
  target := by rw [target_end,h.target,(ihom K).map_id]
  forward := by
    have t := h.forward.act K
    rw [act_post,act_pre,act_post] at t
    change Triangle _ _ (act K (Inv.stay X) ≫ (ihom K).map F) at t
    rw [act_id] at t
    exact t
  backward := by
    have t := h.backward.act K
    rw [act_pre,act_post,act_post] at t
    change Triangle _ _ (act K (Inv.stay Y) ≫ (ihom K).map G) at t
    rw [act_id] at t
    exact t

end
end WeakUnits.Geometry.Joyal.Flow
