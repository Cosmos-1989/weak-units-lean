module
public import Geometry.PrismChangeSource

@[expose] public section

/-! # Changing the domain while holding both endpoints and any parameter subfamily fixed -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue Fills)
open Diagrams.Families renaming tensorMap → paramMap
open Theta Theta.Site Theta.Positive
noncomputable section
variable {C : Theta.Cat} {W : Wide C}
    {D E B A T : PositiveDiagram W} {K L : SSet.{0}}
    {v : D ⟶ E} {w : D ⟶ B} {e : Fin 2 → (E ⟶ T)} {b : Fin 2 → (B ⟶ T)}
    {g : tensorValue D Δ[1] ⟶ T}
variable (u : E ≅ B) (i : v ≫ u.hom = w) (k : ∀ j, u.hom ≫ b j = e j)
include i k

theorem endpoint_change (j) : v ≫ e j = w ≫ b j := by
  rw [← k j,← Category.assoc,i]

theorem transport_varying (s : Varying v e) : Varying w b := by
  intro K L m l p q r
  let a := Paths.pull u.hom k p
  let d : Paths (fun j => v ≫ e j) L := ⟨q.val,fun j => by
    dsimp only
    rw [endpoint_change u i k j]
    exact q.property j⟩
  have t : paramMap v (𝟙 (Δ[1] ⊗ K)) ≫ a.val =
      paramMap (𝟙 D) (Δ[1] ◁ m) ≫ d.val := by
    have f : paramMap v (𝟙 (Δ[1] ⊗ K)) ≫ paramMap u.hom (𝟙 _) =
        paramMap (v ≫ u.hom) (𝟙 (Δ[1] ⊗ K)) := rfl
    change paramMap v (𝟙 _) ≫ paramMap u.hom (𝟙 _) ≫ p.val = _
    rw [← Category.assoc,f,i]
    exact r
  obtain ⟨z,z₀,z₁⟩ := s m a d t
  refine ⟨Paths.pull u.inv (return_end u k) z,?_,?_⟩
  · have h : paramMap (𝟙 B) (Δ[1] ◁ m) ≫ paramMap u.inv (𝟙 _) =
        paramMap u.inv (𝟙 (Δ[1] ⊗ K)) ≫ paramMap (𝟙 E) (Δ[1] ◁ m) := rfl
    change paramMap (𝟙 B) _ ≫ paramMap u.inv (𝟙 _) ≫ z.val = _
    rw [← Category.assoc,h,Category.assoc,z₀]
    exact undo u.inv_hom_id p.val
  have h : paramMap w (𝟙 (Δ[1] ⊗ L)) ≫ paramMap u.inv (𝟙 _) =
      paramMap (w ≫ u.inv) (𝟙 (Δ[1] ⊗ L)) := rfl
  change paramMap w (𝟙 _) ≫ paramMap u.inv (𝟙 _) ≫ z.val = _
  rw [← Category.assoc,h,return_leg u i]
  exact z₁

theorem transport (s : Comparison v e) : Comparison w b := by
  refine ⟨transport_varying u i k s.moving,?_⟩
  intro g d
  obtain ⟨a,l,h⟩ := s.fixed g (fun j => (endpoint_change u i k j).trans (d j))
  let t := changeSolutions u i k g
  exact ⟨transport_joins u i k a,transport_fills t l,
    (TopCat.homeoOfIso (toTop.mapIso t)).symm.contractibleSpace⟩

end
end WeakUnits.Geometry.Sites.Prescribed
