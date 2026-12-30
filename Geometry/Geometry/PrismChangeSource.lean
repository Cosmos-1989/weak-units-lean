module
public import Geometry.PullPrisms

@[expose] public section

/-! # Isomorphic domains give isomorphic solution spaces with the same prescribed track -/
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

theorem return_leg (i : v ≫ u.hom = w) : w ≫ u.inv = v := by
  rw [← i,Category.assoc,u.hom_inv_id,Category.comp_id]

theorem return_end (k : ∀ j, u.hom ≫ b j = e j) (j) : u.inv ≫ e j = b j := by
  rw [← k j,u.inv_hom_id_assoc]

def changeSolutions (i : v ≫ u.hom = w) (k : ∀ j, u.hom ≫ b j = e j)
    (g : tensorValue D Δ[1] ⟶ T) : solutions v e g ≅ solutions w b g where
  hom := pull u.inv (return_leg u i) (return_end u k)
  inv := pull u.hom i k
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (undo u.hom_inv_id p.val))
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (undo u.inv_hom_id p.val))

theorem transport_fills {X Y : SSet.{0}} (u : X ≅ Y) (t : Fills X) : Fills Y := by
  intro A B i m f
  obtain ⟨q,r⟩ := t i (f ≫ u.inv)
  exact ⟨q ≫ u.hom,by rw [← Category.assoc,r,Category.assoc,u.inv_hom_id,Category.comp_id]⟩

include i k in
theorem transport_joins (a : Joins v g (e 0) (e 1)) : Joins w g (b 0) (b 1) := by
  obtain ⟨p,l,r,m⟩ := a
  refine ⟨paramMap u.inv (𝟙 _) ≫ p,?_,?_,?_⟩
  · change u.inv ≫ time E 0 ≫ p = _
    rw [l,return_end u k]
  · change u.inv ≫ time E 1 ≫ p = _
    rw [r,return_end u k]
  have d : paramMap w (𝟙 Δ[1]) ≫ paramMap u.inv (𝟙 _) =
      paramMap (w ≫ u.inv) (𝟙 Δ[1]) := rfl
  rw [← Category.assoc,d,return_leg u i,m]

end
end WeakUnits.Geometry.Sites.Prescribed
