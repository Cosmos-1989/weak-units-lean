module
public import Geometry.AdjunctionOnAllDiagrams

@[expose] public section

/-! # Preservation of both sides of a directed prism by the internal diagram object -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
def act (K : SSet.{1}) {n : ℕ} (p : Δ[n] ⊗ X ⟶ Y) :
    Δ[n] ⊗ diagrams K X ⟶ diagrams K Y :=
  curry ((α_ K Δ[n] _).inv ≫ (β_ K Δ[n]).hom ▷ _ ≫ (α_ Δ[n] K _).hom ≫
    Δ[n] ◁ (ihom.ev K).app X ≫ p)

theorem act_change (K : SSet.{1}) {n m : ℕ} (p : Δ[n] ⊗ X ⟶ Y) (i : Δ[m] ⟶ Δ[n]) :
    i ▷ diagrams K X ≫ act K p = act K (i ▷ X ≫ p) := by
  apply uncurry_injective
  rw [act,act,uncurry_natural_left,uncurry_curry,uncurry_curry]
  rfl

theorem act_post (K : SSet.{1}) (p : Δ[1] ⊗ X ⟶ Y) (f : Y ⟶ Z) :
    act K (p ≫ f) = varyTarget p K ≫ (ihom K).map f := by
  apply uncurry_injective
  rw [act,varyTarget,uncurry_natural_right,uncurry_curry,uncurry_curry]
  rfl

theorem act_pre (K : SSet.{1}) (p : Δ[1] ⊗ X ⟶ Y) (f : T ⟶ X) :
    act K (Δ[1] ◁ f ≫ p) = Δ[1] ◁ (ihom K).map f ≫ varyTarget p K := by
  apply uncurry_injective
  rw [act,varyTarget,uncurry_natural_left,uncurry_curry,uncurry_curry]
  have e : (ihom.ev K).app T ≫ f = K ◁ (ihom K).map f ≫ (ihom.ev K).app X :=
    ((ihom.ev K).naturality f).symm
  rw [← Category.assoc (Δ[1] ◁ (ihom.ev K).app T),← MonoidalCategory.whiskerLeft_comp,e]
  rfl

theorem act_id (K X : SSet.{1}) : act K (Inv.stay X) = Inv.stay (diagrams K X) := by
  apply uncurry_injective
  rw [act,uncurry_curry,uncurry_eq]
  rfl

end
end WeakUnits.Geometry.Joyal.Flow
