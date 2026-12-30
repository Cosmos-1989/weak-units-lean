module
public import Geometry.RepresentedCounit

@[expose] public section

/-! # The same counit acts at all represented targets -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {F : X ⟶ Y} {G : Y ⟶ X} {η : Δ[1] ⊗ X ⟶ X} {ε : Δ[1] ⊗ Y ⟶ Y}
/-- The first triangle identifies the same counit simultaneously at all
functors out of the target. -/
theorem counit_acts {d : pull G T ⊣ pull F T} (k : Acts η d.unit)
    (l : endAt _ 0 ≫ ε = G ≫ F) (r : endAt _ 1 ≫ ε = 𝟙 _)
    (u : Triangle (η ≫ F) (Δ[1] ◁ F ≫ ε) (Inv.stay X ≫ F)) :
    Acts ε d.counit := by
  intro t
  have a : ∃ b : (pull G T).obj ((pull F T).obj (named t)) ⟶ named t,
      Represents b (directed (ε ≫ t)) := by
    rw [pull_named,pull_named]
    exact represents_of_ends (by rw [← Category.assoc,l,Category.assoc])
      (by rw [← Category.assoc,r,Category.id_comp])
  obtain ⟨b,p⟩ := a
  have e : b = d.counit.app (named t) := by
    apply (d.homEquiv _ _).injective
    change d.unit.app _ ≫ (pull F T).map b =
      d.unit.app _ ≫ (pull F T).map (d.counit.app (named t))
    rw [d.right_triangle_components]
    have s : Represents (𝟙 ((pull F T).obj (named t)))
        (directed ((Inv.stay X ≫ F) ≫ t)) := by
      rw [pull_named,Category.assoc]
      exact stationary _
    have q := p.pre F
    rw [← Category.assoc] at q
    exact (u.post t).comp (k.after F t) q s
  exact e ▸ p

end
end WeakUnits.Geometry.Joyal.Flow
