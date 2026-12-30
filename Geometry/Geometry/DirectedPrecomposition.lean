module
public import Geometry.DirectedSweep

@[expose] public section

/-! # Directed simplices by precomposition and their values on objects -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}}
open SimplicialHo
open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)
open Large (encode)
open Tamsamani (Delta)
/-- Vary the source of a diagram along a directed simplicial homotopy. -/
def varySource (p : Δ[1] ⊗ X ⟶ Y) (T : SSet.{u}) :
    Δ[1] ⊗ diagrams Y T ⟶ diagrams X T :=
  curry ((α_ X Δ[1] _).inv ≫ ((β_ X Δ[1]).hom ≫ p) ▷ _ ≫ (ihom.ev Y).app T)

theorem vary_end (p : Δ[1] ⊗ X ⟶ Y) (T : SSet.{u}) (i : Fin 2) :
    endAt _ i ≫ varySource p T = (pre (endAt _ i ≫ p)).app T := by
  apply uncurry_injective
  rw [varySource,uncurry_natural_left,uncurry_curry,uncurry_pre]
  rfl

theorem insert (p : Δ[1] ⊗ X ⟶ Y) (g : Y ⟶ T) :
    (ρ_ Δ[1]).inv ≫ Δ[1] ◁ curry' g ≫ varySource p T = transpose (p ≫ g) := by
  apply uncurry_injective
  rw [varySource,transpose,uncurry_natural_left,uncurry_natural_left,
    uncurry_curry,uncurry_curry]
  have c : uncurry (curry' g) = (ρ_ Y).hom ≫ g := uncurry_curry _
  rw [uncurry_eq] at c
  rw [show (β_ X Δ[1]).hom ≫ p ≫ g =
    (β_ X Δ[1]).hom ≫ p ≫ (ρ_ Y).inv ≫ (ρ_ Y).hom ≫ g by
      rw [Iso.inv_hom_id_assoc],← c]
  rfl

theorem vary_at (p : Δ[1] ⊗ X ⟶ Y) (g : Y ⟶ T) :
    atPoint (varySource p T) (vertices Y T g) = directed (p ≫ g) := by
  unfold directed
  rw [← insert]
  have e := SSet.σ_naturality_apply (n := 0) (curry' g) 0 PUnit.unit
  exact congrArg ((varySource p T).app (op ⦋1⦌))
    (Prod.ext (x := (encode (Delta.ident 1),(diagrams Y T).σ 0 (vertices Y T g)))
      (y := (encode (Delta.ident 1),(curry' g).app (op ⦋1⦌) PUnit.unit)) rfl e.symm)

end
end WeakUnits.Geometry.Joyal.Flow
