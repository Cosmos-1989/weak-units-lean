module
public import Geometry.DirectedPrecomposition

@[expose] public section

/-! # Directed simplices by postcomposition -/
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
def varyTarget (p : Δ[1] ⊗ X ⟶ Y) (T : SSet.{u}) :
    Δ[1] ⊗ diagrams T X ⟶ diagrams T Y :=
  curry ((α_ T Δ[1] _).inv ≫ (β_ T Δ[1]).hom ▷ _ ≫ (α_ Δ[1] T _).hom ≫
    Δ[1] ◁ (ihom.ev T).app X ≫ p)

theorem target_end (p : Δ[1] ⊗ X ⟶ Y) (T : SSet.{u}) (i : Fin 2) :
    endAt _ i ≫ varyTarget p T = (ihom T).map (endAt _ i ≫ p) := by
  apply uncurry_injective
  rw [varyTarget,uncurry_natural_left,uncurry_curry,uncurry_ihom_map]
  rfl

theorem insert_target (p : Δ[1] ⊗ X ⟶ Y) (g : T ⟶ X) :
    (ρ_ Δ[1]).inv ≫ Δ[1] ◁ curry' g ≫ varyTarget p T = transpose (Δ[1] ◁ g ≫ p) := by
  apply uncurry_injective
  rw [varyTarget,transpose,uncurry_natural_left,uncurry_natural_left,
    uncurry_curry,uncurry_curry]
  have c : uncurry (curry' g) = (ρ_ T).hom ≫ g := uncurry_curry _
  have d : (ρ_ T).inv ≫ uncurry (curry' g) = g := by rw [c,Iso.inv_hom_id_assoc]
  rw [uncurry_eq] at d
  conv_rhs => rw [← d]
  rfl

theorem target_at (p : Δ[1] ⊗ X ⟶ Y) (g : T ⟶ X) :
    atPoint (varyTarget p T) (vertices T X g) = directed (Δ[1] ◁ g ≫ p) := by
  unfold directed
  rw [← insert_target]
  have e := SSet.σ_naturality_apply (n := 0) (curry' g) 0 PUnit.unit
  exact congrArg ((varyTarget p T).app (op ⦋1⦌))
    (Prod.ext (x := (encode (Delta.ident 1),(diagrams T X).σ 0 (vertices T X g)))
      (y := (encode (Delta.ident 1),(curry' g).app (op ⦋1⦌) PUnit.unit)) rfl e.symm)

end
end WeakUnits.Geometry.Joyal.Flow
