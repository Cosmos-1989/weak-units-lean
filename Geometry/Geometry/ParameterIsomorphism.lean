module
public import Geometry.InertBinaryTheorem

@[expose] public section

/-! # Invariance of the parametrized extension property under isomorphism of arrows -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Diagrams.Families (tensorValue tensorMap)
open Inert (Local parameterIso)
variable {A B D E T : PositiveDiagram W}

theorem square {u : A ⟶ B} {v : D ⟶ E}
    (a : A ≅ D) (b : B ≅ E) (e : u ≫ b.hom = a.hom ≫ v) (K : SSet.{0}) :
    tensorMap u (𝟙 K) ≫ (parameterIso b K).hom =
      (parameterIso a K).hom ≫ tensorMap v (𝟙 K) := by
  change tensorMap (u ≫ b.hom) (𝟙 K) = tensorMap (a.hom ≫ v) (𝟙 K)
  rw [e]

theorem transport {u : A ⟶ B} {v : D ⟶ E}
    (a : A ≅ D) (b : B ≅ E) (e : u ≫ b.hom = a.hom ≫ v) (t : Local v T) :
    Local u T := by
  intro K L i m p q w
  have j : v ≫ b.inv = a.inv ≫ u := by
    rw [Iso.eq_inv_comp,← Category.assoc,← e,Category.assoc,b.hom_inv_id,Category.comp_id]
  have z : tensorMap v (𝟙 K) ≫ (parameterIso b K).inv ≫ p =
      tensorMap (𝟙 D) i ≫ (parameterIso a L).inv ≫ q := by
    rw [← Category.assoc,show tensorMap v (𝟙 K) ≫ (parameterIso b K).inv =
      (parameterIso a K).inv ≫ tensorMap u (𝟙 K) from square a.symm b.symm j K,
      Category.assoc,w]
    rfl
  obtain ⟨h,s,r⟩ := t i _ _ z
  refine ⟨(parameterIso b L).hom ≫ h,?_,?_⟩
  · change (parameterIso b K).hom ≫ tensorMap (𝟙 E) i ≫ h = p
    rw [s,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,square a b e,Category.assoc,r,Iso.hom_inv_id_assoc]

end Gluing
end
end WeakUnits.Geometry.Sites
