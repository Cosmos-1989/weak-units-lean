module
public import Geometry.TransferUniversalUnit

@[expose] public section

/-! # An adjunction retaining the prescribed unit -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]
    {P : A ⥤ B} {Q : B ⥤ A} {R : C ⥤ D} {S : D ⥤ C}
variable {η : 𝟭 C ⟶ R ⋙ S}

def Universal.transposition (u : Universal η) (x : C) (y : D) :
    (R.obj x ⟶ y) ≃ (x ⟶ S.obj y) := Equiv.ofBijective _ (u x y)

theorem Universal.transpose_apply (u : Universal η) (x : C) (y : D) (f : R.obj x ⟶ y) :
    u.transposition x y f = η.app x ≫ S.map f := rfl

def Universal.adj (u : Universal η) : R ⊣ S :=
  Adjunction.mkOfHomEquiv {
    homEquiv := u.transposition
    homEquiv_naturality_left_symm := by
      intro x' x y f g
      apply (u.transposition x' y).injective
      rw [Equiv.apply_symm_apply,u.transpose_apply,S.map_comp,← Category.assoc]
      have e : f ≫ η.app x = η.app x' ≫ S.map (R.map f) := η.naturality f
      rw [← e,Category.assoc,← u.transpose_apply,Equiv.apply_symm_apply]
    homEquiv_naturality_right := by
      intro x y y' f g
      rw [u.transpose_apply,u.transpose_apply,S.map_comp,Category.assoc]
  }

theorem Universal.unit (u : Universal η) : u.adj.unit = η := by
  ext x
  change u.transposition x (R.obj x) (𝟙 _) = _
  erw [u.transpose_apply,Functor.map_id,Category.comp_id]

end
end WeakUnits.Geometry.KanDerivation
