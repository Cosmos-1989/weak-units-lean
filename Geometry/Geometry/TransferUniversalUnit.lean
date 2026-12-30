module
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

@[expose] public section

/-! # Transporting a universal unit along a fully faithful functor -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]
    {P : A ⥤ B} {Q : B ⥤ A} {R : C ⥤ D} {S : D ⥤ C}
/-- The universal property of each unit component. -/
def Universal (η : 𝟭 C ⟶ R ⋙ S) :=
  ∀ x y, Function.Bijective (fun f : R.obj x ⟶ y => η.app x ≫ S.map f)

theorem transfer (a : P ⊣ Q) (U : C ⥤ A) [U.Full] [U.Faithful] (V : D ⥤ B)
    (τ : U ⋙ P ⟶ R ⋙ V) (γ : V ⋙ Q ≅ S ⋙ U)
    (η : 𝟭 C ⟶ R ⋙ S)
    (b : ∀ x y, Function.Bijective (fun f : R.obj x ⟶ y => τ.app x ≫ V.map f))
    (k : ∀ x, U.map (η.app x) =
      a.unit.app (U.obj x) ≫ Q.map (τ.app x) ≫ γ.hom.app (R.obj x)) :
    Universal η := by
  intro x y
  have t := (Functor.FullyFaithful.ofFullyFaithful U).map_bijective x (S.obj y)
  apply (t.of_comp_iff' _).mp
  have e : U.map ∘ (fun f : R.obj x ⟶ y => η.app x ≫ S.map f) =
      (γ.app y).homToEquiv ∘ a.homEquiv (U.obj x) (V.obj y) ∘
        (fun f : R.obj x ⟶ y => τ.app x ≫ V.map f) := by
    funext f
    change U.map (η.app x ≫ S.map f) =
      (a.unit.app _ ≫ Q.map (τ.app x ≫ V.map f)) ≫ γ.hom.app y
    have n : Q.map (V.map f) ≫ γ.hom.app y =
        γ.hom.app (R.obj x) ≫ U.map (S.map f) := γ.hom.naturality f
    rw [U.map_comp,k,Q.map_comp]
    simp only [Category.assoc,n]
  rw [e]
  exact (γ.app y).homToEquiv.bijective.comp
    ((a.homEquiv (U.obj x) (V.obj y)).bijective.comp (b x y))

end
end WeakUnits.Geometry.KanDerivation
