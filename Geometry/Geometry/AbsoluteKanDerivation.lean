module
public import Geometry.HomotopicalDerived

@[expose] public section

/-! # Stability of the universal properties under arbitrary postcomposition -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {S : C ⥤ C} (η : 𝟭 C ⟶ S)
    {F : C ⥤ E} (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (G : D ⥤ E) (α : F ⟶ L ⋙ G) (w : ∀ X, W (η.app X))
    (k : ∀ X, IsIso (α.app (S.obj X)))
/-- Arbitrary postcomposition preserves the comparison. -/
theorem right_post {E' : Type*} [Category* E']
    (w : ∀ X, W (η.app X)) (k : ∀ X, IsIso (α.app (S.obj X))) (R : E ⥤ E') :
    (G ⋙ R).IsRightDerivedFunctor
      (Functor.whiskerRight α R ≫ (Functor.associator L G R).hom) W := by
  apply right η W L _ _ w
  intro X
  have := k X
  change IsIso (R.map (α.app (S.obj X)) ≫ 𝟙 _)
  infer_instance

theorem left_post {E' : Type*} [Category* E'] (a : L ⋙ G ⟶ F) [IsIso a] (R : E ⥤ E') :
    (G ⋙ R).IsLeftDerivedFunctor
      ((Functor.associator L G R).inv ≫ Functor.whiskerRight a R) W :=
  left W L _ _

end
end WeakUnits.Geometry.KanDerivation
