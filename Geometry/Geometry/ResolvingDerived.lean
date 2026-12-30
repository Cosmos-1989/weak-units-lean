module
public import Geometry.ResolvingUniqueness

@[expose] public section

/-! # The right derived universal property from a weak resolution -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {S : C ⥤ C} (η : 𝟭 C ⟶ S)
    {F : C ⥤ E} (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (G : D ⥤ E) (α : F ⟶ L ⋙ G) (w : ∀ X, W (η.app X))
    (k : ∀ X, IsIso (α.app (S.obj X)))
def factorMap (w : ∀ X, W (η.app X)) (k : ∀ X, IsIso (α.app (S.obj X)))
    (T : L.LeftExtension F) : G ⟶ T.right :=
  descend W L G T.right (interpolate η α T.hom k (maps η W L T.right w))

def arrow (w : ∀ X, W (η.app X)) (k : ∀ X, IsIso (α.app (S.obj X)))
    (T : L.LeftExtension F) : Functor.LeftExtension.mk G α ⟶ T :=
  StructuredArrow.homMk (factorMap η W L G α w k T) (by
    change α ≫ Functor.whiskerLeft L (descend W L G T.right _) = T.hom
    rw [descend_fac]
    exact factor _ _ _ _ _)

include w k

theorem only (T : L.LeftExtension F) (p : Functor.LeftExtension.mk G α ⟶ T) :
    p = arrow η W L G α w k T := by
  apply StructuredArrow.hom_ext
  apply descend_unique W L G T.right
  apply detect η (α := α) k (maps η W L T.right w)
  exact (StructuredArrow.w p).trans (StructuredArrow.w (arrow η W L G α w k T)).symm

/-- A comparison becoming invertible on the image of a weak
resolution gives a right derived functor in Mathlib's sense. -/
theorem right : G.IsRightDerivedFunctor α W :=
  ⟨⟨⟨Limits.IsInitial.ofUniqueHom (arrow η W L G α w k) (only η W L G α w k)⟩⟩⟩

end
end WeakUnits.Geometry.KanDerivation
