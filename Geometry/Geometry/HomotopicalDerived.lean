module
public import Geometry.ResolvingDerived

@[expose] public section

/-! # Left derivation of a functor inverting the specified arrows -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ E} (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    (G : D ⥤ E) (α : L ⋙ G ⟶ F) [IsIso α]
def fromRight (T : L.RightExtension F) : T ⟶ Functor.RightExtension.mk G α :=
  CostructuredArrow.homMk (descend W L T.left G (T.hom ≫ inv α)) (by
    change Functor.whiskerLeft L (descend W L T.left G _) ≫ α = T.hom
    rw [descend_fac,Category.assoc,IsIso.inv_hom_id,Category.comp_id])

theorem fromRight_unique (T : L.RightExtension F)
    (p : T ⟶ Functor.RightExtension.mk G α) : p = fromRight W L G α T := by
  apply CostructuredArrow.hom_ext
  apply descend_unique W L T.left G
  apply (cancel_mono α).mp
  exact (CostructuredArrow.w p).trans (CostructuredArrow.w (fromRight W L G α T)).symm

/-- An invertible comparison already exhibits the absolute left
derived functor. The same argument applies after postcomposition. -/
theorem left : G.IsLeftDerivedFunctor α W :=
  ⟨⟨⟨Limits.IsTerminal.ofUniqueHom (fromRight W L G α) (fromRight_unique W L G α)⟩⟩⟩

end
end WeakUnits.Geometry.KanDerivation
