module
public import Mathlib.CategoryTheory.Functor.FullyFaithful

@[expose] public section

/-! # A resolution criterion for a universal arrow -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ u₁ u₂
variable {M : Type u₁} [Category.{v₁} M] {N : Type u₂} [Category.{v₂} N]
    {S : M ⥤ M} (η : 𝟭 M ⟶ S) (F : N ⥤ M) [F.Full] [F.Faithful]
    (l : ∀ b, IsIso (η.app (F.obj b)))
    {A : M} {B : N} (α : A ⟶ F.obj B) (h : IsIso (S.map α))
include η l h in
/-- A map which becomes invertible after resolution is universal towards
the fully faithful subcategory on which the resolution unit is invertible. -/
theorem universal (C : N) :
    Function.Bijective (fun p : B ⟶ C => α ≫ F.map p) := by
  have := l B
  have := l C
  constructor
  · intro p q e
    apply F.map_injective
    apply (cancel_mono (η.app (F.obj C))).mp
    have eq : S.map (F.map p) = S.map (F.map q) := by
      apply (cancel_epi (S.map α)).mp
      rw [← S.map_comp,← S.map_comp]
      exact congrArg S.map e
    change (𝟭 M).map _ ≫ _ = (𝟭 M).map _ ≫ _
    rw [η.naturality,η.naturality,eq]
  · intro β
    refine ⟨F.preimage (η.app (F.obj B) ≫ inv (S.map α) ≫
      S.map β ≫ inv (η.app (F.obj C))),?_⟩
    dsimp only
    have u (X Y : M) (f : X ⟶ Y) : f ≫ η.app Y = η.app X ≫ S.map f := η.naturality f
    rw [F.map_preimage,← Category.assoc,u A _ α,Category.assoc,
      IsIso.hom_inv_id_assoc,← Category.assoc,← u A _ β,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]

end
end WeakUnits.Geometry.KanDerivation
