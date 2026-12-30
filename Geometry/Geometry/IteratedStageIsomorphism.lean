module
public import Geometry.IteratedDiscreteObjects

@[expose] public section

/-! # Isomorphisms on simplicial objects and the full subcategories passing the two tests -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n m : ℕ} {C D : Type 1} [Category.{0} C] [Category.{0} D]
abbrev post (F : C ⥤ D) : SimplicialObject C ⥤ SimplicialObject D :=
  (Functor.whiskeringRight _ _ _).obj F

theorem post_iso (F : C ⥤ D) [F.IsIso] : (post F).IsIso where
  bijective_obj := by
    have h : F ⋙ F.strictInv = 𝟭 C := F.asIsomorphism.unit_eq.symm
    have k : F.strictInv ⋙ F = 𝟭 D := F.asIsomorphism.counit_eq
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨(post F.strictInv).obj,fun U => ?_,fun V => ?_⟩
    · change U ⋙ (F ⋙ F.strictInv) = U
      rw [h]
      rfl
    change V ⋙ (F.strictInv ⋙ F) = V
    rw [k]
    rfl

variable (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D)
    (p : ∀ x, P x ↔ Q (F.obj x))

def onFull : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) (fun x => (p _).mp x.property)

theorem onFull_iso [F.IsIso] : (onFull P Q F p).IsIso where
  full := by unfold onFull; infer_instance
  faithful := by unfold onFull; infer_instance
  bijective_obj := by
    constructor
    · intro X Y h
      exact ObjectProperty.FullSubcategory.ext
        (F.bijective_obj.injective (congrArg (fun Z => Z.obj) h))
    intro Y
    obtain ⟨c,h⟩ := F.bijective_obj.surjective Y.obj
    exact ⟨⟨c,(p _).mpr (h.symm ▸ Y.property)⟩,ObjectProperty.FullSubcategory.ext h⟩

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
