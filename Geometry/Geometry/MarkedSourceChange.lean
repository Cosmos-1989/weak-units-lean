module
public import Geometry.QuasiLocalizationCriterion

@[expose] public section

/-! # Transport of the localization test along a change of nerve -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn)
variable {K L X Y Z T : SSet.{u}}

namespace Marked
variable {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}

theorem ExtensionTest.preIso (h : ExtensionTest W i) (e : K ≅ X) :
    ExtensionTest (fun a => W (e.hom.app _ a)) (e.hom ≫ i) where
  target := h.target
  arrows a v := h.arrows _ v
  extend := by
    intro T _ f w
    have d : Inverts W (e.inv ≫ f) := by
      intro x hx
      have r : e.hom.app _ (e.inv.app _ x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) x
      exact w (e.inv.app _ x) ((congrArg W r).mpr hx)
    obtain ⟨g,t⟩ := h.extend _ d
    exact ⟨g,by rw [Category.assoc,t,Iso.hom_inv_id_assoc]⟩
  unique := by
    intro T _ a b k
    apply h.unique
    rw [Category.assoc,Category.assoc] at k
    exact (cancel_epi e.hom).mp k

theorem ExtensionTest.restriction (h : ExtensionTest W i) (T : SSet.{u}) [T.Quasicategory] :
    Categorical (restrict h.arrows T) := h.localization.universal T

theorem IsLocalization.comparison (a : IsLocalization W i)
    (T : SSet.{u}) [T.Quasicategory] :
    ∃ r, Pair (restrict a.arrows T) r := by
  let _ := quasi W T
  obtain ⟨r,h⟩ := SimplicialHo.categorical_iff.mp (a.universal T)
  exact ⟨r,h,inferInstance,inferInstance⟩

end Marked
end
end WeakUnits.Geometry.Joyal
