module
public import Geometry.ComposingQuillenComparisons
public import Geometry.TransportedModel

@[expose] public section

/-! # The adjunction underlying transport of a model structure is a Quillen equivalence -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Limits HomotopicalAlgebra
noncomputable section
universe u v w t
variable {A : Type u} {B : Type t} [Category.{v} A] [Category.{w} B] [ModelCategory B]
  (e : A ≌ B)

theorem reindex : letI := Transported.model e
    QuillenEquivalence e.symm.toAdjunction := by
  let := Transported.model e
  have s {X Y : B} (f : X ⟶ Y) :
      Arrow.mk (e.functor.map (e.inverse.map f)) ≅ Arrow.mk f :=
    Arrow.isoMk (e.counitIso.app X) (e.counitIso.app Y) (e.counit.naturality f).symm
  apply of_left
  · intro X Y f m
    exact (Transported.left e (e.inverse.map f)).mpr ((cofibration_iff _).mpr
      (((cofibrations B).arrow_mk_iso_iff (s f)).mpr ((cofibration_iff _).mp m)))
  · intro X Y f
    exact (weakEquivalence_iff f).trans
      (((weakEquivalences B).arrow_mk_iso_iff (s f)).symm.trans
        ((weakEquivalence_iff _).symm.trans (Transported.weak e (e.inverse.map f)).symm))
  intro X Y k f
  rw [Adjunction.homEquiv_unit]
  have hi : WeakEquivalence (e.symm.toAdjunction.unit.app X) :=
    inferInstanceAs (WeakEquivalence (e.symm.unitIso.hom.app X))
  exact (Transported.weak e f).trans (weakEquivalence_precomp_iff _ _).symm

end
end WeakUnits.Geometry.Sites.Rectangular
