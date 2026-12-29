module
public import Geometry.QuillenComparison

@[expose] public section

/-! # Invariance of the comparison under change of right adjoint -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory HomotopicalAlgebra
noncomputable section
universe v w u t
variable {A : Type u} {B : Type t} [Category.{v} A] [Category.{w} B]
  [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R S : B ⥤ A}

omit [ModelCategory A] [ModelCategory B] in
theorem change_formula (a : L ⊣ R) (b : L ⊣ S) {X : A} {Y : B} (f : L.obj X ⟶ Y) :
    a.homEquiv X Y f ≫ (Adjunction.rightAdjointUniq a b).hom.app Y =
      b.homEquiv X Y f := by
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,Category.assoc,
    NatTrans.naturality,← Category.assoc,Adjunction.unit_rightAdjointUniq_hom_app]

theorem QuillenEquivalence.change {a : L ⊣ R} (h : QuillenEquivalence a) (b : L ⊣ S) :
    QuillenEquivalence b := by
  apply of_left b h.left h.weak
  intro X Y k f
  rw [← change_formula a b f]
  exact (h.test k f).trans (weakEquivalence_postcomp_iff _ _).symm

theorem QuillenEquivalence.derived_unit {a : L ⊣ R}
    (h : QuillenEquivalence a) {X : A} {Y : B} (k : IsFibrant Y)
    (i : L.obj X ⟶ Y) (e : WeakEquivalence i) : WeakEquivalence (a.homEquiv _ _ i) :=
  (h.test k i).mp e

theorem QuillenEquivalence.counit {a : L ⊣ R} (h : QuillenEquivalence a)
    {Y : B} (k : IsFibrant Y) : WeakEquivalence (a.counit.app Y) := by
  have e : (a.homEquiv (R.obj Y) Y).symm (𝟙 _) = a.counit.app Y := by
    rw [Adjunction.homEquiv_counit,L.map_id,Category.id_comp]
  rw [← e,h.test k,Equiv.apply_symm_apply]
  infer_instance

end
end WeakUnits.Geometry.Sites.Rectangular
