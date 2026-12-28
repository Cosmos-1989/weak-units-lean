module
public import Geometry.CylinderFamilyMaps

@[expose] public section

/-! # Identifying both comparison maps under the natural cylinder isomorphism -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Family
variable (F : I → PositiveDiagram n)

theorem sum_square :
    (sumIso F).hom ≫ fromSum F ≫ (iso (union F).marking).hom =
      transform (Coproduct.compare (tags F)) := by
  apply Explicit.sum_ext
  intro i
  have h : (realization n).map (inj F i) ≫ (iso (union F).marking).hom =
      (iso (tags F i)).hom ≫ transform (Realization.send (Coproduct.injection (tags F) i)) :=
    natural (Coproduct.injection (tags F) i)
  have v : Sigma.ι (completedAt F) i ≫ fromSum F ≫ (iso (union F).marking).hom =
      (iso (tags F i)).hom ≫ transform (Realization.send (Coproduct.injection (tags F) i)) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun u => u ≫ (iso (union F).marking).hom) (inject_sum F i)).trans h)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun u => u ≫ fromSum F ≫ (iso (union F).marking).hom) (sum_leg F i)).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun q => (iso (tags F i)).inv ≫ q) v).trans
      ((iso (tags F i)).inv_hom_id_assoc _))

theorem prod_square :
    (iso (tuple F).marking).hom ≫ transform (Product.compare (tags F)) ≫ (prodIso F).hom =
      toProduct F := by
  apply Pi.hom_ext
  intro i
  erw [Category.assoc,Category.assoc,prod_leg,product_project]
  erw [← Category.assoc (transform _),← Category.assoc,Iso.comp_inv_eq]
  exact (natural (Product.projection (tags F) i)).symm

theorem sum_factor :
    fromSum F = (sumIso F).inv ≫ transform (Coproduct.compare (tags F)) ≫
      (iso (union F).marking).inv := by
  erw [Iso.eq_inv_comp,Iso.eq_comp_inv,Category.assoc]
  exact sum_square F

end Family

end
end WeakUnits.Geometry.Sites.MarkedCompletion
