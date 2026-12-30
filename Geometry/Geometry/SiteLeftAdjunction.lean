module
public import Geometry.SiteLeftDerivation

@[expose] public section

/-! # Left extension and the image of the ordinary unit in the localization -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
namespace Left
variable {C : Theta.Cat} {W : Wide C} (R : Forms W)
    {H K : Type*} [Category* H] [Category* K]
    (P : PositiveDiagram W ⥤ H) (Q : Full C ⥤ K)
    [P.IsLocalization (weak W)] [Q.IsLocalization (pointwise C)]
theorem id_weak (X : Full C) : pointwise C (𝟙 X) :=
  (pointwise_test _).mpr fun i => Extension.iso_test (Iso.refl (X.obj i))

theorem right : (restriction P Q).IsRightDerivedFunctor
    (restrictionIso P Q).inv (pointwise C) :=
  KanDerivation.right (𝟙 (𝟭 (Full C))) _ _ _ _ id_weak (fun _ => by infer_instance)

theorem right_post {E : Type*} [Category* E] (B : H ⥤ E) :
    (restriction P Q ⋙ B).IsRightDerivedFunctor
      (Functor.whiskerRight (restrictionIso P Q).inv B ≫
        (Functor.associator Q (restriction P Q) B).hom) (pointwise C) :=
  KanDerivation.right_post (𝟙 (𝟭 (Full C))) _ _ _ _ id_weak (fun _ => by infer_instance) B

def adj : lan R P Q ⊣ restriction P Q :=
  letI := derived R P Q
  letI := right P Q
  letI := absolute R P Q (restriction P Q)
  letI := right_post P Q (lan R P Q)
  (strict W).derived (weak W) (pointwise C) (lanIso R P Q).hom (restrictionIso P Q).inv

theorem derived_unit (X : PositiveDiagram W) :
    (adj R P Q).unit.app (P.obj X) ≫ (restriction P Q).map ((lanIso R P Q).hom.app X) ≫
      (restrictionIso P Q).hom.app ((Extension.standard W).obj X) =
        P.map (Extension.standardUnit X) := by
  have := absolute R P Q (restriction P Q)
  have e := (strict W).derivedη_fac_app (weak W)
    (lanIso R P Q).hom (restrictionIso P Q).inv X
  have eq : (strict W).unit = (inclusion W).op.lanUnit (H := SSet.{0}) :=
    Functor.lanAdjunction_unit _ _
  change (Adjunction.derivedη (strict W) (weak W) (lanIso R P Q).hom
    (restrictionIso P Q).inv).app (P.obj X) ≫ _ = _
  rw [← Category.assoc,e,Category.assoc,eq,Iso.inv_hom_id_app]
  exact Category.comp_id _

end Left
end
end WeakUnits.Geometry.Sites.SiteKan
