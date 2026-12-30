module
public import Geometry.SiteKanDerivation
public import Geometry.AbsoluteKanDerivation

@[expose] public section

/-! # The absolute derived restriction and right extension adjunction -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
    {H K : Type*} [Category* H] [Category* K]
    (P : PositiveDiagram W ⥤ H) (Q : PositiveDiagram V ⥤ K)
    [P.IsLocalization (weak W)] [Q.IsLocalization (weak V)]
abbrev strict : Right.restrictDiagram L ⊣ Right.standard L :=
  (index L).op.ranAdjunction SSet.{0}

theorem left : (restrict L P Q).IsLeftDerivedFunctor (restrictIso L P Q).hom (weak W) :=
  KanDerivation.left _ _ _ _

theorem right : (ran L P Q).IsRightDerivedFunctor (comparison L P Q) (weak V) :=
  KanDerivation.right (Inert.unit V) _ _ _ _ resolves
    (fun X => comparison_iso L P Q (Inert.resolved X))

theorem left_post {E : Type*} [Category* E] (B : K ⥤ E) :
    (restrict L P Q ⋙ B).IsLeftDerivedFunctor
      ((Functor.associator P (restrict L P Q) B).inv ≫
        Functor.whiskerRight (restrictIso L P Q).hom B) (weak W) :=
  KanDerivation.left_post _ _ _ _ _

theorem right_post {E : Type*} [Category* E] (B : H ⥤ E) :
    (ran L P Q ⋙ B).IsRightDerivedFunctor
      (Functor.whiskerRight (comparison L P Q) B ≫
        (Functor.associator Q (ran L P Q) B).hom) (weak V) :=
  KanDerivation.right_post (Inert.unit V) _ _ _ _ resolves
    (fun X => comparison_iso L P Q (Inert.resolved X)) B

def adj : restrict L P Q ⊣ ran L P Q :=
  letI := left L P Q
  letI := right L P Q
  letI := left_post L P Q (ran L P Q)
  letI := right_post L P Q (restrict L P Q)
  (strict L).derived (weak W) (weak V) (restrictIso L P Q).hom (comparison L P Q)

theorem unit_app (X : PositiveDiagram W) :
    (adj L P Q).unit.app (P.obj X) ≫ (ran L P Q).map ((restrictIso L P Q).hom.app X) =
      P.map ((strict L).unit.app X) ≫ (comparison L P Q).app ((Right.restrictDiagram L).obj X) :=
  letI := left_post L P Q (ran L P Q)
  (strict L).derivedη_fac_app (weak W) (restrictIso L P Q).hom (comparison L P Q) X

end
end WeakUnits.Geometry.Sites.SiteKan
