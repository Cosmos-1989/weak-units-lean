module
public import Geometry.ResolvedKanWeak
public import Geometry.AbsoluteKanDerivation
public import Geometry.FullDiagrams

@[expose] public section

/-! # The absolute left derived extension along a wide inclusion -/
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
abbrev forget (W : Wide C) : Full C ⥤ PositiveDiagram W :=
  (Functor.whiskeringLeft _ _ _).obj (inclusion W).op

abbrev strict (W : Wide C) : Extension.standard W ⊣ forget W :=
  (inclusion W).op.lanAdjunction SSet.{0}

include R in
theorem lan_inverts : (weak W).IsInvertedBy (Extension.standard W ⋙ Q) := by
  intro X Y f h
  exact CategoryTheory.Localization.inverts Q (pointwise C) _
    ((pointwise_test _).mpr (Extension.on_standard R h))

theorem forget_inverts : (pointwise C).IsInvertedBy (forget W ⋙ P) :=
  fun _ _ _ h => CategoryTheory.Localization.inverts P (weak W) _
    ((weak_iff _).mpr (fun x => h ((inclusion W).op.obj x)))

def lan : H ⥤ K :=
  CategoryTheory.Localization.lift _ (lan_inverts R Q) P

def restriction : K ⥤ H :=
  CategoryTheory.Localization.lift _ (forget_inverts P) Q

def lanIso : P ⋙ lan R P Q ≅ Extension.standard W ⋙ Q :=
  CategoryTheory.Localization.fac _ (lan_inverts R Q) P

def restrictionIso : Q ⋙ restriction P Q ≅ forget W ⋙ P :=
  CategoryTheory.Localization.fac _ (forget_inverts P) Q

theorem derived : (lan R P Q).IsLeftDerivedFunctor (lanIso R P Q).hom (weak W) :=
  KanDerivation.left _ _ _ _

theorem absolute {E : Type*} [Category* E] (B : K ⥤ E) :
    (lan R P Q ⋙ B).IsLeftDerivedFunctor
      ((Functor.associator P (lan R P Q) B).inv ≫
        Functor.whiskerRight (lanIso R P Q).hom B) (weak W) :=
  KanDerivation.left_post _ _ _ _ _

end Left
end
end WeakUnits.Geometry.Sites.SiteKan
