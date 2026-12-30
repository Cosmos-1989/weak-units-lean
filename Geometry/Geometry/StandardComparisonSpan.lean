module
public import Geometry.ComparisonOnNaturalMaps

@[expose] public section

/-! # Strict spans and prescribed path extensions directly from a cospan of realized diagrams -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Standard
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Cells Cells.Native Cells.Native.Levels
open Categories (Base weak)
open Theta.Indexed (ComponentComparison InducesLabel recognition_iff)
open CategoryTheory.ObjectProperty (homMk)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
variable (A : J ⥤ Source) (X : J ⥤ ThetaModels) (f : A ⋙ realization ⟶ X)
theorem postprocess {Y : J ⥤ ThetaModels} (g : X ⟶ Y) :
    compare A X f ≫ replacementMap (CategoryTheory.Functor.whiskerRight g toPure) =
      compare A Y (f ≫ g) := by
  have k : commonUnit X ≫ replacementMap (CategoryTheory.Functor.whiskerRight g toPure) =
      CategoryTheory.Functor.whiskerRight g toPure ≫ commonUnit Y :=
    ((Diagrams.insert J (PureSite.arrows 4)).naturality
      (CategoryTheory.Functor.whiskerRight g toPure)).symm
  exact congrArg (fun t : X ⋙ toPure ⟶ commonTarget Y =>
    CategoryTheory.Functor.whiskerLeft A unit ≫
      CategoryTheory.Functor.whiskerRight f toPure ≫ t) k

private theorem square {B : J ⥤ Source} (g : B ⟶ A)
    {N : Source ⥤ Pure} {R : Source ⥤ ThetaModels} (u : N ⟶ R ⋙ toPure)
    (f' : A ⋙ R ⟶ X) :
    CategoryTheory.Functor.whiskerRight g N ≫ CategoryTheory.Functor.whiskerLeft A u ≫
        CategoryTheory.Functor.whiskerRight f' toPure ≫ commonUnit X =
      CategoryTheory.Functor.whiskerLeft B u ≫
        CategoryTheory.Functor.whiskerRight (CategoryTheory.Functor.whiskerRight g R ≫ f') toPure ≫
        commonUnit X := by
  apply NatTrans.ext
  funext x
  exact congrArg (fun t : N.obj (B.obj x) ⟶ (R ⋙ toPure).obj (A.obj x) =>
    t ≫ toPure.map (f'.app x) ≫ (commonUnit X).app x) (u.naturality (g.app x))

theorem precompose {B : J ⥤ Source} (g : B ⟶ A) :
    CategoryTheory.Functor.whiskerRight g (forget ⋙ Free.nerve) ≫ compare A X f =
      compare B X (CategoryTheory.Functor.whiskerRight g realization ≫ f) :=
  square A X g unit f

theorem canonical :
    Compares (target_injective (A ⋙ realization)) (compare A _ (𝟙 (A ⋙ realization)))
      (commonModel (A ⋙ realization)) :=
  (criterion _ _ _).mpr fun x => Sites.identities (spaces 4) (((A ⋙ realization).obj x).val)

variable (B : Fin 2 → J ⥤ Source) (r : ∀ j, B j ⋙ realization ⟶ X)

theorem simultaneous (e : ∀ j x, weak (thetaModels 4) ((r j).app x)) :
    All B (fun j => compare (B j) X (r j)) ∧ WeakSpan B := by
  have c (j) := (criterion _ _ _).mpr (e j)
  exact ⟨Free.lemma_12_1 B _ (target_injective X) (commonModel X) c,
    Diagrams.proposition_12_3 B _ (target_injective X) (commonModel X) c⟩

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Standard
