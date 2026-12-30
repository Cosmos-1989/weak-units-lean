module
public import Geometry.StrictCylinderComparison
public import Geometry.ComparisonOnNaturalMaps

@[expose] public section

/-! # The unit tests along the given maps of cylinder completions -/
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
open Disks (globes)
open MarkedCompletion (completed prescribed label send)
open MarkedCompletion.GlobularCylinder (weakUnits marked)
open Ordinary (RelFun)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse)
open scoped WeakUnits.Geometry.RecursiveEnrichment
theorem compose {X Y Z : ThetaModels} {f : X ⟶ Y} {g : Y ⟶ Z}
    (u : weak (thetaModels 4) f) (v : weak (thetaModels 4) g) :
    weak (thetaModels 4) (f ≫ g) :=
  (Sites.laws (spaces 4)).compose (a := X.val) (b := Y.val) (c := Z.val)
    (f := f) (g := g) u v

theorem pre_iso {X Y Z : ThetaModels} (e : X ≅ Y) (g : Y ⟶ Z) :
    weak (thetaModels 4) (e.hom ≫ g) ↔ weak (thetaModels 4) g := by
  refine ⟨fun h => ?_,compose (is_weak e)⟩
  simpa only [Iso.symm_hom, Iso.inv_hom_id_assoc] using compose (is_weak e.symm) h

variable (A : J ⥤ Source) (X : J ⥤ ThetaModels) (f : A ⋙ cylinders ⟶ X)

def adjust : A ⋙ realization ⟶ X :=
  CategoryTheory.Functor.whiskerLeft A cylinderIso.inv ≫ f

def cylinderComparison : Diagrams.pureNerve A ⟶ commonTarget X :=
  CategoryTheory.Functor.whiskerLeft A cylindricalUnit ≫
    CategoryTheory.Functor.whiskerRight f toPure ≫ commonUnit X

private theorem formula {R S : Source ⥤ ThetaModels} {N : Source ⥤ Pure}
    (u : N ⟶ R ⋙ toPure) (e : S ≅ R) (f' : A ⋙ S ⟶ X) :
    CategoryTheory.Functor.whiskerLeft A (u ≫ CategoryTheory.Functor.whiskerRight e.inv toPure) ≫
        CategoryTheory.Functor.whiskerRight f' toPure ≫ commonUnit X =
      CategoryTheory.Functor.whiskerLeft A u ≫
        CategoryTheory.Functor.whiskerRight (CategoryTheory.Functor.whiskerLeft A e.inv ≫ f') toPure ≫
        commonUnit X := rfl

theorem adjust_eq :
    cylinderComparison A X f = compare A X (adjust A X f) :=
  formula A X unit cylinderIso f

private theorem component {R S : Source ⥤ ThetaModels} (e : S ≅ R)
    (f' : A ⋙ S ⟶ X) (x : J) :
    weak (thetaModels 4) ((CategoryTheory.Functor.whiskerLeft A e.inv ≫ f').app x) ↔
      weak (thetaModels 4) (f'.app x) :=
  pre_iso (e.symm.app (A.obj x)) (f'.app x)

theorem cylinderCriterion :
    Compares (target_injective X) (cylinderComparison A X f) (commonModel X) ↔
      ∀ x, weak (thetaModels 4) (f.app x) := by
  rw [adjust_eq]
  exact (criterion A X (adjust A X f)).trans (forall_congr' (component A X cylinderIso f))

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Standard
