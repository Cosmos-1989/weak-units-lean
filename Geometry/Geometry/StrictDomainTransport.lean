module
public import Geometry.StrictChartTransport

@[expose] public section

/-! # The strict domain diagrams and their labelling cocones -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open StrictTower.Globes.Internal.Computad (Preserves)
open StrictTower.Computad (Three)
open Unital (StrictCat)
noncomputable section
variable {P Q : Globes.Internal.Computad} {F : Three.Hom P.T Q.T}
    (h : Preserves P Q F) (r : P.Arrow)
def domains (P : Globes.Internal.Computad) (r : P.Arrow) : All P r ⥤ StrictCat 3 where
  obj p := ⟨(description 3).shape p.shape⟩
  map u := u.val

def labels (P : Globes.Internal.Computad) (r : P.Arrow) :
    domains P r ⟶ (CategoryTheory.Functor.const _).obj (⟨P.T⟩ : StrictCat 3) where
  app p := p.label
  naturality _ _ u := u.property.2.trans (Three.right _).symm

theorem domains_eq : (change h r).functor ⋙ domains Q (Three.mul r F) = domains P r :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ u =>
    (on_arrows h r u).trans
      ((Three.right u.val).symm.trans (Three.left _).symm)

theorem domains_back : (change h r).inverse ⋙ domains P r = domains Q (Three.mul r F) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ u =>
    (on_arrows_back h r u).trans
      ((Three.right u.val).symm.trans (Three.left _).symm)

abbrev domainsProper (P : Globes.Internal.Computad) (r : P.Arrow) :=
  inclusion P r ⋙ domains P r

theorem domains_proper :
    (changeProper h r).functor ⋙ domainsProper Q (Three.mul r F) = domainsProper P r := by
  unfold domainsProper
  rw [← CategoryTheory.Functor.assoc,proper_natural,CategoryTheory.Functor.assoc,domains_eq]

theorem labels_eq (p : All P r) :
    (labels Q (Three.mul r F)).app ((change h r).functor.obj p) =
      (labels P r).app p ≫ (show (⟨P.T⟩ : StrictCat 3) ⟶ (⟨Q.T⟩ : StrictCat 3) from F) := rfl

end
end WeakUnits.Geometry.Subdivision.StrictComputad
